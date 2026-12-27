import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816699) (lf 8117414147233648443406) (lf 57349)) (node (lf 1008911880453079192) (lf 3449251) (lf 114361021104176) (lf 1008911880453079192)) (node (lf 139101174472891) (lf 139649252048936) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214430625952) (lf 9298167918430513791028) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 92368171745412) (lf 70927023611969) (lf 114359142055956) (lf 92368171745412)) (node (lf 128104447402149) (lf 1144021517937393688) (lf 8191345275000580702288) (lf 128104447402149)) (node (lf 141300197630113) (lf 136354743648356) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454227497) (lf 76974940848136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5838725143) (lf 3424537) (lf 8781641055673546145818) (lf 5838725143)) (node (lf 1071961176731410598) (lf 878307492533633076) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12470404365078758055954) (lf 1008908577555300380) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 69826572574823) (lf 8781641045777941495816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537050976269) (lf 3457353) (lf 8781587017975575740452) (lf 33537050976269)) (node (lf 1368215) (lf 1117024658312331376) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 8486457129393218813992) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303419117745) (lf 96766418878476) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1204363) (lf 141304224768189) (lf 8191345238716696985614) (lf 1204363)) (node (lf 99517145063587) (lf 3473791) (lf 8781650074967428808752) (lf 99517145063587)) (node (lf 4362592287) (lf 116559910174766) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 8855446067257749012544) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 94567463469188) (lf 141304358969585) (lf 9445723839029763080212) (lf 94567463469188)) (node (lf 8560081976655523119240) (lf 131950724382748) (lf 127558113624156) (lf 8560081976655523119240)) (node (lf 12027736550504854511622) (lf 8855211858086892765208) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136904835899561) (lf 7674539163777948139528) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 31337759285257) (lf 3309861) (lf 103364830920736) (lf 31337759285257)) (node (lf 11215908654132681343016) (lf 1135009370007896122) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 120960574963860) (lf 1135023662652096540) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773452463) (lf 6936642381429482881036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882882575) (lf 3539287) (lf 114361021104176) (lf 52228882882575)) (node (lf 16711622837) (lf 98966247473176) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 9372026945722454507560) (lf 69825364418591) (lf 69825364418591)) (node (lf 1859795) (lf 9445624755439914237964) (lf 1859795) (lf 1859795)))) (node (node (node (lf 172037) (lf 9445872513900345000124) (lf 6936696429023057936404) (lf 172037)) (node (lf 8412526037914533249156) (lf 12483387450) (lf 114362497499206) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 125356808634426) (lf 17114325151) (lf 17114325151)) (node (lf 1099005867797004452) (lf 8855473099850629562452) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1812127763) (lf 9482770506747171700960) (lf 96767358402586) (lf 1812127763)) (node (lf 97318390243469) (lf 878307491728326696) (lf 9445732885811436437596) (lf 97318390243469)) (node (lf 1477237857751449608) (lf 954855485616750620) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16846282987) (lf 122054918258696) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278484) (lf 3506485) (lf 140748226822176) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 1008922874092453972) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 1117019159478976540) (lf 1794139) (lf 1794139)) (node (lf 62129856716849) (lf 8191048000041778364428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122608365592731) (lf 3391845) (lf 129755660517446) (lf 122608365592731)) (node (lf 138001528610971) (lf 12885426204) (lf 138001528610971) (lf 138001528610971)) (node (lf 1144037465621479582) (lf 9150539918246993887276) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16712114357) (lf 9445723834631716569100) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 10134560903) (lf 140203773386943) (lf 140747421515796) (lf 10134560903)) (node (lf 15503581351) (lf 16644595832) (lf 8781641079862801956934) (lf 15503581351)) (node (lf 96718788228421268019740704) (lf 126458065109076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1044962122311188646) (lf 8855473108646722584676) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 83418980840616371454885892) (lf 3244301) (lf 8781541976481743814682) (lf 83418980840616371454885892)) (node (lf 26941189316623) (lf 1035935128222482476) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 1080958476085461020) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873069) (lf 8781541966586139164680) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 18143888236565) (lf 3309885) (lf 130852890460196) (lf 18143888236565)) (node (lf 134702859460757) (lf 1026943873429831776) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070875) (lf 8855392005370522796062) (lf 14967070875) (lf 14967070875)) (node (lf 132507192107185) (lf 6936714439023520940044) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 53330676293661) (lf 3211631) (lf 127558113624156) (lf 53330676293661)) (node (lf 68723570860061) (lf 123155906297886) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 9297996778346138517550) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153058410180968632) (lf 90169483231246) (lf 1153058410180968632) (lf 1153058410180968632))))) (node (node (node (node (lf 286727) (lf 2072701) (lf 114358739402766) (lf 286727)) (node (lf 15235063971) (lf 3187075) (lf 8781587024572645507120) (lf 15235063971)) (node (lf 106115557138605) (lf 105564659515436) (lf 106115557138605) (lf 106115557138605)) (node (lf 13060772241828668530722) (lf 8412670162993851039802) (lf 13060772241828668530722) (lf 13060772241828668530722))) (node (node (lf 106507) (lf 70926889525345) (lf 8707800032884510294036) (lf 106507)) (node (lf 101716705222821) (lf 107213926793244) (lf 9445723872015111913552) (lf 101716705222821)) (node (lf 9445602264933595480224) (lf 136354877866086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121098345) (lf 6051171642093026263048) (lf 8121098345) (lf 8121098345))) (node (node (lf 14429659287) (lf 3195163) (lf 8781695098869074690074) (lf 14429659287)) (node (lf 1071961176664227982) (lf 1026927929504596020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 1116994970222805020) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567834702) (lf 8781695088973470040072) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 85837127663781805736280084) (lf 3293515) (lf 129753378816036) (lf 85837127663781805736280084)) (node (lf 3825639465) (lf 1144046256076603504) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 8855446054063609479208) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445818464107209818288) (lf 8707655913298387664908) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1597587) (lf 141304224719085) (lf 9445777878926756741134) (lf 1597587)) (node (lf 99517413531813) (lf 3309953) (lf 8781541995173441486908) (lf 99517413531813)) (node (lf 8523341883) (lf 136351119769646) (lf 8523341883) (lf 8523341883)) (node (lf 7852564517) (lf 9150666030031676768320) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879698046982) (lf 141304358904001) (lf 87971265249306) (lf 9961448981879698046982)) (node (lf 1417261) (lf 138547794247708) (lf 127558247841886) (lf 1417261)) (node (lf 126457193447558) (lf 774706000279355420) (lf 126457193447558) (lf 126457193447558)) (node (lf 1080992019110461608) (lf 87970057289736) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10330428896601853558792) (lf 3457321) (lf 108862389141536) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 963877535526600768) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 1135024762163740700) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 8117234002149041668108) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88521357615255) (lf 3277149) (lf 127555160834096) (lf 88521357615255)) (node (lf 12416524441) (lf 123155503644696) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 6862999537914772619308) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8121131109) (lf 8560226075896518934540) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11074084997) (lf 2089087) (lf 8560009907512451268628) (lf 11074084997)) (node (lf 2751782947) (lf 14228217940) (lf 8707800060372300988486) (lf 2751782947)) (node (lf 35738356162593) (lf 138550948364346) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616163) (lf 9372026969911710318676) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 10403111059) (lf 9482770504547611443392) (lf 120956614574106) (lf 10403111059)) (node (lf 130304007577741) (lf 1080971124227833896) (lf 9445804943405474496604) (lf 130304007577741)) (node (lf 876635) (lf 1080956277062172700) (lf 876635) (lf 876635)) (node (lf 68726792478765) (lf 96766150443016) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269787) (lf 3424567) (lf 8707908125872637149216) (lf 1269787)) (node (lf 33538930286613) (lf 1080980471888609364) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869851) (lf 1144046255204073500) (lf 6241869851) (lf 6241869851)) (node (lf 70926084186193) (lf 87970325725196) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8191075032088930599054) (lf 3408231) (lf 122059750096976) (lf 8191075032088930599054)) (node (lf 137451571470490) (lf 15301640220) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332690051153) (lf 8412679162496524402732) (lf 53332690051153) (lf 53332690051153)) (node (lf 16443547861) (lf 8707908114877520871436) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 1153061708313116862) (lf 8781442893991406600212) (lf 11208351879)) (node (lf 26940786663461) (lf 17047249022) (lf 9445732873716808532038) (lf 26940786663461)) (node (lf 106115691323553) (lf 139652204838996) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243941) (lf 9150666049822886068324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516071190661) (lf 3162383) (lf 8191291202118238208026) (lf 99516071190661)) (node (lf 61026049777679) (lf 1135014320024813612) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 837765192095219740) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091621) (lf 8191291192222633558024) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944730714125) (lf 3408193) (lf 8117360116132747804708) (lf 15944730714125)) (node (lf 1098981675520925844) (lf 1135030260728823904) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 9298239963929923944478) (lf 1810525) (lf 1810525)) (node (lf 141303419363537) (lf 8707601870102859120652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87046201075363972919820312) (lf 3342703) (lf 129757942218856) (lf 87046201075363972919820312)) (node (lf 35738221912093) (lf 139648580960286) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025212065) (lf 8855392014166615818286) (lf 123710025212065) (lf 123710025212065)) (node (lf 2056315) (lf 103363622961166) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 70926889361469) (lf 8781587005880947834894) (lf 1138821)) (node (lf 29140078370853) (lf 3416479) (lf 129754184122416) (lf 29140078370853)) (node (lf 864795044787683500) (lf 125355869110316) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15772475619) (lf 9298113878533520130106) (lf 15772475619) (lf 15772475619))) (node (node (lf 1171595) (lf 70926621089857) (lf 122055723565076) (lf 1171595)) (node (lf 128105521160357) (lf 107214866432028) (lf 9445732879214366670928) (lf 128105521160357)) (node (lf 1728707) (lf 139654083887216) (lf 1728707) (lf 1728707)) (node (lf 132506789404901) (lf 6493920521460625080328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429708439) (lf 3359007) (lf 8117306070738196004896) (lf 14429708439)) (node (lf 62125695688749) (lf 1144021519816441908) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 1035933474257109020) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 7674485122781442850828) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 52229017165851) (lf 3293521) (lf 8781641061171104284708) (lf 52229017165851)) (node (lf 4362543129) (lf 1144050654123114616) (lf 4362543129) (lf 4362543129)) (node (lf 138553499295956) (lf 8855464068462118993960) (lf 138553499295956) (lf 138553499295956)) (node (lf 958547) (lf 8117414146134136815628) (lf 958547) (lf 958547)))) (node (node (node (lf 872488965) (lf 141304224653501) (lf 6936669407425293664276) (lf 872488965)) (node (lf 125905424130181) (lf 10604339230) (lf 127555966140476) (lf 125905424130181)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 9372062987713613070400) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 86871016292486) (lf 141304224751809) (lf 8117288053041151606810) (lf 86871016292486)) (node (lf 33538393350157) (lf 954870333990141982) (lf 129757942218856) (lf 33538393350157)) (node (lf 581641) (lf 963857187447488540) (lf 581641) (lf 581641)) (node (lf 1925227) (lf 8191093033839028895752) (lf 1925227) (lf 1925227))) (node (node (lf 84122774184073) (lf 3178801) (lf 8707800039481580060704) (lf 84122774184073)) (node (lf 132504104607919) (lf 1080969473014235200) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 1117015860944044060) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202605) (lf 6051225687487578062860) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88521357582479) (lf 3277151) (lf 1540156) (lf 88521357582479)) (node (lf 1531963) (lf 138548666662936) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 7822257251347178405932) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389566549) (lf 120955675049996) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 738671712145571973) (lf 14093889002892771967038) (lf 7305649324896429572116) (lf 738671712145571973)) (node (lf 6912598055) (lf 15033983072) (lf 122059079008326) (lf 6912598055)) (node (lf 35738221944865) (lf 125357211287616) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208364209916567142438) (lf 8855464099248444571744) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 1220629) (lf 3514795) (lf 8191147086930162090010) (lf 1220629)) (node (lf 130304812884109) (lf 783720902490964012) (lf 9445795942803289505896) (lf 130304812884109)) (node (lf 1925339) (lf 783720896249823260) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 8117414143935113560072) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957988797898440714) (lf 3359035) (lf 103365099356196) (lf 85232590957988797898440714)) (node (lf 11363716799950966136852) (lf 1135023667417153620) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107586587) (lf 7822176178857304195102) (lf 6107586587) (lf 6107586587)) (node (lf 70926084153393) (lf 7674566187574735667212) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8191210140077751713934) (lf 3539303) (lf 140751448047696) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 17046683676) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689952801) (lf 9298167914032467279916) (lf 53332689952801) (lf 53332689952801)) (node (lf 1693423836756607080) (lf 7674512145478718750734) (lf 1693423836756607080) (lf 1693423836756607080)))) (node (node (node (lf 7305658333200028598407) (lf 70927023841393) (lf 8707709960891962720276) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 878297595049787416) (lf 8781713137456840015942) (lf 57727649128485)) (node (lf 106115557171361) (lf 139652339056726) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 9150666050922397696102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954862087250813074) (lf 3293455) (lf 120956614574106) (lf 954862087250813074)) (node (lf 97318524477583) (lf 954870335063883822) (lf 97318524477583) (lf 97318524477583)) (node (lf 7584096337) (lf 1080959575597105180) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399416036) (lf 9445669789237164769288) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 51129237069837) (lf 3178821) (lf 8117414159328276348964) (lf 51129237069837)) (node (lf 466983) (lf 1035953271707844708) (lf 466983) (lf 466983)) (node (lf 53332555767837) (lf 8412490009113151242280) (lf 53332555767837) (lf 53332555767837)) (node (lf 132507057856721) (lf 1146892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 106113677910169) (lf 3359091) (lf 103365904662576) (lf 106113677910169)) (node (lf 68723570810925) (lf 105564391079976) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474257) (lf 9298276001523035996206) (lf 141302345474257) (lf 141302345474257)) (node (lf 8523833435) (lf 120955809267726) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 1138823) (lf 114852675792889672658288700) (lf 127552879132686) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 3359103) (lf 8560280138883256778800) (lf 88255274378863047984037892)) (node (lf 1135012671898681516) (lf 138550008840236) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 9298194943326812946490) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 141304359002361) (lf 140747421515796) (lf 1206988890263601156)) (node (lf 128104984289417) (lf 116561319460892) (lf 8781713142954398154832) (lf 128104984289417)) (node (lf 1630279) (lf 774702701744455704) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 8117233999950018412552) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18143619768341) (lf 3211553) (lf 129753110380576) (lf 18143619768341)) (node (lf 35737416605737) (lf 1008913531397734458) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 1008922871206674460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192058031) (lf 8781289767206029213708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17044242358287) (lf 3424597) (lf 9445777891021384646692) (lf 17044242358287)) (node (lf 8120639513) (lf 10200776728) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 9298194933431208296488) (lf 69825498701911) (lf 69825498701911)) (node (lf 2007267) (lf 108861046964236) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1409392645) (lf 139104664395965) (lf 8117261028144852451348) (lf 1409392645)) (node (lf 125906229436549) (lf 13087637548) (lf 8560280145480326545468) (lf 125906229436549)) (node (lf 12819325087) (lf 138550545711156) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 9298167936022699835476) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 141303956250849) (lf 6936714446720102334490) (lf 1204243)) (node (lf 59927477723173) (lf 1135014319085289502) (lf 140753327095916) (lf 59927477723173)) (node (lf 860241) (lf 1134993975837704220) (lf 860241) (lf 860241)) (node (lf 16040960235) (lf 103363220307976) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 3375413) (lf 122056528871456) (lf 101715094446217)) (node (lf 132504104607913) (lf 1135012668542779456) (lf 132504104607913) (lf 132504104607913)) (node (lf 122060220809366) (lf 1080989262411497500) (lf 122060220809366) (lf 122060220809366)) (node (lf 62129856913489) (lf 7305604284502109274124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122608365609119) (lf 3490145) (lf 130854501072956) (lf 122608365609119)) (node (lf 1414197357364863002) (lf 11543085084) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 122610245099679) (lf 8855301941074556616748) (lf 122610245099679) (lf 122610245099679)) (node (lf 7852433461) (lf 140746884644876) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543626759) (lf 141304358887647) (lf 108861583835156) (lf 1543626759)) (node (lf 15503532199) (lf 16107044875) (lf 140750776959046) (lf 15503532199)) (node (lf 70922862469153) (lf 138551351017536) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 9298240000213807661152) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 3211529) (lf 8560136011600552755226) (lf 46732801187861)) (node (lf 1062952877965025420) (lf 878307491996762156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465223) (lf 954857684640038940) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 8117459179931387346952) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 981871590588432522) (lf 3506491) (lf 120957285662756) (lf 981871590588432522)) (node (lf 134702859493557) (lf 1080981571400237142) (lf 134702859493557) (lf 134702859493557)) (node (lf 16846135515) (lf 9371720695450234617886) (lf 16846135515) (lf 16846135515)) (node (lf 111225898279995991999184944) (lf 8707583855704349605900) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 53328528793625) (lf 3260781) (lf 1933420) (lf 53328528793625)) (node (lf 33539064504349) (lf 102265185058846) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 9150620983040286703660) (lf 70925010313249) (lf 70925010313249)) (node (lf 1693423836756508728) (lf 7674539167076483022862) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 92919001325703) (lf 70927023808609) (lf 8560181044298291658772) (lf 92919001325703)) (node (lf 89464347826474012186542088) (lf 1026927927625547800) (lf 127557308317776) (lf 89464347826474012186542088)) (node (lf 141300197728417) (lf 138553498501216) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500754985) (lf 9372081023002843512934) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3277077) (lf 130852219371546) (lf 1237015)) (node (lf 131403519221903) (lf 1116999921649516590) (lf 131403519221903) (lf 131403519221903)) (node (lf 1966289) (lf 864790088797028380) (lf 1966289) (lf 1966289)) (node (lf 1135039063399366828) (lf 129751499767816) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 51129505521685) (lf 3293509) (lf 8707755005684329529380) (lf 51129505521685)) (node (lf 1515687) (lf 1144039662764933220) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 7822257249148155150376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 132507057660081) (lf 129751768203276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105563922088088) (lf 3252619) (lf 8117459201921619902512) (lf 105563922088088)) (node (lf 95509714830349899919622172) (lf 126455112319016) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214564942032) (lf 9297996781644673400884) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 16980599003) (lf 8560081961807954444302) (lf 16980599003) (lf 16980599003)))))) (node (node (node (node (node (lf 155653) (lf 16846250171) (lf 8560136005003482988558) (lf 155653)) (node (lf 123158188531864) (lf 3473785) (lf 8117504237917893689392) (lf 123158188531864)) (node (lf 103916399665325) (lf 95669054717996) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040483) (lf 8265006138411358617658) (lf 6913040483) (lf 6913040483))) (node (node (lf 756688309476966532) (lf 70926889590897) (lf 8117504222524730900500) (lf 756688309476966532)) (node (lf 97318121824393) (lf 86870746972188) (lf 8560280156475442823248) (lf 97318121824393)) (node (lf 7121298999747529801888) (lf 138553766936676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032805) (lf 6493884492663606050824) (lf 8121032805) (lf 8121032805))) (node (node (lf 10268893331) (lf 3490073) (lf 9445723842328297963546) (lf 10268893331)) (node (lf 1071953480082833550) (lf 954870335466537012) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 1026922976333217820) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 9445723832432693313544) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129237020685) (lf 3162443) (lf 120957285662756) (lf 51129237020685)) (node (lf 104465954029718) (lf 1117024662070427760) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218715) (lf 8855392010868080934952) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445818464107210014928) (lf 8117360102938608271372) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1335435) (lf 139105067180253) (lf 8560280120191559106574) (lf 1335435)) (node (lf 125905424130211) (lf 3539327) (lf 8781695110963702595632) (lf 125905424130211)) (node (lf 8523358271) (lf 123156980039726) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 9150593972437638709312) (lf 7047258149) (lf 7047258149))) (node (node (lf 11543879818) (lf 141304358969569) (lf 8560289130689348747284) (lf 11543879818)) (node (lf 8560118005452542083208) (lf 131954482479132) (lf 129757136912476) (lf 8560118005452542083208)) (node (lf 127008023044231) (lf 7822203197156533583896) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803241) (lf 84671522357256) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 31338296188937) (lf 3375401) (lf 8117414157129253093408) (lf 31338296188937)) (node (lf 11216124826914795126824) (lf 1135014320964337722) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134154714497172) (lf 1144030862041055260) (lf 134154714497172) (lf 134154714497172)) (node (lf 1144046262788374758) (lf 7305577262904345001996) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 52231030431759) (lf 3490139) (lf 1441840) (lf 52231030431759)) (node (lf 12953526441) (lf 102264782405656) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 9298275998224501112872) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 137455329886418) (lf 114358605185036) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 303109) (lf 9445872513899808129212) (lf 7674566191972782178324) (lf 303109)) (node (lf 8412526040113556504708) (lf 13087752250) (lf 8117504250012521594950) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 126456320278586) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 9150621005030519259220) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 9482770506747171700928) (lf 108861986488346) (lf 10134659219)) (node (lf 130304007577765) (lf 954870334661230632) (lf 8707908158857985982556) (lf 130304007577765)) (node (lf 745551) (lf 1008898681950502940) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 127552476479496) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 828746454143238280) (lf 3522869) (lf 8191345248612301635616) (lf 828746454143238280)) (node (lf 1080969475564880040) (lf 1008922877850550356) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376104027) (lf 1135033558256893980) (lf 6376104027) (lf 6376104027)) (node (lf 70926084186217) (lf 8559982881516640485388) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122606218043535) (lf 3457381) (lf 140750776959046) (lf 122606218043535)) (node (lf 104466222637210) (lf 14227767324) (lf 104466222637210) (lf 104466222637210)) (node (lf 1144037465621446814) (lf 9298113870836938735660) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980549861) (lf 8560289126291302236172) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208302727) (lf 1153061709118554334) (lf 7674638249566820237332) (lf 11208302727)) (node (lf 15503515783) (lf 16912572540) (lf 9445723866517553774662) (lf 15503515783)) (node (lf 106115691421873) (lf 131955623329876) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071984270166769830) (lf 9150621013826612281444) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 83418980840616371656237060) (lf 3260685) (lf 9445624763136495632410) (lf 83418980840616371656237060)) (node (lf 61026184060967) (lf 1080958477897957420) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731143) (lf 1116987273641295900) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 9445624753240890982408) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143888236557) (lf 3326269) (lf 140748495257636) (lf 18143888236557)) (node (lf 134702322458773) (lf 1080987068958376032) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 9150539910550412492830) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363561) (lf 7674584201973245181964) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 53330676293657) (lf 3260783) (lf 129757136912476) (lf 53330676293657)) (node (lf 35738221977645) (lf 131951999451166) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976316379168) (lf 8855301942174068244526) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 140754200461496) (lf 90169483231246) (lf 140754200461496) (lf 140754200461496))))) (node (node (node (node (lf 286739) (lf 70926889558109) (lf 8117504219226196017166) (lf 286739)) (node (lf 15235080355) (lf 3219847) (lf 120958090969136) (lf 15235080355)) (node (lf 139101174472885) (lf 116559775957036) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 8486457139288823463994) (lf 15504023779) (lf 15504023779))) (node (node (lf 122891) (lf 70926889525313) (lf 8781587009179482718228) (lf 122891)) (node (lf 97318121808009) (lf 95666840125468) (lf 8560289163674697580624) (lf 97318121808009)) (node (lf 9445602264933327044768) (lf 138553901154406) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66528037642281) (lf 78074452492296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546515) (lf 3326235) (lf 90170691190816) (lf 10671546515)) (node (lf 1450033) (lf 1035935128759353396) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1135009369000722460) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 9445777875628221857800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85837127663781805736280076) (lf 3342667) (lf 130852890460196) (lf 85837127663781805736280076)) (node (lf 3825639449) (lf 1144046259834699888) (lf 3825639449) (lf 3825639449)) (node (lf 123160135155924) (lf 9150593959243499175976) (lf 123160135155924) (lf 123160135155924)) (node (lf 9445818464106941382832) (lf 8781442889593360089100) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597603) (lf 141304224719069) (lf 9445804900524521013262) (lf 1597603)) (node (lf 125905692598437) (lf 13087473688) (lf 114361826410556) (lf 125905692598437)) (node (lf 8523341871) (lf 138550143057966) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 9298239982621621616704) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593097067773902854) (lf 141304358772929) (lf 6936696432321592819738) (lf 9961593097067773902854)) (node (lf 33538393350181) (lf 138551552344092) (lf 129757271130206) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 837756396002066460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 6936714436824497684488) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10330428900450345598984) (lf 3359023) (lf 114359947362336) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 1008911878976176192) (lf 106114751783085) (lf 106114751783085)) (node (lf 1540282755446358038) (lf 1144031961552699420) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1144045712696983726) (lf 8559955859918876213260) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88521357615247) (lf 3342685) (lf 129754184122416) (lf 88521357615247)) (node (lf 16711622825) (lf 125354526933016) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 7084360466799689891884) (lf 123710025195735) (lf 123710025195735)) (node (lf 8121131093) (lf 8707800028486463782924) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 10000375941) (lf 70927023726687) (lf 8707583860102396117012) (lf 10000375941)) (node (lf 3154452519) (lf 14228676692) (lf 8781587036667273412678) (lf 3154452519)) (node (lf 70922862583857) (lf 139650460008506) (lf 70922862583857) (lf 70922862583857)) (node (lf 61029942616135) (lf 9298276022413756923988) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161207443) (lf 9482761497348356702400) (lf 7674638252865355120666) (lf 14161207443)) (node (lf 103915460010125) (lf 1116999921246863400) (lf 8707908159957497610334) (lf 103915460010125)) (node (lf 1486246157188972554) (lf 1116985074618007580) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 68727060930661) (lf 8117360100739585015816) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 32437673631771) (lf 3473719) (lf 9445777888822361391136) (lf 32437673631771)) (node (lf 33538661720085) (lf 1117009265149542484) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087635) (lf 1135043453861691420) (lf 6376087635) (lf 6376087635)) (node (lf 70926084186161) (lf 6493974566855176880140) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 127557308317776) (lf 8191210140627843104918)) (node (lf 137451705688218) (lf 16107044892) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010329693) (lf 9371909854331165917228) (lf 70925010329693) (lf 70925010329693)) (node (lf 16443547829) (lf 9445777877827245113356) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 1148555359906676926) (lf 103364025614356) (lf 13355835527)) (node (lf 26940786663433) (lf 107212584484888) (lf 8707908146763358076998) (lf 26940786663433)) (node (lf 141300197744817) (lf 123159664394326) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 9298276031209849946212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136316053) (lf 3211535) (lf 8707800036183045177370) (lf 117110136316053)) (node (lf 61027123585039) (lf 1144021519279570988) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 954858784151683100) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823917) (lf 8560226073697495678984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 33537051025429) (lf 3440961) (lf 8707655926492527198244) (lf 33537051025429)) (node (lf 1098979476296204436) (lf 1135030264486920288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725987057755) (lf 9372080983420424912926) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303419363505) (lf 96766418878476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10625756967207516225564) (lf 3441009) (lf 130857453863016) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 94569274638376) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490641) (lf 9150539919346505515054) (lf 141302345490641) (lf 141302345490641)) (node (lf 8523849851) (lf 108861181181966) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204357) (lf 68726792364093) (lf 9445669792535699652622) (lf 1204357)) (node (lf 55528357437477) (lf 3441021) (lf 130853695766576) (lf 55528357437477)) (node (lf 1135012671898730676) (lf 126455380754476) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15504007331) (lf 9298167921729048674362) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 70926620958785) (lf 127553281785876) (lf 1269899)) (node (lf 128104447385737) (lf 105562444922908) (lf 8707908152260916215888) (lf 128104447385737)) (node (lf 1859779) (lf 138555109113976) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 7305577260705321746440) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642887) (lf 3440927) (lf 1310752) (lf 14429642887)) (node (lf 35737416622121) (lf 878307492936286266) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933397) (lf 1080969471201902620) (lf 5704933397) (lf 5704933397)) (node (lf 140203907735787) (lf 78074720927756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18144022421519) (lf 3342673) (lf 9445723847825856102436) (lf 18144022421519)) (node (lf 8120705081) (lf 1144050657881211000) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 9150611973642008690728) (lf 1826911) (lf 1826911)) (node (lf 1007715) (lf 8560136003903971360780) (lf 1007715) (lf 1007715)))) (node (node (node (lf 1409359877) (lf 141304224522429) (lf 7305604288900155785236) (lf 1409359877)) (node (lf 99517413499013) (lf 13087522846) (lf 129754989428796) (lf 99517413499013)) (node (lf 12953575583) (lf 116560312827956) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 9372081002112122585152) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 95667109314694) (lf 141304224686305) (lf 8560009910810986151962) (lf 95667109314694)) (node (lf 59927477755949) (lf 1026927928028200990) (lf 130857453863016) (lf 59927477755949)) (node (lf 7047094343) (lf 1008893184392282140) (lf 7047094343) (lf 7047094343)) (node (lf 7449976939) (lf 8781388844198808289288) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520954929289) (lf 3211569) (lf 8781587015776552484896) (lf 88520954929289)) (node (lf 106114751766697) (lf 1080971125838446656) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 1135030259721961500) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946257) (lf 84671790792716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606352326807) (lf 3318163) (lf 120958896275516) (lf 122606352326807)) (node (lf 1414197357364871227) (lf 139648178307096) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123710025162911) (lf 9150422824656682041388) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389566517) (lf 122055186694156) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 141304358985967) (lf 90169885884436) (lf 1105927)) (node (lf 11342766243) (lf 15301959780) (lf 127556637229126) (lf 11342766243)) (node (lf 70922862567473) (lf 126456722931776) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608643271) (lf 9150612004428334268512) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 29139004497941) (lf 3547567) (lf 8560081968405024210970) (lf 29139004497941)) (node (lf 846773498580074636) (lf 878297596391964716) (lf 9445804950002544263272) (lf 846773498580074636)) (node (lf 1794187) (lf 810742494416699420) (lf 1794187) (lf 1794187)) (node (lf 13429788193594314408036) (lf 8560136001704948105224) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 120407194820755) (lf 3391803) (lf 108862657576996) (lf 120407194820755)) (node (lf 11363716797751741415444) (lf 1144030866671910996) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825608357357961242) (lf 7822194193255813709854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 62129454063665) (lf 87970325725196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1318945) (lf 3178861) (lf 1802332) (lf 1318945)) (node (lf 35738222026781) (lf 92369580261406) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329633) (lf 9371954890327439704108) (lf 70925010329633) (lf 70925010329633)) (node (lf 13872528070710125199416) (lf 81373390077966) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1122313) (lf 70927023841377) (lf 108861583835156) (lf 1122313)) (node (lf 57727112224777) (lf 878300893584719896) (lf 9445795924111591833670) (lf 57727112224777)) (node (lf 141300197728441) (lf 125359358771296) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161895) (lf 9298240003512342544486) (lf 7584161895) (lf 7584161895))) (node (node (lf 7822230218758660702340) (lf 3326223) (lf 122056126218266) (lf 7822230218758660702340)) (node (lf 131403519221927) (lf 1026927929101942830) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756686) (lf 1116988373152940060) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1080994218402152620) (lf 120955406614536) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 51131384569883) (lf 3195205) (lf 8707709969688055742500) (lf 51131384569883)) (node (lf 466967) (lf 1080989267981631588) (lf 466967) (lf 466967)) (node (lf 68725987057693) (lf 8486276985408123666472) (lf 68725987057693) (lf 68725987057693)) (node (lf 132507057856689) (lf 120955675049996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123705863954585) (lf 3391859) (lf 8707709976285125509168) (lf 123705863954585)) (node (lf 68723570810909) (lf 116559507521576) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 9372080992216517935150) (lf 123709890896033) (lf 123709890896033)) (node (lf 8523833403) (lf 122055320911886) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 129751902421006) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 3383707) (lf 8781641067768174051376) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (node (lf 7315693667) (lf 9298239979323086733370) (lf 7315693667) (lf 7315693667))) (node (node (lf 1206988891270258698) (lf 141304359002353) (lf 8191345242015231868948) (lf 1206988891270258698)) (node (lf 128105521160329) (lf 117660831105052) (lf 9445795929609149972560) (lf 128105521160329)) (node (lf 6912925767) (lf 954846689523630104) (lf 6912925767) (lf 6912925767)) (node (lf 136904835915945) (lf 8559955857719852957704) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 18143619768329) (lf 3277089) (lf 130852622024736) (lf 18143619768329)) (node (lf 62125695672361) (lf 1026927929907249210) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785941) (lf 1026937269984591900) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735727) (lf 5682263784414951669772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882915351) (lf 3359063) (lf 9445795905419894161444) (lf 52228882915351)) (node (lf 12953526453) (lf 86871619387416) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 9371981909726180720680) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007251) (lf 8117459182130410602508) (lf 2007251) (lf 2007251)))) (node (node (node (lf 2483134469) (lf 139104127525053) (lf 8559982885914686996500) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 11678081070) (lf 8707854098070271393852) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 105565599039546) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611234) (lf 8855464092651374805076) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1543675923) (lf 141303956250817) (lf 7305649328194964455450) (lf 1543675923)) (node (lf 59926403915789) (lf 1144021518340046878) (lf 140753461313646) (lf 59926403915789)) (node (lf 663561) (lf 1144001175226662940) (lf 663561) (lf 663561)) (node (lf 15906726115) (lf 114358336749576) (lf 15906726115) (lf 15906726115))) (node (node (lf 101715631349897) (lf 3391797) (lf 127554087092256) (lf 101715631349897)) (node (lf 864788446912544936) (lf 1135014321366990912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 118211594469526) (lf 1117018059967332380) (lf 118211594469526) (lf 118211594469526)) (node (lf 62129856913457) (lf 7674539165976971395084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421577519247) (lf 3514795) (lf 114362497499206) (lf 87421577519247)) (node (lf 105016045559963) (lf 11677319196) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 9298023798844391161900) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980582645) (lf 8191345237617185357836) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2617368583) (lf 141304358887615) (lf 114359142055956) (lf 2617368583)) (node (lf 11745419427) (lf 16107266160) (lf 8191345269503022563398) (lf 11745419427)) (node (lf 96716463925156082222497824) (lf 139650862661696) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407143297191) (lf 9372026976508780085344) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 8781496940485470027802) (lf 83417800140907063963435012)) (node (lf 1062952877763625100) (lf 954870334929666092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376005711) (lf 1008900880973791260) (lf 6376005711) (lf 6376005711)) (node (lf 13429788193594314358828) (lf 8191246156226359771144) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 981886983952621706) (lf 3522875) (lf 122056797306916) (lf 981886983952621706)) (node (lf 101716973625493) (lf 1117010368419266646) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853147) (lf 9297942726354516951070) (lf 14832853147) (lf 14832853147)) (node (lf 132507192107241) (lf 8781370831999322030092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53330676293663) (lf 3309933) (lf 1949806) (lf 53330676293663)) (node (lf 68723570860085) (lf 105563719991326) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010214945) (lf 9298239971626505338924) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303956283625) (lf 84671925010446) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 92919001325701) (lf 70927023808577) (lf 8707754996888236507156) (lf 92919001325701)) (node (lf 89464347826477860678582280) (lf 1035935126880305176) (lf 129756331606096) (lf 89464347826477860678582280)) (node (lf 106115288670369) (lf 139653010145376) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274537) (lf 9298276037806919712880) (lf 7047274537) (lf 7047274537))) (node (node (lf 2080579607) (lf 3326229) (lf 140747824168986) (lf 2080579607)) (node (lf 131403384938639) (lf 1135014320159031342) (lf 131403384938639) (lf 131403384938639)) (node (lf 16107962577) (lf 1080962874132037660) (lf 16107962577) (lf 16107962577)) (node (lf 1957999) (lf 130851011411976) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477261) (lf 3342661) (lf 8781541981979301953572) (lf 33537319477261)) (node (lf 1515671) (lf 1080990367493259366) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 9297996775047603634216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303419314385) (lf 140746884644876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 123156108132504) (lf 3375481) (lf 8191246178216592326704) (lf 123156108132504)) (node (lf 95509714830349899516968988) (lf 131952670539816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1013431976714698912) (lf 8265006135112823734324) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16980598971) (lf 8781442890692871716878) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 90119) (lf 16846119099) (lf 108861181181966) (lf 90119)) (node (lf 1306097770557636643) (lf 3506553) (lf 8191291214212866113584) (lf 1306097770557636643)) (node (lf 139100906021045) (lf 98967589650476) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778806307) (lf 8855301948771138011194) (lf 6778806307) (lf 6778806307))) (node (node (lf 92369178402950) (lf 70926889590881) (lf 8191291198819703324692) (lf 92369178402950)) (node (lf 128104984289447) (lf 107212987154460) (lf 8707854109065387671632) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 139653278580836) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 7674476113383164837896) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671562903) (lf 3522841) (lf 8560289133987883630618) (lf 10671562903)) (node (lf 1071961176731410574) (lf 963877534721294388) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 1035930175722176540) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574767) (lf 8560289124092278980616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51131384569877) (lf 3195211) (lf 122056797306916) (lf 51131384569877)) (node (lf 1515577) (lf 1135039056821846128) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 9298113868637915480104) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445818464107210014896) (lf 8191147079233580695564) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1597579) (lf 139105067180221) (lf 8781650056275731136526) (lf 1597579)) (node (lf 99517413499043) (lf 3211649) (lf 108864268189756) (lf 99517413499043)) (node (lf 4228341807) (lf 125356003328046) (lf 4228341807) (lf 4228341807)) (node (lf 7852630117) (lf 9298167925027583557696) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567463469188) (lf 141304358969537) (lf 9445777882225291624468) (lf 94567463469188)) (node (lf 8560118009301034123400) (lf 136348770959388) (lf 130856648556636) (lf 8560118009301034123400)) (node (lf 126458200121538) (lf 8855301930079440338968) (lf 126458200121538) (lf 126458200121538)) (node (lf 1117024664621465828) (lf 8117261021547782684680) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10330320810210796666888) (lf 3408169) (lf 8191201133424225517600) (lf 10330320810210796666888)) (node (lf 11216124835161333678124) (lf 1144021520219095098) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098999269653364884) (lf 1008923970718318620) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1080995317913796782) (lf 7674512144379207122956) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86441664369572614550798358) (lf 3178845) (lf 120958090969136) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 105563317338136) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 9372062974519473537064) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2007157) (lf 8117504218126684389388) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 9335178535360133824700) (lf 87970862596116) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 12886040640) (lf 8191291226307494019142) (lf 8412526040113757855876)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611172) (lf 9150666041026793046100) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10403094675) (lf 9482770506747171569856) (lf 114359544709146) (lf 10403094675)) (node (lf 103915728511117) (lf 1026927928699289640) (lf 8781695135152958406748) (lf 103915728511117)) (node (lf 876623) (lf 1026913080728420380) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 140746616209416) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635278472) (lf 3359031) (lf 8560280130087163756576) (lf 828750302635278472)) (node (lf 1080969475564863656) (lf 1026937276360065108) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6241869907) (lf 1117024657037197340) (lf 6241869907) (lf 6241869907)) (node (lf 62129722695761) (lf 8707556834106585333772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122608365592719) (lf 3539301) (lf 1704016) (lf 122608365592719)) (node (lf 137451705696443) (lf 14362001436) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144036915530088606) (lf 9371900847131911159852) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16980549845) (lf 8707863078881247084556) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13355786375) (lf 1153061709118554302) (lf 96766955749396) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 16913031292) (lf 8560289158177139441734) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 136353669906516) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 9298194966416557129828) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516071190675) (lf 3293453) (lf 114359544709146) (lf 99516071190675)) (node (lf 61027123601455) (lf 1080971124496269356) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302181903) (lf 1135001672419213340) (lf 5302181903) (lf 5302181903)) (node (lf 130307900350637) (lf 114358336749576) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 33537319477275) (lf 3350935) (lf 7305703376888051138596) (lf 33537319477275)) (node (lf 846777897163456660) (lf 1117015862219309152) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16846119067) (lf 9298113863140357341214) (lf 16846119067) (lf 16846119067)) (node (lf 132507192074449) (lf 90169349013516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10625612834976808796184) (lf 3285391) (lf 140752253354076) (lf 10625612834976808796184)) (node (lf 35738221977629) (lf 136350046027806) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212113) (lf 9298023799943902789678) (lf 123710025212113) (lf 123710025212113)) (node (lf 136905574121656) (lf 8781388847497343172622) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 9518673074317735018500) (lf 70926889492573) (lf 8191291195521168441358) (lf 9518673074317735018500)) (node (lf 124255955353763) (lf 3375485) (lf 122057602613296) (lf 124255955353763)) (node (lf 139101174472877) (lf 117659287601196) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 8855392020763685584954) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 70926889394241) (lf 9445669795834234535956) (lf 221195)) (node (lf 128104984289445) (lf 107214061027356) (lf 8707863116264642429008) (lf 128104984289445)) (node (lf 9445602263833815416992) (lf 136355548954736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7584161833) (lf 78074452492296) (lf 7584161833) (lf 7584161833))) (node (node (lf 14429642899) (lf 3391773) (lf 6936714450018637217824) (lf 14429642899)) (node (lf 26941189365801) (lf 1080971125033140276) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 1144016568389681180) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332567638062) (lf 9445804897225986129928) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302559) (lf 3178833) (lf 140748495257636) (lf 1302559)) (node (lf 8120639541) (lf 1135043454868357240) (lf 8120639541) (lf 8120639541)) (node (lf 138553499295962) (lf 9298167911833444024360) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445818463007429755056) (lf 7305757406889440149516) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719037) (lf 5903651739295679725588) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 1138716) (lf 120958896275516) (lf 99517145063557)) (node (lf 8523341855) (lf 139649654702126) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132963) (lf 9372026958916594040896) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 9961593105863866925062) (lf 141304224751857) (lf 7674566195271317061658) (lf 9961593105863866925062)) (node (lf 26941055082509) (lf 139651063988252) (lf 130856782774366) (lf 26941055082509)) (node (lf 663623) (lf 864777994168942620) (lf 663623) (lf 663623)) (node (lf 1117024664621465768) (lf 90169080578056) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10330428900450345582600) (lf 3440943) (lf 8117504229121800667168) (lf 10330428900450345582600)) (node (lf 106114751783081) (lf 1026927930309902400) (lf 106114751783081) (lf 106114751783081)) (node (lf 1540278906820018198) (lf 1026943867054456860) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1974385) (lf 9445399575458545303564) (lf 1974385) (lf 1974385))) (node (node (lf 105014166282395) (lf 3162463) (lf 130853695766576) (lf 105014166282395)) (node (lf 16711622809) (lf 131951596797976) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 9297969755648862617644) (lf 140202833862875) (lf 140202833862875)) (node (lf 8121131061) (lf 8781587004781436207116) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 11074117765) (lf 14093889002893577404478) (lf 9445453623052120358932) (lf 11074117765)) (node (lf 6912548903) (lf 14362894422) (lf 9445669823322025230406) (lf 6912548903)) (node (lf 35738222010417) (lf 116561118134336) (lf 35738222010417) (lf 35738222010417)) (node (lf 13208364209916567371814) (lf 9372062998708729348180) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 14161240211) (lf 3162371) (lf 96767358402586) (lf 14161240211)) (node (lf 130304812884133) (lf 1135014319756378152) (lf 8781695136252470034526) (lf 130304812884133)) (node (lf 1794243) (lf 1134999473395925020) (lf 1794243) (lf 1794243)) (node (lf 62129722662957) (lf 8560081958509419560968) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85232590831888008332066826) (lf 3506487) (lf 9445804910420125663264) (lf 85232590831888008332066826)) (node (lf 11363464596172608667668) (lf 1117009268907638868) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8255168603) (lf 1144050653250650140) (lf 8255168603) (lf 8255168603)) (node (lf 62129722499121) (lf 6936696424625011425292) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191210140627843104910) (lf 3457383) (lf 129756331606096) (lf 8191210140627843104910)) (node (lf 1548349) (lf 16643981340) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 8855446056262632734764) (lf 53332690051105) (lf 53332690051105)) (node (lf 16443416757) (lf 8781713105571002810380) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 2105473) (lf 8117414150532183326740) (lf 13355901063)) (node (lf 31339370061861) (lf 878294296514854936) (lf 8781695123058330501190) (lf 31339370061861)) (node (lf 141300197744801) (lf 125358687682646) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274597) (lf 9372063007504822370404) (lf 7047274597) (lf 7047274597))) (node (node (lf 810731505810817156) (lf 3244303) (lf 8781587012478017601562) (lf 810731505810817156)) (node (lf 11142328850567662002214) (lf 878300895061114926) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1712209) (lf 1008901980485435420) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 8707800026287440527368) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51129237069845) (lf 3522881) (lf 7305757420083579682852) (lf 51129237069845)) (node (lf 1098981675319459988) (lf 1144037459983581280) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 68725718605853) (lf 7822194198753371848744) (lf 68725718605853) (lf 68725718605853)) (node (lf 132507191877809) (lf 103363488743436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10625756967207516225560) (lf 3457393) (lf 140753058660456) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 95668786282536) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025113761) (lf 9298239972726016966702) (lf 123710025113761) (lf 123710025113761)) (node (lf 8389615707) (lf 114358739402766) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1335429) (lf 114852675792889672658419804) (lf 120955809267726) (lf 1335429)) (node (lf 55528894308389) (lf 3473789) (lf 140749300564016) (lf 55528894308389)) (node (lf 1135012671898730668) (lf 131952938975276) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15772442787) (lf 8486529196882861523002) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 70926084087873) (lf 129752305074196) (lf 1155085)) (node (lf 101716705222793) (lf 107215269134364) (lf 8781695128555888640080) (lf 101716705222793)) (node (lf 827477) (lf 139654620758136) (lf 827477) (lf 827477)) (node (lf 128108608659625) (lf 7674512142180183867400) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7895918115861830975622) (lf 3490079) (lf 120957017227296) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 954865384912748602) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820693) (lf 1116998268757737500) (lf 6241820693) (lf 6241820693)) (node (lf 132507192090799) (lf 8117206980551277395980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 34636831121423) (lf 3342675) (lf 8781650068370359042084) (lf 34636831121423)) (node (lf 3825541145) (lf 1144052853146370172) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701915) (lf 8855473075661373751336) (lf 69825498701915) (lf 69825498701915)) (node (lf 1666398940121808978) (lf 8707709956493916209164) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 2483101701) (lf 139104664527069) (lf 7674539170375017906196) (lf 2483101701)) (node (lf 125906229502117) (lf 13087604776) (lf 130854501072956) (lf 125906229502117)) (node (lf 17114341567) (lf 123157382692916) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132901) (lf 8412724220483030745172) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95668115988618) (lf 141304224686273) (lf 8707583863400931000346) (lf 95668115988618)) (node (lf 59926672416781) (lf 1080971123556745246) (lf 140753058660456) (lf 59926672416781)) (node (lf 5436399625) (lf 1026907583170199580) (lf 5436399625) (lf 5436399625)) (node (lf 7449960547) (lf 9445471630853560107016) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520954912905) (lf 3309873) (lf 9445669802431304302624) (lf 88520954912905)) (node (lf 132503030833321) (lf 1116998270033264704) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 1144037459110920220) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946225) (lf 6493947545257412608012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 105014166282383) (lf 3342687) (lf 127555966140476) (lf 105014166282383)) (node (lf 11585104751533025091610) (lf 10603446300) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202833862815) (lf 9297996777246626889772) (lf 140202833862815) (lf 140202833862815)) (node (lf 7852564565) (lf 127552744914956) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1006706695) (lf 141304358985951) (lf 9445471637450629873684) (lf 1006706695)) (node (lf 11745435815) (lf 15302418532) (lf 129755660517446) (lf 11745435815)) (node (lf 70922862567457) (lf 131954281152576) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 9298185957018279116896) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190542357) (lf 3383707) (lf 103364428267546) (lf 46731190542357)) (node (lf 1062952877965025444) (lf 878300894926897196) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925259) (lf 837764092583575580) (lf 1925259) (lf 1925259)) (node (lf 13429734148749317144620) (lf 7674737322161552801800) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 120409073901723) (lf 3440955) (lf 114360215797796) (lf 120409073901723)) (node (lf 103916265447589) (lf 1026938375871692886) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 7895981169550786134046) (lf 14967087323) (lf 14967087323)) (node (lf 70926083956785) (lf 8117288045344570212364) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 35736342749213) (lf 3195245) (lf 1818718) (lf 35736342749213)) (node (lf 68723839311931) (lf 94568603549726) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 8486529189186280128556) (lf 70925010313297) (lf 70925010313297)) (node (lf 1693423836756607032) (lf 8117234003248553295886) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 2751668233) (lf 70927023841345) (lf 8117459186528457113620) (lf 2751668233)) (node (lf 57727649128457) (lf 878307490654584856) (lf 120960238452816) (lf 57727649128457)) (node (lf 106115557105825) (lf 131956428636256) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129454243881) (lf 9372026979807314968678) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 954862087049461892) (lf 3178773) (lf 127553684439066) (lf 954862087049461892)) (node (lf 105015240155279) (lf 1035935128356700206) (lf 105015240155279) (lf 105015240155279)) (node (lf 16107962577) (lf 1135002771930857500) (lf 16107962577) (lf 16107962577)) (node (lf 1135039063399415980) (lf 122054918258696) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 18143888187405) (lf 3227973) (lf 108862657576996) (lf 18143888187405)) (node (lf 1396149973103722518) (lf 1117018065000661092) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718556701) (lf 7822203205952626606120) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303419347153) (lf 122055186694156) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 123708011454623) (lf 3473779) (lf 7674737344151785357360) (lf 123708011454623)) (node (lf 68723570745373) (lf 123156577386536) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474209) (lf 7084387492795500675124) (lf 141302345474209) (lf 141302345474209)) (node (lf 17114833147) (lf 140747018862606) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335431) (lf 141304224768237) (lf 130851414065166) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 3408255) (lf 8560289146082511536176) (lf 88255274414894044227608580)) (node (lf 4362592315) (lf 102266258800686) (lf 4362592315) (lf 4362592315)) (node (lf 6778806309) (lf 9298276008120105762874) (lf 6778806309) (lf 6778806309))) (node (node (lf 9887652997285959254020) (lf 141304359002337) (lf 8560280123490093989908) (lf 9887652997285959254020)) (node (lf 6789194545579406164104) (lf 123158389325852) (lf 9445804936808404729936) (lf 6789194545579406164104)) (node (lf 6912794631) (lf 1080947480969052184) (lf 6912794631) (lf 6912794631)) (node (lf 136905372803301) (lf 6051225685288554807304) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 18143619751945) (lf 3457315) (lf 96767761055776) (lf 18143619751945)) (node (lf 62126769446957) (lf 1080971125435793466) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206549) (lf 1080980466318344220) (lf 134705007206549) (lf 134705007206549)) (node (lf 131407411994799) (lf 5903624713299868942348) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 34636696870927) (lf 3408215) (lf 103365904662576) (lf 34636696870927)) (node (lf 12416622761) (lf 92369177608216) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 9150666016837537234984) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056419) (lf 8560181039900245147660) (lf 2056419) (lf 2056419)))) (node (node (node (lf 106501) (lf 9445872513900345131228) (lf 87970862596116) (lf 106501)) (node (lf 8412526040113757855906) (lf 13087653934) (lf 8781641074365243818044) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 116560715481146) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 9298185950421209350228) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812111379) (lf 141303956119745) (lf 90170288537626) (lf 1812111379)) (node (lf 59927477723149) (lf 774711504212951080) (lf 8560289170271767347292) (lf 59927477723149)) (node (lf 860169) (lf 774711497837576220) (lf 860169) (lf 860169)) (node (lf 16846266603) (lf 1114120) (lf 16846266603) (lf 16846266603))) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 129753110380576) (lf 6789122479188201341064)) (node (lf 8855301943827497320616) (lf 1144019867797536832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122060220711062) (lf 1135032458745249820) (lf 122060220711062) (lf 122060220711062)) (node (lf 70926084202577) (lf 84671790792716) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 105014032031887) (lf 3539297) (lf 1622086) (lf 105014032031887)) (node (lf 138001528627387) (lf 12080021532) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144037465621479638) (lf 7896161321232462676012) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16712114405) (lf 8560280119092047478796) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4764852231) (lf 141304358756543) (lf 1212436) (lf 4764852231)) (node (lf 15503515811) (lf 16107724912) (lf 8560280150977884684358) (lf 15503515811)) (node (lf 96718788228421268288241712) (lf 123159530176596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1071984270166999238) (lf 9298276029010826690656) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 83418980732527781374738436) (lf 3178765) (lf 108861986488346) (lf 83418980732527781374738436)) (node (lf 8707709976289488437388) (lf 1008913530458210348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 1026915279751708700) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 8560181037701221892104) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 981886983751221386) (lf 3178813) (lf 127554355527716) (lf 981886983751221386)) (node (lf 103915996881045) (lf 1135024766928781398) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070931) (lf 8855301933377975222302) (lf 14967070931) (lf 14967070931)) (node (lf 141303419363565) (lf 9445453618654073847820) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 35736342732825) (lf 3342701) (lf 2097280) (lf 35736342732825)) (node (lf 33539064438813) (lf 116558836432926) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695248) (lf 9298276000423524368428) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141303956185273) (lf 7674566188674247294990) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 756688309476966532) (lf 70927023743073) (lf 8781541973183208931348) (lf 756688309476966532)) (node (lf 97318121824421) (lf 1080971123154092056) (lf 130855843250256) (lf 97318121824421)) (node (lf 141300197695665) (lf 126459138850916) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642341) (lf 9372063014101892137072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5838675991) (lf 3375385) (lf 8191345245313766752282) (lf 5838675991)) (node (lf 131404458745999) (lf 1144021519413788718) (lf 131404458745999) (lf 131404458745999)) (node (lf 16107962577) (lf 864793387331960860) (lf 16107962577) (lf 16107962577)) (node (lf 69826572574827) (lf 140746616209416) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129505521677) (lf 3162439) (lf 9445624768634053771300) (lf 51129505521677)) (node (lf 1564839) (lf 1117019164512288870) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 8855301938875533361192) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303419314353) (lf 7305703363693911605260) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1008911880453079192) (lf 3408249) (lf 8560181059691454447664) (lf 1008911880453079192)) (node (lf 106115557187765) (lf 136350717116456) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564941984) (lf 8855301945472603127860) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17114816747) (lf 7305757407988951777294) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155655) (lf 9372081034554964132026) (lf 8781541969884674048014) (lf 155655)) (node (lf 11208532131) (lf 3539321) (lf 8560226095687728234544) (lf 11208532131)) (node (lf 139100906021037) (lf 102266124582956) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181492323) (lf 9298023806540972556346) (lf 7181492323) (lf 7181492323))) (node (node (lf 92369178402948) (lf 70926889590849) (lf 8560226080294565445652) (lf 92369178402948)) (node (lf 128104447402121) (lf 107213658325020) (lf 8781641085360360095824) (lf 128104447402121)) (node (lf 9445602264933595545760) (lf 131956831289446) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258153) (lf 8559919828922833928200) (lf 7047258153) (lf 7047258153))) (node (node (lf 10268893319) (lf 3162395) (lf 8707908122574102265882) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 1008913530995081268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 1080966172666970140) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 8781650052977196253192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569869) (lf 3260747) (lf 127554355527716) (lf 51131384569869)) (node (lf 4362543157) (lf 1135039060579942512) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 9371900844932887904296) (lf 139103322218709) (lf 139103322218709)) (node (lf 8892402629997261095088) (lf 8560081960708442816524) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1335443) (lf 139105067049149) (lf 8781695092272004923406) (lf 1335443)) (node (lf 125906229436579) (lf 3277185) (lf 8560181066288524214332) (lf 125906229436579)) (node (lf 4228341791) (lf 131953073193006) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 9371954901322555981888) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 141304358904033) (lf 6051252716781923729434) (lf 1171471)) (node (lf 8560118009301034107016) (lf 136352529055772) (lf 140752253354076) (lf 8560118009301034107016)) (node (lf 117661100425350) (lf 8855392002071987912728) (lf 117661100425350) (lf 117661100425350)) (node (lf 9150666052579048063144) (lf 7674566185375712411656) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10330428900450345598996) (lf 3424553) (lf 8560136014899087638560) (lf 10330428900450345598996)) (node (lf 11216124835161333661736) (lf 954870336271843392) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134155184283796) (lf 1080981565829988380) (lf 134155184283796) (lf 134155184283796)) (node (lf 1144046262788374702) (lf 81373255860236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86441664369572614550765582) (lf 3195229) (lf 122057602613296) (lf 86441664369572614550765582)) (node (lf 16711688377) (lf 116558433779736) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 9372080988917983051816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389599349) (lf 8191291194421656813580) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10000343173) (lf 9445872510601273245884) (lf 8117288049742616723476) (lf 10000343173)) (node (lf 1368103) (lf 13087801408) (lf 8560226107782356140102) (lf 1368103)) (node (lf 35738356260913) (lf 136351925076026) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 9298239993616737894484) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 9482770506746634698944) (lf 1261594) (lf 14161191059)) (node (lf 130304812916909) (lf 1080956278874701864) (lf 9445777921807710224476) (lf 130304812916909)) (node (lf 647179) (lf 1035920280117379100) (lf 647179) (lf 647179)) (node (lf 68726792478821) (lf 7674638242969750470664) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 828750302635262088) (lf 3408183) (lf 8707854082677108604960) (lf 828750302635262088)) (node (lf 1482805) (lf 1035944475614822484) (lf 1482805) (lf 1482805)) (node (lf 8255152219) (lf 1135039055815114780) (lf 8255152219) (lf 8255152219)) (node (lf 62129722695729) (lf 6051252709085342334988) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7010483411371519295630) (lf 3359079) (lf 120960238452816) (lf 7010483411371519295630)) (node (lf 1126004373065261210) (lf 15033171996) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1843297) (lf 8265105209906579554348) (lf 1843297) (lf 1843297)) (node (lf 16980549813) (lf 8781650055176219508748) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134610055) (lf 1153061709118423230) (lf 8117360107336654782484) (lf 10134610055)) (node (lf 1384489) (lf 17046790270) (lf 8781650087062056714310) (lf 1384489)) (node (lf 141300197744829) (lf 138552693194836) (lf 141300197744829) (lf 141300197744829)) (node (lf 1908841) (lf 9371981942711529554020) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3326221) (lf 8117504225823265783834) (lf 117108257235091)) (node (lf 61026184060943) (lf 1116999921515298860) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 1144008871808172060) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 8117504215927661133832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129505521691) (lf 3375425) (lf 96768029491236) (lf 51129505521691)) (node (lf 1098981675520925860) (lf 1117015865977405536) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9224371956933029675162) (lf 9298194927933650157598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 132507192074417) (lf 8117306059743079727116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10625756950164884652056) (lf 3309935) (lf 127558247841886) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 138549069316126) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 9371810776238875213870) (lf 141302345490653) (lf 141302345490653)) (node (lf 140754200363192) (lf 96766553096206) (lf 140754200363192) (lf 140754200363192))))) (node (node (node (node (lf 1106053) (lf 70926889492541) (lf 8707800029585975410702) (lf 1106053)) (node (lf 1351717) (lf 3391869) (lf 127555160834096) (lf 1351717)) (node (lf 139100905971885) (lf 123156845821996) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 9150539925943575281722) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 70926621089889) (lf 120956211920916) (lf 1155211)) (node (lf 101716168319113) (lf 107214463729692) (lf 8781650092559614853200) (lf 101716168319113)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 8559928836122088685576) (lf 8121032745) (lf 8121032745))) (node (node (lf 10671546503) (lf 3490077) (lf 90170691190816) (lf 10671546503)) (node (lf 35737416622125) (lf 1116999922052169780) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 963875879145439260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332299202606) (lf 78074720927756) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18144022454287) (lf 3211601) (lf 8707854084876131860516) (lf 18144022454287)) (node (lf 4362543145) (lf 1135043458626453624) (lf 4362543145) (lf 4362543145)) (node (lf 138553297944788) (lf 8486529186987256873000) (lf 138553297944788) (lf 138553297944788)) (node (lf 1007733) (lf 103363488743436) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1089541) (lf 141304224653533) (lf 84672327663636) (lf 1089541)) (node (lf 125906229469349) (lf 1597468) (lf 122058407919676) (lf 125906229469349)) (node (lf 12953575611) (lf 102266661453876) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 9298276011418640646208) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9961593105864873598986) (lf 141304224751841) (lf 87971265249306) (lf 9961593105864873598986)) (node (lf 59926672416805) (lf 878300893987373086) (lf 140752387571806) (lf 59926672416805)) (node (lf 860231) (lf 954849988058529820) (lf 860231) (lf 860231)) (node (lf 1117024664621449384) (lf 8117306057544056471560) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 88520954929301) (lf 3457327) (lf 8191291205416773091360) (lf 88520954929301)) (node (lf 132503030849705) (lf 1035935129564659776) (lf 132503030849705) (lf 132503030849705)) (node (lf 1540282755446259734) (lf 1080987063388209180) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 62129856946281) (lf 5903651734897633214476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122606352326811) (lf 3211615) (lf 108864268189756) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 136349643374616) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195679) (lf 7084387488397454164012) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389566565) (lf 9445669791436188024844) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 11074183301) (lf 14093889002893577273406) (lf 90169885884436) (lf 11074183301)) (node (lf 3154436131) (lf 15033524320) (lf 120959567364166) (lf 3154436131)) (node (lf 35738222010401) (lf 123158187999296) (lf 35738222010401) (lf 35738222010401)) (node (lf 13208337187768711561254) (lf 9372081013107238862932) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 945840594210685075) (lf 3227907) (lf 8117360110635189665818) (lf 945840594210685075)) (node (lf 130303739076749) (lf 1144021519011135528) (lf 8781713156148537688168) (lf 130303739076749)) (node (lf 1925315) (lf 1144006672784883740) (lf 1925315) (lf 1925315)) (node (lf 68727060930605) (lf 103363220307976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85232590957989897477251082) (lf 3522871) (lf 96768029491236) (lf 85232590957989897477251082)) (node (lf 11363716799950966136868) (lf 1135023663659057236) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376087579) (lf 1144052852273938460) (lf 6376087579) (lf 6376087579)) (node (lf 70926084153425) (lf 7305631306099873546252) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8191210140627843072142) (lf 3506535) (lf 130855843250256) (lf 8191210140627843072142)) (node (lf 35738222026805) (lf 16912449564) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 9150593961442522431532) (lf 70925010329681) (lf 70925010329681)) (node (lf 9298276040562678857908) (lf 6051198666989325418510) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13356032135) (lf 70927023841401) (lf 8560136008302017871892) (lf 13356032135)) (node (lf 26940786647049) (lf 878296495538143256) (lf 9445777909713082318918) (lf 26940786647049)) (node (lf 106115557171377) (lf 131955757547606) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498665) (lf 9372081021903331885156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 954846693886673028) (lf 3260687) (lf 9445669799132769419290) (lf 954846693886673028)) (node (lf 11142328850567594819598) (lf 878307492130979886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223439) (lf 1026916379263352860) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 8781587002582412951560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537051025421) (lf 3547567) (lf 103365099356196) (lf 33537051025421)) (node (lf 516153) (lf 1144037463741677664) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 8264916056523206393896) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419347177) (lf 114358605185036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10625756967207516209176) (lf 3482023) (lf 140753461313646) (lf 10625756967207516209176)) (node (lf 33538661785629) (lf 102265856147496) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490593) (lf 9372026949020989390894) (lf 141302345490593) (lf 141302345490593)) (node (lf 8389615675) (lf 1163278) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1597573) (lf 114852675792889672658419772) (lf 122055320911886) (lf 1597573)) (node (lf 55528894341157) (lf 3539325) (lf 8191345257408394657840) (lf 55528894341157)) (node (lf 1135011022429913260) (lf 136350985551916) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8634112179769926238370) (lf 9298185936127558189114) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1206980094170578948) (lf 116061638510497148122693696) (lf 130851816718356) (lf 1206980094170578948)) (node (lf 128105521225897) (lf 116557561364508) (lf 9445777915210640457808) (lf 128105521225897)) (node (lf 178127595274244) (lf 139654889193596) (lf 178127595274244) (lf 178127595274244)) (node (lf 136905372803303) (lf 81372987424776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253401) (lf 3178785) (lf 127554087092256) (lf 1253401)) (node (lf 62126769446959) (lf 954870335869190202) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 1135012667535654940) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735783) (lf 8190993956846249820172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 52229017165839) (lf 3391829) (lf 8781695104366632828964) (lf 52229017165839)) (node (lf 8120639529) (lf 1144052856904466556) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034719) (lf 9150620980841263448104) (lf 53332690034719) (lf 53332690034719)) (node (lf 2056437) (lf 7674737324360576057356) (lf 2056437) (lf 2056437)))) (node (node (node (lf 73733) (lf 139104664527037) (lf 84672327663636) (lf 73733)) (node (lf 125905692565637) (lf 11543863340) (lf 140750105870396) (lf 125905692565637)) (node (lf 12819325103) (lf 131953475846196) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 8486511196778003169364) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 783713206178758790) (lf 141304224555201) (lf 90170288537626) (lf 783713206178758790)) (node (lf 33538124849165) (lf 1116999920575774750) (lf 130857722298476) (lf 33538124849165)) (node (lf 7047012361) (lf 1080950779503951900) (lf 7047012361) (lf 7047012361)) (node (lf 8255299691) (lf 96766150443016) (lf 8255299691) (lf 8255299691))) (node (node (lf 101715631349909) (lf 3326257) (lf 120957017227296) (lf 101715631349909)) (node (lf 132504104607917) (lf 1116999922857476160) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060220809414) (lf 1035953265466703900) (lf 122060220809414) (lf 122060220809414)) (node (lf 70926084202601) (lf 6936669403027247153164) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122606352326799) (lf 3440993) (lf 129754989428796) (lf 122606352326799)) (node (lf 1414197357230645274) (lf 11274616860) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 140202699612375) (lf 8265006130714777223212) (lf 140202699612375) (lf 140202699612375)) (node (lf 7852564533) (lf 130851279847436) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4764803079) (lf 141304358985919) (lf 96766955749396) (lf 4764803079)) (node (lf 11342766215) (lf 15436636262) (lf 130855172161606) (lf 11342766215)) (node (lf 35737953509409) (lf 136352327729216) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108608413863) (lf 9150666047623862812768) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801155093) (lf 3178761) (lf 8117414153830718210074) (lf 46732801155093)) (node (lf 1062946280693858444) (lf 878304193461829676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128657491771530) (lf 864785690750451740) (lf 128657491771530) (lf 128657491771530)) (node (lf 13429788193594314407980) (lf 108860778528776) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 837756402512576650) (lf 3473723) (lf 1343524) (lf 837756402512576650)) (node (lf 103916265447573) (lf 1035945575126450262) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853203) (lf 8264916051025648255006) (lf 14832853203) (lf 14832853203)) (node (lf 111225898279995991999184976) (lf 8560009903114404757516) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 53328528793629) (lf 3244397) (lf 1900648) (lf 53328528793629)) (node (lf 33539064504365) (lf 95668115193886) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 9150611975841031946284) (lf 53332555735073) (lf 53332555735073)) (node (lf 1693419988130267192) (lf 7305604285601620901902) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 9740061028098481635332) (lf 70927023808625) (lf 8191246162823429537812) (lf 9740061028098481635332)) (node (lf 89464347826477860678582308) (lf 954870333587488792) (lf 122059750096976) (lf 89464347826477860678582308)) (node (lf 141300197728433) (lf 136354475212896) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032807) (lf 9298276032309361573990) (lf 8121032807) (lf 8121032807))) (node (node (lf 954862087250813060) (lf 3227925) (lf 129752707727386) (lf 954862087250813060)) (node (lf 131404458762415) (lf 1080959577409585198) (lf 131404458762415) (lf 131404458762415)) (node (lf 1835217) (lf 837768490630152220) (lf 1835217) (lf 1835217)) (node (lf 1135037413930598572) (lf 127552476479496) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537319477269) (lf 3260741) (lf 8117459195324550135844) (lf 33537319477269)) (node (lf 1564857) (lf 1135032463510175844) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 9297942731852075089960) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303419347121) (lf 127552744914956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 123708011454617) (lf 3506547) (lf 108863462883376) (lf 123708011454617)) (node (lf 95509714830349899919687724) (lf 125355600674856) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 141302345375905) (lf 8264979113515059462196) (lf 141302345375905) (lf 141302345375905)) (node (lf 16980599019) (lf 8191147080333092323342) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597575) (lf 141304224768221) (lf 140747018862606) (lf 1597575)) (node (lf 95119098552483) (lf 3441023) (lf 8707863098672456384560) (lf 95119098552483)) (node (lf 4362592303) (lf 105564793733166) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 9372080998813587701818) (lf 7315726437) (lf 7315726437))) (node (node (lf 9463480452) (lf 141304359002305) (lf 8707854076080038838292) (lf 9463480452)) (node (lf 8560118009301034123428) (lf 125357412614172) (lf 122060555403356) (lf 8560118009301034123428)) (node (lf 56630687948871) (lf 8264898033328603856920) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 7305604282303086018568) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 31338296188949) (lf 3227941) (lf 8707655924293503942688) (lf 31338296188949)) (node (lf 62126769446953) (lf 1116999922454822970) (lf 62126769446953) (lf 62126769446953)) (node (lf 134155184283858) (lf 1117009263874179100) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773485231) (lf 6493920523659648335884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52228882915343) (lf 3490135) (lf 108863462883376) (lf 52228882915343)) (node (lf 12416622745) (lf 94568200896536) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 9298239969427482083368) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056403) (lf 8707754992490189996044) (lf 2056403) (lf 2056403)))) (node (node (node (lf 2483200005) (lf 9445872513900345131196) (lf 6493974571253223391252) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 13087703092) (lf 8781695117560772362300) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 123157785346106) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070778040484) (lf 9371972926716181774420) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5570207763) (lf 141303419248833) (lf 8707601877799440515098) (lf 5570207763)) (node (lf 103915728511141) (lf 783718703467708456) (lf 8781650099156684619868) (lf 103915728511141)) (node (lf 7047094281) (lf 837761893560287260) (lf 7047094281) (lf 7047094281)) (node (lf 16040943843) (lf 120955406614536) (lf 16040943843) (lf 16040943843))) (node (node (lf 720660063086346376) (lf 3473717) (lf 130852622024736) (lf 720660063086346376)) (node (lf 1080961229026328744) (lf 963886881576763476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 999917328870719638) (lf 1080990361923141660) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926084202545) (lf 8117261023746805940236) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122606218076303) (lf 3162467) (lf 120959567364166) (lf 122606218076303)) (node (lf 138001394393243) (lf 12482723868) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008928926708973726) (lf 8265096202707324796972) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16712114389) (lf 8707854071681992327180) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 9597689991) (lf 140204578824415) (lf 120956211920916) (lf 9597689991)) (node (lf 11745419399) (lf 16644137080) (lf 8707854103567829532742) (lf 11745419399)) (node (lf 96718788228421268288241696) (lf 125358553464916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1071984270166999206) (lf 9372063005305799114848) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83418980840616371656237074) (lf 3195149) (lf 8707755000186771390490) (lf 83418980840616371656237074)) (node (lf 1433647) (lf 1026927928967725100) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 1035922479140667420) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091627) (lf 8707754990291166740488) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 8043618172539877081226) (lf 3277117) (lf 129753378816036) (lf 8043618172539877081226)) (node (lf 134702859460773) (lf 1144031966183538774) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 9150449838557864919070) (lf 16846151899) (lf 16846151899)) (node (lf 132507192107217) (lf 90169349013516) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 53328528777241) (lf 3162479) (lf 122060555403356) (lf 53328528777241)) (node (lf 68723570860077) (lf 117658348077086) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 9372080991117006307372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754200461544) (lf 87970459942926) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 83572078723204) (lf 70927023743041) (lf 9445624759837960749076) (lf 83572078723204)) (node (lf 92919941079177) (lf 1116999920173121560) (lf 140751448047696) (lf 92919941079177)) (node (lf 141300197695649) (lf 131956697071716) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584161893) (lf 9372081028500401651824) (lf 7584161893) (lf 7584161893))) (node (node (lf 2080563219) (lf 3408153) (lf 8560280126788628873242) (lf 2080563219)) (node (lf 855780697969049742) (lf 878304193998700596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 954865381221548060) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 8560280116893024223240) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 51131384602653) (lf 3408201) (lf 114360215797796) (lf 51131384602653)) (node (lf 1564823) (lf 1135033563021803622) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 8412670153098246389800) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 132506789224625) (lf 7674638245168773726220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123158188531870) (lf 3424633) (lf 8707755012281399296048) (lf 123158188531870)) (node (lf 106115557187757) (lf 138549740404776) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564843680) (lf 9298023803242437673012) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17114816731) (lf 103363622961166) (lf 17114816731) (lf 17114816731)))))))
set_option maxRecDepth 524288 in
private def p34311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157429d5457a882003c05854558aaa21642f385c0a8a71f1441f5449811e5122a28c093289f0314423544d81225122a25c0312871512602f80b0a88f05ec04d5445818a15840ac5443864a0b7c05a54418122027aa1fd40b0f1150f60188098a87750944c85439898a50c259ec163283602f49ee40ff829e054407f8b3d034d50de42c85c09043208441687a2a86b0194254543384e24cf2a18d42b013150be40982bd030e50b636b92f3013511fe236847f070550ae97986d6a8531954254542791961c6c4625425936624d2a11c1b70b7d50862569258a83f008400980a4a83b0a6c09c8082a837022401c8175012d5066040807f07520502a0bc1b1036a0e0aa0ac24d25a9504e01c809d28234bcc36a540f9366276aa06c4d10b7d502e38984d6a813043429c538b88764e2a5c6c40306d20d9c1e1804f044a03140164b818fd621c4382884c966b0e7c1b44b318ed213ea474cb31166a2e344458b8091af23a450488d6a80f1dec27d41d186f60ddc0e853b7a76e297aa02c5e90b19262e4c584caa807239c4b28992a80310d424248db93f2236a9ffc7970fc54fde17f82610e452ce626985c127ee16f250ccb3914314ff647593fb941627529fcc3ad26354fde0498091086604440e353f58d464f9a9f9c4351152122a9f8c56f24152e26437888317112e465c8887117014fbe0a583b4a7db0dec1bb81c6a7d7259c9f4ca1b14314f9e1d587e0a7cb153c0cf814ca7c70dfc24553e1817a05329efd3d7013125ce5058972a7bb053497b88dca7b704449ecc5030a754f5e473896512f54f5600880210406102c076496d92da25bc50b493d940224f24a8ca1b12a14f4e21e82fea7a31a649e74a45948a297c43d8a66a79f096433053c588624f129e6c62d0f454f2e08084ff0a594f260e68350a78f0eac9c248ff91fe0d429e2c255065a0bfa9e1c6a10fc14e861c693a0a78310fc38d93bf84aa0c229dec3ab0f761a8c3f053bb887e1c925b2c3a3086a0ce42424b2b96562d924cdc7ab25da1f5c59c899aa6170dd49858922a6a718dc1204b3d86ea4d4c4894b2b96562cf29dcc18720dd250e0c28f3e91a7234c4a153a98fea218a4cbca11132d3d3e7a784ad1ea104a69d48128970b102c1cd87c706d12ce650d89fa96632ce4443888316612ce65c2889116714e9e1cb93a6a76f298c4438a44a76b4e8c13d492993de24a29d9c80107954ec67a48f73275f059c79953ad8dda210a5b6c0d90ae2052c81c4b3d967a224c5b653ab92d627fe50089fea75323445024b2b90f221ec595539181264e429d3c27b274b1f5c9d1c92913de280a9d0c7d7069e073649d89fc839307241bf81cca73f05b4797539d83ce4e6e46f939994162462818d03102e241b29cbc7c710814e56469896ca72743fc7de8163228924065008900a72310bc1e149cd93de27329c7c7bd271a0de43f049f18f820e843f048ff91fe049a46ac8d513e21e5247fc93b11fd4e3630586609277284449d538b9002219a4a2c8d5128a0dd29c4c96b124f280449349c79436271a9c3c12706ea4c2c47e53858f761f824f6c9ef13d940b60be902ca7071f2c1b55381887e21a49bfc2f30705240e0b88163208d23464688902a6fb20043d1537ba29e46ac15d8f6aa6f30af48ce5377884a4dd63f783b2a6e7286c4cd43058fea2192181c30306fa0c129b7d36f01b94dc61038264a6df25dc47cc9e511f1211e2ad81589087211c3cb8842a6db1fec1e4536b8212191628185388c7f0dd49858966891b0974309865e828f18fc3cc8644827f051c1bd813e891312341bb8488a6d3389c72d88911cbd4d9e7148e7b10ea39f26dbcdb710f6374a9b2c8ab26c710d4433536187520a929afc04d26694d76047935488fb11f423583828143023c167804d01414d6e4eb897593f225d29acc3a3054a4d5e1be8484a6ab012c04f4d8b874e1f9a64fcc9f2692362a9a9ca01129112a624784a8a6a30eac3f34b6597222d944408b348a4f14e41bf88668a4314843cd8526a69f1e5c3cf851e85830b04050492f93de24ba153c2590cc50a861508379054d4d361d587e4a69703ac2915349875a1f9a9a3c3ad0fc94d1604880b2a68709849a0c60b0cbd4cfe3de87dea67b00ec156809926770c8c99cc8df141624ca99bc091016202cc040807f022210f41d492e8a66b023c05053338c3e1b52998c11d21314cbe471932d93ca26a2995c6b909ad4ca63bc84faa64f25e4490c9b312414c963af86b90de54c8e17380aca643158426b531f8eca13e204cc08901314c763b886f2a6371eec3f140ad811602b210cc04304e2188c10c5319803a005498bc29901014c561d5829ca6270e94245497d941225f2988c01d002a0202987c7350da94c361ba89392617286c4a2530989624962983c28b01014c1630f92b4a607017405653018526020297fc75f09f14bae22087f525d54bf646e92fb941223a297cc13307054bde5048906a5eb242450588eaa5e7276c4d988e4a5e3238448fc9f9123d4bbe2b787b1103126e64dd89b8a5db13fc29552eb8b6a227443352e984b20e0a973c43b10020f1a972c223046200b2971c42103b61182390c72125c3098433252dfa5be39c43408d96a5bf19a43378d9ca5bb096432f52db8cd2180c31552d9821214e2142c297050a0e0a96bc387079e117296ac6030c99) (ReplayFast.packedGroup 6 0x204c36b89d313aa27644ed8a09141627944d989071232257c4d488e528d6530a0a7cfa5029e439a16ad1bd09b2029405a82b307ee114418582d905aa245424488431b76203c4099288922b335c24fc8bf19c10e564dd891485ab0c2c26c84e3016a0b54a5282d905fa0acc1fb845107290fde0bd817f1f490e5666b8ca919b6120c0ec83a519310b5626384c5250e50bc7d640b5898e1314898912d285e3d42052c0b5122e17fc8de84d924f646f427284d9201246f405a8395122e0c2c2448db90b8e136424f8165014a06fc87240a582ee059415984510aaa023c8de84d9098a343c40786d713aa276450589e5126628944af88971092171405294c5108e0334064853a814b023c185804b15b202941a3832507ee0b7c1d880b7088601a4033949b05a9343e846944f21dd2a56876944f2115127e8de80b5072a245c18584891b7211442aa808f201a3f442d98a951a26343c26b849f0e2234427e8c4510aaa0c2c244808f152a344c26b943f0e2a1b042e280b700ce14ec3cd8503107e163a6dcc4d922552b66047804b064a0b7c05b801b00ce517407a4917a37a02d427084d90bce49da1cac5c709ca13641858fd10bce12241ca8f111fba05ec2288bc0872b171c7e885e709b20e542288ad91f560ac40bd8917288d2b6626c84e30b8e3f442f3839508a21554272830b098a0acc56c818d037e3f6440786d713aa276c50589b312322394a2394a302ca3cea56cc0910912529456c817b02ca05dc79d944f1e492b66048900d05b236e456c948aa01b1e246894fd189ca138426c8fa7251a403489782b502f61144a55891791ca237c4d98a0b126a246419281eb05be0634a5240b5a37a02d448b8ea789b213947f64917a982245c68b495da5ee257268bc4d92399245e2aa8fd1011e0c2c24484d9098a0acc753845120261b5c4ea8a0b1266245c0df8d1726aa531268bc451011e0c2c62a87891a2e2a542c584d70f8a1b0441f501389b2203c8e84ea7856613642629135101e114c36b89d5141624cc26c832505be51b42588ea69fa3139426c84c520863f44788900f1fba404c15a880f2856511a821c4e109b213147d39291251a0ad4407942b29553f4627184e509b215541ca84511fa240467d582b1288e23944d98935064a0b7ca52818d037e053c8754fd188a2138c27284d9098a0acc7e8818d037e3f6440786d713a627544ec89db1412282c4f289b3120e24cc4af88e5288e0c9c1928f3b02ca030612584e309ca131c26183f907f60e24212814d01820bba7eccfaf029e43ba7e8c2b308a20c2c27184d9098a52942e082df1fa2203c36b89d51416517a7e8c489292e4a721cac091098a44c489a8f510566203c36b89db136623941ca816f030242b4a329042872b131c04d40b5a37a136405a91cc829f059422884c709860ac4a2388e511ba237c4d98a09141624d44838919064a0c9c0a6814f03ca092c21280c1072a0bba05ad1bd09c6139427084d9098a0acc9ed86d713a6276450489e5120e257ca3c808f016a40348088fdd0aaa2164a2a84510b7a063408894611fa205dc9f083f91fb20ec40ae858d0052033441594ac816b02d4a604917811e510a05ac4c505661b5c4ec89e512be275450589331232274c504890709c6136489980b528aa06340df81c328c25314228832505be51b448b54c582ca05dc81a491783ca245c81a811d1d41245e9f0905a816b114426384c3064a0c9c16f946d1dde09bc8c0804d016a06340df90ed02ca245c0a683fb03ca422c05c8347022e03b205ac08f016944ce27184d9226651540c681bf038642b4a30904302d64f82a3cc4c505664f6c36b89db136623948de84e509b252aca3c8f11288e3f72a55c4e109b23e9ca23912ea8f346f415984c527b61b5c4ed89b311ca52ac26c9455031a06fca3c94471edd530e26384c3288e3cec0b293e1029a0fec0f28f2501720d1c08b80f0a8f33d44856816f28f152ae27184d92266511c7d653db901246f427184e509c21364a55900d202215549ed54aba37a202427184d92956530627084d924ed52aea55927ca97f0414a0c54aba8aa070ca5554bd91c6246c0f754bb8eca13d2a5cc5bd296f044429d54b593f223da4dbc9ff136d52ce4838a0912e152c612a8300922f04749f081e5120e282448b54058aaa5012a57c05f008a0202a56d4a909ad52ae2aa85e710b216249ec85bca9531b0435f87a2a94f06dca1b54a5812202d2a51c45103d5528623f83830fba232aa4fc00f003a0b6411f53dba8aa21642c493db0b795276120949b86b60e0aa4cd2672496139c922526789ba136c93354978e360b646dc5495817a036aa49c5f309ed50de2f79436a92321842e0548f809204ec1478086a91b1da48e1548b8e2a135aa44c2d919c1521e21c94858ff60f12a41c4930f455206022809ea8ff0e94241547d8b9615eaa3dc347043951e626384c313a6276c50489b3120e23940a68003013951de2fb8b30a7c3131c26193e0a8eb17dc27d5473826a01faa38c2d9182951be09b8382a8db017c9a2546b8a2215f2a34c8030789519e2f584faa8cb06fca27546385660ac47cf48e792ca239aa23c4c7288d518642c85550bce162ca2e85bc9237279448d545f92660c92496ca0b134d0bbe4a48a01125a0bba4a4c94906e9517628d853aa8b7272c5008a1ea8b3)) (q (ReplayFast.packedGroup 6 0x282603580b09403015446e92fb0159093e4d688188493093c124832293f3017c99b49f7811a2cf24fac089282527be01c900e93cb0acc6dc49df8f5a4e824e1c047283927065c48b90937f02349f2490382d2240a4ddc7cd26950b0604782c082a302340a8414d811a0532057c08b015d02a604580a88157022c0554999883a4b5a04bc089012d026e044809a813b022404e44e189c225be26c926692b725bc4ad490592de24124a4ca0112912596500899892c725944b1490b92ca242a47dc96511f523ce4b288f2929b282c4a645539376154a4cfc9bb133d243e4dd890e840b27bc10249b393de270a4c0c9ef130102d650880b4935b284450749a3942227024a9ca1112a52436508890c9257286c4954911943624424cac9b3145125864d9896093132794513400d93f20032304ca090c11251e5048946919b282446649879412277a4c2ca0913591e564fb8794930727d43ca4609937e18222a9c9a30aa514064ca85008997261c265494d930a132a4a5c9890995251e4c184ca86eb25341ba491d92960dd2467c94706e9081648e8204801b233c00648cd919a0032842c4e501164c0a5c0c42b1701410e2859408a0270eac9e150118d264e3a5b2c8a916c9211e049884682b7024c0ad41578126055a0aec09302b9057e049815e894b123c25240b7812202da0acc09302b1143e248850e8147023c05144ab891e12aa253c48f094d185e249861681630244058409f811e027a456c8ad277926c64f289b0a01f02240b480bd27ba027209bc383026e0d6c076500d8ca61e8a271c55909c5402e178838293cf26cc4f34fdd90961c327ecc5550bd2508a7b1c1351ec53f46027823e9f4f01847d34fab88d20bdc1a14fa780c60e0a7b1cf2f01dd3d46359870c9e5f006c03e4f11811e5202776c2bb22a1021e14c8085810a003c04342458be213ea11ec291070500561228015047902ce048806905f602ca774c1bb0705138e2ab87a289c3526427084e3251d0a6e14d83829dcf26f44a7c37512de253a484ca0b12113a9e4ff87d0934f4e644d34ea18d5e1ab430586649d2b1f6c46542d5812215840df82d49d0b376c7a68f3702ce3e426edcddb02c605f486b4ddba24605c48554db9856a3db246fca0b11bd368e11582a09b1b124426b4d17856a46da688c459246d343e2f284f69933024ca2249a9935227944bb4ad98aaa162a16ac2d502b12a5654a8fbb02e63d0254ac16f030e43f2512c7ff10cd27ce40986d693b700c413a809926720c9a4eacda31b1a21e46d349cb8bda13da4afc515212d24de99c8324926b0b646ed491980be2456023807c920f52142c643c788720f1a47bc8f702f605940bf8f3e91ef23dc0c381731e5d23de7aa816f2161131e62d8c4f10f2315a226c5d90af50bbe2f58b3081ff14743d194a90926135a052c4510649015e8de84d9245646f427284d9201202948de84e109b203fc048945700ad053e50089ca80af02948de84e109b2015c07fc1b72391015e8de80a500ae024427084d9289a053c17780ff1d0a05bc0c08ea1289e3a52177c2ef2502061c7d342ef85de3e940b981851e76511479242ef82de06040c38a2481ff0bbc04880ff1f4e05bc0c090e9289e421207fc091098e17a42aa9455292203fc22644c79f5605bc0c090eb289e422207fc0ff098a203c36b944b13ba131c46cc965126d131e07f809106160c9419382df04ce09bc05b8f630036003c00e806900ce05641c18f3b05b205ac11d835b1e4911367d7816f0302343a177d44d08a60bbc7428ee91de2061ca2a8ee685df0fb422980ff089a0bbc263944b030e4a12263cfa51f5e05cca5385611e7511367d3944b25190bbea2a8faf28964a6a0a7c0a5289a46f426c805701fe138426384c5029e3a147748eed05de50bc77342efa89a131c26294551de2203ca16414f896246f208dc00f07ed03fe15991cc80af024427184e109b2131c26292991f5a4a3c0db942f250e015c0b781811529015e26284d909c64a641598fad09c24a3c0db944d1dde00c404c88e51366276c36a861911c227e447b88df1416236446e8a09120e24d4a2584c7285e4a1c048830b00ae0c9419382df04ce09bc05b949f2301030628187a280af138427184d9251e17a402b81d309ca131c2618445089a0f5422383e7018203fc1358077022e07f2060d0ed108e07f454a80b9022e036a052d1bd014a136491540b593e61e52052d1bd09c213648e491bd1a2e02d405291bd029e3a9c48a84d9037e03040b2817f21cd030648a81bf031a0acc26c84c515b21b5c4e989d513b2282450589e5120e2464499895f08a20fec1fc84e309ca1364192832703ca0b7ca36811b01823a8208dc389084a092c08d82ee95b3204c8e34915811e139426c8ad9122a3fb256cc16502ee05fc512d0e7288a420a48ad4490566138c26c84c50986473c48a86d713aa276450589e5126626a48e3857b0bb247442e3845110b217042688ebb064a0c9c16f82750e4e1d8c8e549159026245248bc01d047d245626c927487ef007411d42d5803602c20a7cdb9237902d605291bd09c2136426384c5016a4a047d3942f251902d605291bd09ca136426384c5016a3c44805942f201d02d68de84d909ca029405a845109c640448de84d9014a139405a83f708a2138c26284c305660b540c681bf029e) (q (ReplayFast.packedGroup 6 0x7c05842c9808a0b22aefc84b0b4d577616280a2abb7004c04f542ba8560272aecc4750681575e2b081af0b7d57567d38080a83b1524a0e55d3935215f2ae8c9631355242e48589aaa8c304d4023846908ea11eca568fa701865182ae7c1ab016157360d5944cab970bc497c55c9a80613ca9eed3dd02b1571e09c95c586ae03b2ae1c0390306025aae0c1712b7f00f404b46c78d8e125aa7bc11d02c202f406e88f525f64bdca7b5389871e4e22adec23b047e1a744f855bb90d2218c1bb93feab731ea43e855b7895a12c477255b58e3256ce130865ea74f01d434793a6ab631fd42d89364937b24144de55af8ac2056aad6c5b126ca1e7c96c55ab805a096c1c1538984f64e24230412b81f6076409547f78fee1fe426b55a988562132ad3c00f003a090a17ec2fd2b4b06d4a52534d80ca50a2464c8c9118e1eec9a655a380761884ab155a18be613eaacfc7ad0fad56763f983b4ab371ec42ba8818ab3301ac9a255978fd6213244dc89b087e1c6c182559590ea117e211845e8a4f1e5c3cd85b10a4d564e38b8868ab23108422f540ba8162192ac7c88707261f549d5845eab1b1ae437a558b8fea219aac4c77109e951f62a1947caa9b022c0cf854f2a9a02aaac3c55509ad561601d958385760262ac0c001012d55fe28794c0a81b50342de844110c955f6494893eaa5f54bc89a492584ee2494315557b8ab6162a492c9a3124955e6268858aaaef1f4c9d5845caaeb012c99a5573806255c60be80968997132cab7d32d0aed55b60d79134a9671be437987f7296555ae0db80b0aad320bc2fa858d09a21bc2ab3c7a10d85264e4798992aacb500c04b55638daa55869798098a88702f4a21555f80720262aaed2fb1261556e30584a8aab3179c2c6555789d2065c05755558cae0e0aaa9c39f028155462b081ceaa9f1ae4393554d91e6262aaa0c1bf193146063e59540929746044a5554b855e1accaa395228387070c0585549800e01daaa3d40f129555160218627092d550e02e84e50155550611a8366aa7f169429484a6aa7b0b9c057553b82ba521c0ac553980ca12a44fc84a6a64713ac9915537901a17642bf5535871a1f4aa99c38106013ba605e8ee8aa63200421dc43b10c954be21c815caa5b26b440b42c985924cd2a95c1970b9a5402a34c1bf0ac202c4a5284d700360bd4a34815eaa5350fca7a88f3135553de02a94f6a97f52fc03f5527831e43b2a92c25d0c260832a91c627261d5486473809caa3f044429e530f8d664c3a14dc287053554762738946a01702c4805934491f723ec4d542fb85f60bf41c1551b8a365302805c43d20155466024805f260d545e285853aa87f1734a1f5515818a0572a89c4d728d20572a88c5550b11543e06385310a1d5436113802caa170ddc0e54ee98322153c0a6499d888a0cf20dec1bd1dd1265e27f852b0a32265c4ce550982723e9aa83c0b901b9541600e8240aa07123c9955501a9ea53fe0f394fd923623baa7dc04900fd53e60378382a9eb13a4a7a54f7831e4f869f080aaa9eb065c05554f388720f12a78c05d09ca063c0b194ef81564bf404b54ed906a14742c753218d72024c99054eb873e0512a74c5cb0aed539e32a86a8a9cb0b2405154e3a7ae499aa70c09729bf23e447154dd855a0262a6dc2e729a53f463e08fd0a9b3156c423815d0b1a06b4a4254d7a98a4212a11c049284553561d1829ea9a713a40cf80aea9a3088401654cf81da1f3407743c78ff60f1aa66c1b72899532e0599417289953262fa858ca98f0e741b354c591d6530e46f8098a9831af4a59c6bb0f4552b607680ef0f9a0d9aa55c7cb06d9529e05e8169137d528e11d823f0c720da2a3dc511092a51ec078549f91ce262aa4dc4e30f461af426b54998cbe525e3d08538a25f1ae43ad912e91af4a6c46b8076a8d713a4a3554918412194c30b4fd187421f8a07bcfd106d103c607b801301e1522e2b187a2a90327244d1862aa8f31bc46c6c8351046138c6c687a2a8df10dca42546b833e02aaa32c51501b95186505807ca8bf20a43d145b78a1216dc29c545d90121bc2a2bc8dd0139513e46588c90fea21aaa25c43b100221aa9e6c6332799511e4e6891ca88b02c40338382923f247c470809ca53713ac94d54438a9e262c485814ca87f150c2bc52f982764be2a1bc97b285b239c04b53bda77a5072160c04d0581508e149807ca6070104981541d817a05b40a65413900a0f1aa04c10b021e00b29f2d2fb01554f760d6815d27b70f14a42879f0f2e148c2c753c3901a1d2c36d46c78d8e15f29ded4b324cd4e8600d807ea7331e84321538f8caa12929aac80d0e961b5a9a5c9a50af14cde7d3807ca6071b549ad9266a5af0a341a2529b80aa4c8a100c48104014a6614c8342a52301ac16f80b6a51b081c0164a2392b6288a942c18300720272940c561286d499e28a8496a39b04cc50544a18c8e128209bc04f026d46064f3870aa2a3019404041518a9202f40a85135818a0562899c031012d245609a8914a2630be49a2512f8caa1c92877c54f13dd43b602a80aaa1d70ad4a1e50ad825e51ba855c0550159422e4b68818a11301ac05b500f818a03ba5c8c099000202b25c4c80108760f1259ec2e7210928a60cf89bf144f001c0554a1b804e03b2508c6b305ce1c32507c06b2851282e14182950705) (ReplayFast.packedGroup 6 0x86aac7c7a72b1d5be62c786190a22125ab7bc8330b195bd63f9884e9553065c879446195521182b79c39d0f9608bc1b556f1a3460ac48d856ed8972483ab75c4bd241d5ba63f9859d109d1f963e087e49293016402d8948adbb0e841b447e587421f92a70c3a10f820d9a9eac4d505861bd29dbc76d2b4128de5168093218e28dc0b891d2a7234e448578171226d4e460b1817d21e128deb748a3722252d0686a8163224129160b78a4182f642ba51bca450f9a2d040498091146e080c0fc85870bd217d40e887e3276e477251bca4529c22d0426993912dba16349ea8a37148228ee1ee91b0946f00445a080210736134c2c693d5295a07ec21987cd011e28dc51d8485105e0b6251dc4d50046004400c802109020b0c19583370fc620fc3fa8a670e4e297c5278a3b14b61c1443c92baadbb4e440fa96ed2db94e461fe9390948b2d04269809300220084077858f0f8e2e1452296e7adce058c0b49044adcf40dc0ba90ae948b134c2c7858b004200440778093012207e42f485f525d607443f196e702d2291487d56e7948a4262a70c09320ba2da60b490c69683134c049808f29c203acb7590c722263dc4516817123a6162c0f985e92dce28c254bca9716d215d45a04927924e09dab77c35d23055bb6520814b14615bae51696e98126023c86381631ee15b9e0488fef033e4752b72c79f10c95b8eb718fdf0322405ab71c19f031e44e2b70c2b523b123a647491dca9c3023c7b8809329c2431ab6fc83b0de95b7604990c6a9c30d1c08b905d007202f40b494e101b52aa69d587d4952f2a5c2b88573169d2a5e54b856f1551579624784912c89293e5288a4f005950061d388a5280152fe21e807f01025794a5f813904aa0e0ab6dc0812bca0a6ab6cc7bf268d5b5e42e81b90b815a7e9a4935101091696b4f85a4936b23cc4da56d5815e557419256d386ba57f2b68c4531022225ab67c17d01355b362e385c086470c8c1c78324ad970aac05256c98562061c04d54dd80765372b63c8390f455b162aa85e50b815b0e94d82e72d8158e62749638ad83557419156bf8bae13ca165c04d05955af6267872a85970b2c99a56bb80d20c02b5cc81f0f455ade3358bfcad6b0e7c1b256b3841a00b2b44c06b13225a244f384c90e115a9eb5380acad63045c0f756af899e00b2b56c059032602aab55c0c5226a158c42396a9a99e147c0774917801e245ab53c8f113ce1c32b52c01d091a12a2b51c68f17f15a86305865cad3f26d447980aaad3b011499a569b85ce4cec04d5699858a4cd2b4bc39d06c95a561ae823aad2711e420c569184fe081c11d568f85160d12b46c6390c621e8ab45d5c92b855a264c8898d13ce26142d385a3031a14a405b84ab05be191c38756878b925a1626d84f2ad0711e423a878aad03204c359942aacff0e7c0758142acfb0934b3dc6030c9d59e626e873309e559de27a85b1271d59d63b884f8ace7287c427435f847e0054104835f0f4559c616880a2829b15240b3814caa7f150c4c292fb0b9a53d40cb80532a7d59be26886df0b1d59b615a8098898b131415d86d4a8730ad4a1c566b935215dab34c1110a71599e31a86f8accb129c0849418acc705f4a16c57b285a26aab30c5610a620334287565f8bd61dd427a52ed836e28221b9d5eb013504b608092ec824b04b41b98124acbb0e343ea54f980da53e2b2dca2911b959663bf86aeacaf264c2795655a74a09da28cc4ff0a31594e1e2815caca3592493d564f891e135ab26c1632b7d592e03584a6ac9312ec77c435386a624ec4fe959eac8f0e942435645821214eab21c37f06ee0512b20c9a313f958fe0079504a9e70574a798158ac7b009c120563b97322ef406b8bc2937f02f44df5639833e43b2b1bcbc3092a2f22b1acc5d092a31cab19c7ab0fa958c62c387c5107958be2da962d888221a26d4c4a90a75335e1cc80fb12910fa61f483ef07ba37d2669cda91b56334c1e78cd69b5736a41e983d91b5558a615e96289b5f47a415e91b49b5333546d483e51b5d45ae158937923553e568b58f94ac574954256927a9d2b20ac74a4dbb9b5a36ec7bc9629856e457a6ddcdad05720af47af4dadac5236ec6d683cf1b6958a6b148daf07b636aab14c3d507ce36a2b13c4b109764902b12d25509623be24cbc59b132d588e080899aa2e703ac8b956218936494ab0fc107020600b2b0ec03d0131586e5fb868b18fd58664198590a2d70ad48b55617931a13ca514d2f725f613a4514561584e20d2c10e56138eba5632b08c62d09c547ce086802ca2e71f341b5516ba2e647cc15b916aa2e70ac415691729f2b58247ca82ab1ed1583e41587c90b2102a602a80a8ac1b1facacb88192c1726b450e5389883e0c4c1259388ac130ad415782b31ec154d63d69534ac0f234c50b49eb93fe27aab02c6791a7d580e4a88a0cac0319cc344868d1b2d57fe03684a8abfb013c07655fb818603b2259c4b3097f12fc25b8ee4897f4904259c4b3097e3b5aafcd2f5137d57deafb95f90d1a19fc6c955f9abee36743438e68abef1a2434786831b2157d635984dd128d57ce3a684f2a7cb01549f288dcabe3063429485a8abdf0ad439a86d6aa0f045ca8355ed8306570caf5d32f0af157a62a184db1299579e21e8300abcb043c082807eabc700f4ab855e1a65a15faa34c1bf28d2)))) (q (q (ReplayFast.packedGroup 6 0x600628e87a2afff25144918278afeb04141c1555586b657f2052c2b301494b3e3a08753259d270e4e1955509515fce21b8300a8cb012414797f2a5230c940c69290a893059c01b811d017a51924f9c2b313e5481e25e92069f47495ca9191749dab0b7cacc49f993f25fd47d196272b6e3b524d3c1ef134e15fa4b1c96313b93e8ea248fa2affb02342a7954a9f475fd47d157fb88b2174c0f5534b8a8617340bc8515269508f6140823cad9b1acc4c789e12cf25b3438657f98192057abfbc4ad1f315b3642496ccafeb12b425d89f91dae512425689f91f315fce1ad823aafe3503c36c48cf92a6233aa1fc179287d5fbe06295fca87f1454a1f57ed8ab6056abdfc08d2f7d5fa61ae814093f35fa44fc57eb8c4e0abc36a57e980d612a432b8a0f2bcf2824af39598afcf5f9c8ddd1cb095e46eabf3c4b91dd712b492949f993f23baa923c43309053baebf397e9289212fe25f924709623baabf4cfa9095e3e5abf3c4bb097212b476e8f9d2893017c0229449297e51b24fcc06b094e12a4bf38f6f13f23b92bf3c4bb09723bdc03584a9094e27e47da57e59dca3b0e25d8ec2afc712e47da57e19d763b0e25c8ec2afbf05ec0f557dd8ab65452858c5d908aa07aa816c903205a05d40c190b0a05b240c8169038aa1b08e4a864ddb812a23dc6ed57db98fa31fc3388c80afb300f40b8857b2faf4cbc04e41c380ce070a2bdc54902e215eabeac35d2fa711d420c566f89a21bd2805c069201544060358a090362402a86dd0db02de061c88050dba1b605c491e51238df259bc37b5041a246061c0c19040a247448c0c09046afa3140c28f57c9af924582be7c2f5036a02dabe3d7c701095f36acc82f505e25f1cbe5d2f90109136626e84d91dc15f2615b91b8923304d448c5145858e20ec37c5049a28a060c82457c7ab320bd4504805f052a12a4253811125d15f1616396deaf8705f4a1f57c189b65efe2a789469dcb49e425e8ee4af7b1dccb3350e98a92150c87457bb80be011c98b57b989ba425a888c10b020a57f2853d11102e2429abdbc1bf0161247e147807c843300f4156891f04315ed61e5843726895ece0249538af630314027835d01e9522e2b2948aaf5f017ca3956858ba25a12bd6c4d10ded5eaeae48096af5306dca5257a7802e00ac11d57a58f960d9aa22c7970f3a1902a0bd41728895e8e0888382a80b20eca024fdd89ce3f72bd0c84b19215cfe08281408a6704342995681857a5a02b0ac03f2c295536274954c93f301144fc53bd80824ef2b99d3a92e7d55de3d797329b570c7cabb4b9189be2e421f4c3e91b55568e15d95a294231cd4508542f811250ba0e6c38d03995b5e2f796d6ae3f220cb8f54f7806653da8b5c3cd22d54de615a9378ab8f011cae34eed857a3bb2933c04124cd5d1e2199746ae6b19a4b9a5717871a5c5ab48c0492d215c0e2119702adeb10a4b7a567d8cde59f2bcfc5f52c31567e1c6959eab3b10a4ace5281835e4a020a8c16d02a150563379414ae2b102cb8a579d915e4fe28b9c39f22e54f6608493d8a0271ef4809579b992a316c4438c96af3311d41a2530180924c0207bc0f700295e5e2ad964eaf2b01949835793820a073abc8c5ed26515e3e47195beaf1b174c42585a8af1710c418357898f361f8abc3c83b2ee95e1639a870aaf070a4c042578180ca51cabbfc7050b4d5de637f80acad53013cbbc4533821214ccb54500f808e04d480753bba7761c8ab86c0492e195c26043877f05325c2427e577d8c161a5496e577b8bd2162ab4ac04f2d29538e01e94e32b855de61ae928d215a57f2bbbc5152a89548e1579522aeeb156c2c75773877606b40ab51cdaee601fc8e68080aee7018c03092f914160212bb8c1af2edf15840ac576d85a24cd2bb5c5cd2ed3150caf657679356239cae149078bca241abb2c5e509f55d8e3bc84f8a8e7011ca39530780924c1abb0d44d2bce51b2bafc2e726795d761d687e29ec7011c7b1494b89ce252abadc0e50059160e2c184d6aeb30154a7a48d591aa283440c575789ae520e24894829dd3058477457558f7e1f7aba9c5b510cd55b62b0956ca82713a4a9f415582aa504a2d2c19709d217342a185a4aea313a4055574f8efe13f2ba6c1f300fd54762a1951cae971acc39786d4ae931db427c513180be44c2a80c1972a015d1e0f89646a8df101ca37574588521fcc1d98a2310990736b8b81cd2a695d0e0628156a51b123c037928cae8304240a0573f90d24e2c21a84148e3f1c7c26b573d8fde2062b9dc7af0fde1b2c40b57398126023c742c8f71d095cde3e680eb16695cd6128870325a95cce1f597318da2205ab97c4d3167207c42e0572d8f521a14b95c3970fa51f661cb868b0fb15ba621496e8a7ef135404893f706055ca6979809a824f03f4093572792a24dd2b92c95112715c8e50989ff0fa955de1c7868b0f5a2244abb5721886e0bfab8fc7a70d161f4ab8ec24b04ed5c6e3d98350ae331a8c9a857178f5a0d3ab8ac39b2e271f1c1b3571191620e9c98d570f912659763d6965cae1b0a2c11f570b8f761f7ab84c1f706895c1e3f783b4ae0b10fc434570390ea5c063f5884ea7cb104c21b83caa2674f9489952d78efa4b5ab7fc7d510325bf64d689fcad4f13acb5356fb8ede1f8a51bc08f146e3dc2ac1c03d2b064f5caa252f1a5e2) (ReplayFast.packedGroup 6 0x406425c9008a6ff5f2c21b937eaac300f4ab0585d901220cc36c922b13ba0604a905857b0ae080ab6cd6d90b214dfebf78ee49f573eac9bf5857820a07fabf7c78128e95b66b6c88caafab0afcbea57cb886e3b0aa65c3e7180910de240809501121df421b985d05320d1415494cb2fde615cc3386272f96021409a98690bea61bc4bc8971281e473c35984eb128e1b642a088090b1961be36295450a225e7c16d58698c4e0aa401e927d0d6613acc34986daa8a61ae93a8515210161a62b691c6af9712043be829925323eac17997cab0cf5fbc8bf5857afde4024a65c48130ba1df414c834505524a6416f8437007a3fbc26f809911ca2374470940f12424bec4ba80ad0012014c8ab86272a8a086c288947312f66164a6590972f3e0d2c91a497ba69a614a2b6c08912f225c44bd940f128e239c36c856d013947363be8655239a57fcc2b8284b0cb3ab477d862730b31acc39986d4886f1df414684370bea13f4c2e804922a25f66c2991c4a39b1df4c2c4437851a1df4240985d00924a64b47808501024c64a3a915105520afc09a801b00c647341848437087a3a843ed8b35048218bcc29922b30ca43940ff91c70b8e204cbec5865a916057ac31d863201147363be985d0092120494c82f72399618e2569004b0bb617475e586186f20c22c2fc13504055a060c39680b0bb5fbcc28585bb0aa1f0c35758598caa50a435695ff00de1f741c1985785ee216c39458558d5e1ab43058642b0a312ec8e2584d8c4e1b62bf7c77d28e95b3612f95aaa60700f40c1851526061b1c94255638be22cc2226c17d08991b1e26488e3265a23844ba86c6889b203422655398ab61632a88c4af2565532e84b9267254952fe22281eea8af011c7d150ef86ba5fba7d1c05f28da52fca2649f98be2501a277c5e52a21131639986b32ac5046608c91a285c705a4a9c9456823347144fc803d0232613c33382e3097612b4c2894cb0e9a0ad4b3696cd11ca237ca07898f1f46131403584a909de191cc2695231df64ab4a269473031a06ac84b90ef21f161368c585512309532eb159651231201aca66944d28e60ab4955818d0356425487790f69dab0ab415a918885c7613c333811913f200f425d84ad1daa532c3a682b52d9a5ecc77d82e31dea137403584a90c8e1542bd9c05f26015b3601e966d11be23743a68089299a06dc77d82e321121374afa82df0a825b32a65d62b2f66594276ac667309a017c48f94ca8233444c4fc91d9309e046476a44c5acf213cc8c5862709893b5601e966d11ca503cc2882b51daa548c8ab4ed5a316189cc2a411993f247643a6803d2cda237c4c7968523aa27e4c2791d930a200f4b3688df131e0464b3c91da8233175c8e985db0b8e27e4c2791d930a2614c03584a70a6a12a4323874d007a59b425d88e513ce155408c98571daa0b92c2bc06b25763bec84b89c3038a21742e05855a61e476a08cc5d713f2613c8ec9851041e1d3401e966d11be263cb4284bb11c225d446e88e5281e0ad4333808930aa125c312861b23b60464afa58558b8e144424a982bb0561b6ac29c4ad237961462568a0f2379613e25c91d6b03f4ac43119188afff1acc3979332a90b11e40fe533b8186607a925c42f08031004a42421d81ae08727a8c183101a50aa74fce9f25293c1e2498209005907b62e9845903d93a7e257924a8a9b1adc2a689468b2b098433145518d661ccc044809911ca237446f89e72bea263c384859509e5136650c884c85c700f4b3688df131e23944f3940f11ba0ad404484d91dc213cc35995f5261e171c36b87ed0c4a186c2b58ed90aa23b6c2ca854b1ea21c2405a82e3139259ea2a8c5410d6606dcb6685c105be0b8c4248f070e12006cb3d983713923a7c2a880b48aa74cecb3642e589ba613a08cc6b32cda2394a0795ef0fda2384a5a9425056a05d42a980dd03c6047c08c8325064e0b9417197fe8aa702fc05e8552b0970ab48bc584987360e0a8a7c2bb229d610e34c8786a77b189c4a5c54927790236046854f12955ff603584a92f7f566413095e693f327e48e2553989ce5efaa20c0c70a3d3c1e0db80b693f327e47b884bb095a3c1c8fb8ec9008a54e2783c4ad0976610cc259441008a0134c2496511d463c1c77d8ef52ffa3ab2485d84712165072c27c6b30e15610e25684b9097661340229842b09b3bdc5078ed6b09753349768ed6b093003cae758478a9214540b68578b08b14ec2e2584380be02cc17e92f900fd61060a38c7e9e0f137426d84d925da3c1ac1fc22901e160f62888590836b12a45048657036a06c414d97ca929b153c4a689e0b0772e141205839936618aa182c89f060960de0d58846b06b5cdc1b487c70b2160ce82184aa923f012409d891eb063095414f549582ca04741a59494b05f4d6c36c582d8d665472c15c8090b2160a628192d901d9609e01395fcb04b22fc2444795886a21a22a9c5530f295786af08976b047200c1e458218a2a44dac0fc0c5039560761048616aab31554aac581b8d661b5a42fc85f100d6066120802701e9520630194810c99605e4e68a02b02b16cc2ff581390921caaaaac1392aa9446e359911aaa670dfca995811a81e1b6aa21c08d2885603e1f381ccb01b0324016580b8c4e459ac04c741256d601e0238131018603bac02c37d0395600e147827f0705)) (q (ReplayFast.packedGroup 6 0x54460468201293f12e425d856d2f9a3bda8cbc80f052943961cb96549d6b0aec8b0408d843a02324f1c4b124a10236046820113c63ad47ecc2011fb24c14898949e9fb35f34507935293c7278c98294cd276d278e97697cd1fb1023610e808c92333bcc258924e843b1dfc27c408d840202348988a0f26090236436820112325ecc10e8fd9260a4d4c4258a092b3201acb2584a90d661cc4273818d03560b7c29486471fba02344f190e51362173c2d4491984024d1c17193530e62465a171c20100be5334be682991232020400993b705c6527e93e93b9895a495a171c03d0d664ee493a908105c660dc87253b9807a12b49279073306e0b8c86e53b7a4ee12b4928519790da08747ec9305232e4d4e93e84bb1df54c16adb9303ac4e3b5a8cbc6b31412566403584a903560b7c3238fdd011a278487293fb097661927ecd27709763bd210ed2ed2c4e08747794eeba53207c405b4437af9e572a1a0c77f289a021c0f984fc843b17a4ab58fd9036e1554bd480670a76170417a96e4840308041a0821d086e3bac8cb93b7254e466498293d6a3333bf495a84af21325e0492c51979dd610dc10092bb232e1cbc95a5197840210dc7758efd25760d0401e91992d02465c91b82bf05164c1c0428917026a18649814efda56a12f477e5197a0aa465a8ccc437043a0804a4992a6a0ab189c30f91989dd70874ba48eea9fff4c2477e4eeb843a1dfc27e85ed086e0d041008fff26a641547758efca0ab08041a08437043a1dfc27e85ed1ffe4d4c2f98efd010e1dac14c813b0a424ee482a909927af4a149eb9266a0ab186431384950d961abc82a931b030634829dcd3b926074c0c83053b98c4e125482a81831a394d4e044901f255e4aeca1e84eb0a861acca4f4fff843a1dfc27e85f3086e08049534437843a5d247ff8341086e4d4cb4f880d2d4e4ee439887432a223becbca926ca7730d047ff843726a65a7c40696a7007a4ee41459795010a04d4b6c861f095e4c0c83956d9a566424c3598f50a773203401e8efb27721acc7a8942b02e23a5cab68ea2ad4f12f4959943d25e60a52b4fd4111de65e54ab0d2a1095e493aa08c4bd25414d4ea49821ca2bb1d248ae84af1dad457677b8749897a12c492944379ffe10dc3988743256510de7ff821d0e9213f41a085f322ba203421b86b31d124cceab086daa2bb460c95286270d661cc48ae47498e923ffc1a0872d26a64cca9dccefb1d6a3bd29a9d353086e1acca88925700ca51cc7d59303212d10de4068436a6a7203477d956105294cce3968341043a524c8c18627254a465e359915daac21b52744c6270c3e465a3a4cfff068212f43a492b3230e1cb4a1e86b31d113ffe10e877f2e921d261a0821d09fa17cc3a44eb589ce4d4a3a4c03d01322394a0791db23a6203414a421d843a4712262d2b51dfa4d3492c421d897612e43a4820f098a087477b497b857e0cf23a4d1c5097612e41a082010d8a00f4262814730de406477b92b50132137c3a488e511be5a7ca07898f19021b6c44284f2898b12ec25684c51d6a25ec76b4eb5a69a3af2262d1c5098a12ec25c96a723ad13168e291db068200f426291569d67604447244c58c4e1312758c72f0e624a5a744c62728210d061a084af097a4d1c75e979523790d0615e82bb05520d048eb91b108ea1d9c1a2828d22ad0d0615e83411d1248ac8da82bd040248dc3bf84fd0be617b47ff9235245a5b649174e89857a0d0425684bb24620af415d916f1d9e4ee4912434188ea45748eb82bb055208043bf970909fa0d141a085f30bda0a3416f93331d5e3ac47448eb31d6a5b662749352a6674ccc7f1515d88ea0aec15482010d8a5b643c1915d2d1e5f84b6c84bb23955b669a39851238a5a9e25691bd27723af2a47d32d0af94ee6146804922a14dfe03284aa888706b42215353901a1acc04485cb0a86547426589d3092a1b4a41ec79f10794d1e15d9156a66701548c5918d230a1acc398884b2d4d4c6632591be8da71acc39886d2a4f31acc39786d2a2ff060491c5009a77242722bbc5430aed3eae313861f22b92eae1ae8baa9dd71dfc146931900925e54980948f00c63a847e893530fc504de06281369757609cb4a46c78e621acc36348c98bda13f23b5c135010d1b1e4078181285510de01e9430852b1cc4c0d4201886e4dfcbf7820105760a5425c91bb2f2a45fa14ad7ef043b15b40329307230d08069bf84372012087425c861f04021dac39697ef007a46ec93e80650d6651cc9839333210245fc4eb9303052a25d493a849730ba60f210ec2010ed65fbc2b68065260e61bc93c803d01324bccc384201843a12e430f84812fde5f2c8dd917f00ca51cc14a8201026604ec36388c9141611040ff46c7afde187c8bf82950d8a051c2408345068657dc7d5934730d21eecb6c4295a10200f42f785f524ee49d4c3684e9250a060c28a8294843b1b14bf797cb028e087409a986f0d8e17d45e4909303064a82363d7ef2f9661bc362814724f231fc2788c72843b5fbc10e856d9dd646ea10ed7ef2f9661bc04282670d8a051c0329473040217d4290821c852b1b1c2b6421d807a02644728bab18be461c8498921043908060328085052a0a0c24088c930ce0802c38d859256561be3139186b0cf1104bd184a6af970124145808100ca5f9a804c4372fde) (q (ReplayFast.packedGroup 6 0x4a4e3cf883e8213042429e44a189421aa210dc34b043549b60c0834b25e20272935c0491ec9492625684b924d905560aa804500be0204b4e832928d948ee91d9293095e492291dc4ad097249aa8f7cf99095e3ed28a9c4c90b4d44c64ba8496a24b0b247b2415582aa3dc2854d6b50109429e7c981651ead41c66ea8d710cf2375a818c6f50df21aec3204eed82d2435a775c17d214d3b760be90a89d6341c40c1923a9bb706ac0fc49f5a06205bc0c390388adb142429c4345906a5d5a1a0d82120890bd608281ca85e308548c341bf907654e20aac34128ae54640aa9763068206fca3682f1289a44c417a84af068a5f1cb259435020a197c3d085390b6613da1a2d2552252495c2b690730c3e1acc397817513e90bd61a0815523ae06fea3682f12ec65134a8c91312f760a643bf808509fa041496b8ea130aa592c3cd85b30a7105560aa84b9238905568eb834100be5eec14c808502aa06fc1638773068a11bc75841bf82aa0a6404297bb06825464a3682f52fb22824b258105028211bc1d6839f1bb66154c2d879b0f2e14e40df83cb0825376e14c80852f760d04bec8a0900be12a4323818d2c9651b416f8117007a44c4396877d0d2260548e28ddb2dce444c04b88e511c6279c48d81e70bb64ae417291ee9bb706fc9b591132c6a1744b134827904e5b1a2b6d1c10576454a19dc21513bd055602f82990102005c00980852f760d04a8c8095226202442b6833b14125664b2582db086e10f40828141074a0eb41cf83450efa60546ed884302a9376e1a0833b1412592c04a95192f760a64042856d086e0b6c0828141074a0d143be9815020a376c0df96e71771376e29c936b0f361e7c41f85909b771e643614db7ab92026221bceed2c510cee2b68299010a5eec1a09519012a017c6db80b7086e1df4ba382db067536de2b6962b2f760d04a8c913105e23bb46db877d238a00f42568edd277136de02f8299010a5eec775415582aa51a46ed415585b6072c434951302aa36ec91b922b224a36dc6e74ddb9bb62ee2775d1311d420eb4758c141020a02c22b6c05f0532020400b80852f760d0404897d91412592c082877302820e941d683450d5e1b9426b85090b7214e221bc05f016e0d0c08283a502810d061a08eb10682023402f98110ada021c3b98eeb00be0d042b68437010d3ac633384b91d6115b6be6856cb0235f34b154341811a5d8c1a097cd2fc3470425791e8afaf146c06380eeaf9f2f2c5e0887f17a15f2e3e4851f0f421902aa8d55102b958a6b1491b6aef714549515709835e17b40ff56e586f2050a513c28904fa0e0a0a6c18f144e0532b6cc065094d451623a82c7107610648a296f32f315a9e1c0837902815a7e91682b723055a06ad5825f0705577e19e83792bbd48ee0c0923aa0e341c40c3909eacab05c451456278bb64abaaefc3770611449691b85db0b9e4492ae5c2990ee60b1cbcc55b78aaa5deaa88c03d030e5f5c408947caa1313442c754c382fa474a56cc5e515b1451e06280eca15305c485450b5a28e05c485a549f826a0212a4ec81d0f45526641d86f6a90f05c485b542b89d6153c0cf95dea82f20ec8915343808e0204a848084a5af0eb40a051eb867e0d14218847d2c8d46ee7e887e30f7a09028ccc06529f5458e21a8726a21700f4a6151018872073a873c81f118d428e16d833e85ef0bcc17b507782ea417217bc2f7070513be28884ee9fb33f4400a4efd819a1e8a778c2bb22150076027801d00ce5272772d4512fba521cbba4edda0e6489436392589d6b171c27e478382ea425a17cc08d1d510b8e43781cc844b203c22a83fa84032124263887b110231da046c201044a51b40464295897212b425d8edc811b08041129599011a0a54bf78ffe852b08041129599260908960468201044a0a54a8c82e32fde524c82a8eb523324f5c95342e38402089414a97cd293e46ea14bc4bd1de10a56112808d052a5fbc77e4295844a0804a4f8ee4844b080417c8089044a5334bdd95192f9a0d049db934705c63f64359951d11ba4a1482d84ad20e5089610082f505f20bc43628297051a0a54240877d2fde4b5c112910126090896048837b0fba3a849768a0900d606ac112429784021e0c14b82f505e2505a3c1c20105ea0bc436290770efa5fbc98292ed1412592c0d885390f361e0cc2a5077811a087476284bb23a13ad615d91629d13189c8ab435b85fa02cca0b4225891e1f74a2781f3075e0894119823506b600b435380cf0ca61e7c28686c309ad25360c3816f21cd1e0e3ee9416852b4774046c201011a0a5417c913121450a5610087832926023475a805f299a5734a36951928e65f3416f894d052a3a248f584af24c24f5c83e429584021e0c75a95cd2a325334a3682df129a5f3402f947329261acc39882950c3e12bcbff89d3130e46fc7ee93d720ed0a5610087831d6a5734a8c94cd28da0b7c4a6805f011a5f34a399493007a0a5440695609d6b08040468eb5214756648ae4eb5a2ba0bc49768a0900d6592c25481b12931253604482bb1d6a456c85b86b30e62253214ac7310d660a54a1589d3130e3f74851816922092536273894d1fb91e0e04682012a221e0c758d7cd23751e0ea88808d10da080436284bf2b3201ac25482f926861e0c75895b718fd3ac64368eb10e864a52adbc61f2395) (ReplayFast.packedGroup 6 0x633e3c09466b19b17642e9929e9ad71e5c3ce86429ab735a46ad87051ad5632e3d087990a3d632608298c78b6a072a882c6751b2539860cb818f22093646c638e611b2219ac6ca4e618d0a19e473058c78d1619c433e8d8eb18b1a6c9e758c38f0213e2c60c6fb25c162fe821802d0946044c29e4a2193da2882c5ec073028962ee34382f0b1230f0c1e280c50aca544a1a2c37d06ee0a720dcc8230dbe0d120d9c1b30372600a9d5c5ed036e070ca5284fb2756624429d58b98e4e1c8c1308660aa7f13a40be953ea73b058c9ce57c7abea5f1a9ceca2911ba59320c8c19102c64e74b2654a78866121297ad4a725ea58e2ac2c6272b095dae28a976a8b53253c4a385a91342152c29645058a0e14140ae58b785a255d2c5ad86702e2596ac48c79f0aba624c2e053ab8b7e170c2af989292db222c1ea845d12da5cea82ac7ef102e37d6b0183b49ba70e74b894dcba0aa4b426e3c2553121356633e95b8922704040d289130fa9355e1ce838295ef10cc0fa81ce95c7109c9ba4ad187e20f7c6fa4ac78f5a4f24a9a4abf88ba4eaca9a4abd957a2b4455f8311158d2b4618d830d15ed2af65718abd062a2b426aacd551b8e355c2d08dd29aab372c6aa85991ab1372e2cd859d1b9537e61e883eb07c637e2c59c4371ed9628e0328082a9cf09bc8dbc275230d41b60be817520d945ae8b591b6a33b0ab48ce52cf8eca539a8a7c2b5229d12fe3a692ce852b0a5425f579781265e5a508c4eb1421594e1d39652aa5f0314a975869885261a2a87c55d2a1d5ef616197bcae3f0e5cb8f55178222628a086c10d2a2d241e2aa8906aa27024ca89547b808651eab44c4e72d1162c63fe84d6ab030314a978cf6aa7f54fc2d288dd2b014de62cd922e8e6713a4045894685cb1ccc17249c380ca270a8dbd379236d62be1499150a603019498058ad8d66551c98758ab8c962fe2c54c72327762892af7c6b32bdd629e39d82e7286562960318061010a568696b8ea0a8630aec39886b3286154f63b295a0819313aca9e406d80da03242538111108d191625295ff0c89531e11094c6b14716cc32258a18ef651d2c25c2b530954e8600993a0b13f0dfc17f574da89a017cba6589d892a302ac4dcfd101d962661578f64b12b40142579018b1271c6c21f8864b03f004c00d8080ac4361b41804dd58c4e4f5a6e4cdc9306258846ea53679f56607a717d79b1c5e4d9cc4998949c5f21dc43f88711c5d625e3d092d8b127224443d9892b12b21dc4378e2ab127221c73f5891887a5e8ac47d2a70a2a4262c46d20b0a2a4192898c03d22620272a1bc03d286e125ac45c61f0c463da2c18cdd50cee375ab60d6c101590cbe1979830ac5b011cb55552b82f254aaadac5d310962f84b168c7aa92f592c03584a909f228249a28111292e56d238ec71d04c21842a94d7c302fa54a44d580013113239cab857bb8aca5eeaa64c82f2991556e032955ab10f1584049964eb10b0194254977d010127ce359873513e54d5639a96d4889b0ad4b6788e511c6503c996935509921132c41ca0909ee16ccb2558818b5e13eac3fc75f09f561f63a084dd09e561ee2448c08b0f300c404e580f84ba184c330574186a206244878940aca722ec34e87e09cbf0e9c3de88bd0fc538c6443980e99fb07dc1d2974099f30d3cabe827899ef1484062955501264d3c0248fa719ee03ac09883833006081c120802d0f92520a67bc521018a4d3ca6790ef0a3e1414b294cd39a92351443c8d2e87d3334c1f48cfd19ee0f4467c4cfd87c60f5c67e4e279c4e38c4711887f1cbd467615b919c9c6321f444a8e309c4f224444788771c4d61de027835d0485041e082810701613cde7c88f2102da3cdac38d871254e172493f587590de3162c39c20118f561c62e585cf24e961be95792770baa4a7ab72c3812dc950c64069430b0db4d1421e80b0a09361b48248f56b0db61b47de8175213961b60bc817d1e5554160249505010561a63f983b2ac2720bcb09586782e2025ac32c50b021a033aba8c0552ea161763df87e2b0b72fec5f8831717d9616621a842f100d615603584a8b0a320ec2c8583d869630dac1bc49501c160d60aa8118986b30fc61a83db18f1609e338868b17f1576616395d8aed31724bb449cd939a24fac10c07b00f200b2aaed55d0641606e2aa858e987720c43784c31986230ec1ed8c58b02b55740525811899215f2be6d2fd2b7d086e01f821aaf8f2634b3c54b3a96620d437c56b380d6123c048964b0952410c32b96b2ab0b0aecac292f330b13c1625c8f04800b0014afa50e78efa14d429886530cae439abe0c8dd2bc55eee06283bf02b95d5e41096c6aa3b547446e56c79196231c3ee885d0705439e23e85e71d2a1e8c42a90e6aacf1e7cab356998c8a163a308c6110cbd5a564c08982ac571f2c3d156118c665842153c2a72d42123411f4a1b94365a529edc04b2d31262604f855b002605640ae843927b5225e0aa8ebe901f11544079197112e26244ec5629873e60d2898d13111c1244e4ff8912ac4f20bc37c496382ee0d2c15c880f12c5153e2e8854e87630ec40af55218bb61cf42795519aa422772a34cc912c5e2f8a369c80d0da5258e11289630db5515e1cb827686db1f1c1b652f1809202022a7c54f0322058c04484e7012e237446f89852f82263c2d386fd2d09))))) (q (q (q (ReplayFast.packedGroup 6 0x53aa13ec6670fca09f2339c67315463324734867b1a7d19ce3468673150e39a46634d2b9a56580433b868f1b2928ee51d8d05198e19c46644d058d16581251dcccb1a8a19d46a047618dea59bcabf467f8866364a153c5c3196248ba13eca3b0cfe09f468242a38cee1a3c663427d84fa0a8c333860b1b364c1c15384692c850a9e151866704fa182c1cf87cb06d208e41138da5066e28dcc8482a70ec218ea6cdc2633092198423480652c85341633b96a298e719dc682450f8a1e201c3d1427d9a4a0a8c6cd8da5066e28ec33f827d2e6e245c6e780e9047e081c6ec8c8518e607dc45f9647260e590a639cc73188221e433387f31bba33146778d1b072e19e43d587d51a6e27ec24693e90df656a26eec33708fa48dc1ee8c109bb310d4c244dd790f222147374dcf873e050c1cf8da5066e0a8cb868207309211a40a04db3910a4b026d2cd9b054619fc19f827d046a586c51d4d9b947619fc1988d991b361a2c6cec679190d366ec138bfa9b3310c413098489b2f19d46444d2bac0239c433d8d9c947734946238d2b1476305a6c9d2df038d363e21984692e863a126b8cccb0cf6350251dca3b179935be0fb81449a5719fc1518235066e57da33fc2a3051653ac151822f067209f41cf846925d25f6a13ec2a30cfe09f469584691aad34ae33f82a316370a2ca7546818c32428c34049d589c6162a4a1c9d512863c6c0b98f28928705ac4a149d5830227d23bbc5c31962338c68483df245d19fe343868317f910de1b4879b019d0a8e51b839f06ce1e64b5a80e92e2a5384bd286671a4a1ddcc24847d086a275415482a30cfe197cafb8761266a62cc21b988b1c2d19fe33f8b1b1c2a34dc7318e651cce0f7464fc86f246d19fe73592370cfe19bcb5b467f99121a146cc886f1b3519b633f866d0d0e1a0c6cb467f8cfe2c6e33b867b1b2519fe6c7868f1cc50a8e1cf83670f325ad4a7097a50cce0ce415197db0cda19fc3418e7093ab0e7c1b3879929c25e94b5a866713aa0ccc15198310cda1a0c6ec42a3873e0a8c03c8661091e2c6a4eac39f29c25e944ea95f696375494bad49d5866e23de47b8dd70d1e35c247bc68717d51ddeb5a80e9073e5e94a7080e52e6e3494b8a83670f322c6cbff8e691b220cdc99a837d0f2e23dc4ea8777193e19ac3428d2a993f377467183e11b651dde19b877703ee1644240923731b248cc3bc922b193e17549164c9f9ade1a146e74777866e199cb2388bf0eee16449198621221a45c47b0817d31e5275673598b30ec227543bb964693ab045c0fb8591090248dc4329071193e2754342866f1ced327e91b86672aa2327c7c7866b1c6e5a7a64fcc9f10e63692aa8c66f042638dc8b850718d0639b66a0866f199539ae73583df07ea32fc3428d089cd739ac1ee8ccd0d0a352a735ce190cde35ea47bcd91066e23dc0fb848120e239ac70bd10507ea0f7470b4e6ba0e2364491b98b30ec22194729955118f9394e7368e6b10e6394aaa8c67917ed23de6c883372c8e22fc3bb8591028a055496f88f73166304296fd55102ad23de47b91059a7a340c1ef8cdc9cd30974c824b1b86fa1334267858f02ba39a419c833314161bc49ae84b3220a2c6c56f8a9f07ba62ca882c48f31ae23dc51744b3891e07dc27d84b29cd300ac00f8e6904ca0cc46c84e69803e123c33382610cba39a43b68081096539a626786f11cd1428e342867d15911a065658b830d022dd2734d35d214534961cf842f1a4a63ec1b34d919b224b7c73491051cc564261cf848f29f25d6ac83c5750ae62d0ac82c2632eb563f62ba857318b94e8ea2b87a7274538de2ba85731c6d35ce38394809a57331c6b983f51b31349621783c51a4a1e5c1cf8d2b06d14e8e9d187d0b1230e5c4284d2b8906289c9a181449a4b07c4c7e842f1a4a44d41e14d25899a624265dd75b099a44d48784cb3885e0f12658ccb1196634942d08d34996716742cd8d2a996332cc65885991975640e03480b0b203039407497372eb6293c5258a2f31ff15c491658fd873e10bc1b498fb8f2e0f12c7cd8f7178e15bc5e158f7979e319c2b88c78825b27ec5029373137204b45f08bb50ae2177ac7ac10113370e5c4cd521f9026061428a8d209f8b3f1415882bd243d3f167c282b31f8963ce66d8ce50ade3362c78cecf097648aab72c39f0706282cb72825704a65d6e074975aafff095cbff537592a64dd2b01c7f3055e205cb019868b1df2544c3458ed809a027ac75c5430b925272b16c1352c5963a63738842b1cf1c6c18058898d82135abbfd889135526be0cb854309be175c475898f135e02bcbbf96beb1cb17aca0358e3901a51f2c70d2fd29e9531601e94c529e9637e3ef933f0f761bc2a5ed57302fa52f2c6ec1970191636e91584b9095a489a6e9c2291ba55ffe129802cadc71ea433e87d290a31c1443b842b0fa62864428552d8ffa218aa8cc35d2d21527628a95ec8c671dbc319430784aa0c1a995c03d2a325ffa7edc091265514f650480b100ce14f2554d6e3215e2aa47ed51b78f5a54d4a9689fc8c6746dca6088290c661be28dbc6f30dea18cc316949ca2d3636c8b491b71d5d636ec6d921904de3bfac6dc27104e63b2ac6cc62122dd443689386212219635e91986211d5612dc8b658d58c1e0832700ce01079e3892c69c5b32a3d63463d0879d0acd) (ReplayFast.packedGroup 6 0x56bc009809f25b20a9c9178fbb0302426a776d6292d6a63b41424c9fb1fa63da5f4cfd5030240025efd1f120ce06047c14bdd82de3e0a54ad1f1030e05cc79a40719a4a37647589849086611b40388fd12e865cdc5ee972f0b8657945ef8a9517d231c43fb939698e33124c7b814b21e12fa62b98be907c2311c635c885254d2fa62b9923721ae22140a58c4697bf3f4461f8c7718f617042af939718f20f8464f4bddae862f749ae89d497bb0a9c96c879b0f3e21045ee8c3f18ba2f8463c814b0aea0f8486b4bdd952a16746258c9702960f8486a4a9597ba2f945f4857110f24a9a153cc6b054e2fa42cc8bde93ab2a549174071ae6e0e7c2c887c72e2601c410489d48c2f48dc91785cf245501c6b9b94a5026a01c42c5459b9f6605bc87942a78b3616746384071873e5cdc2c897130f8e0a9cabc84d30ff2155c271975b107e5a3430b80710ca613dcbf24eb188626122743c0b105fd39c60f88433039539be218825f309110de1cf80e5086d39aeb2285be9ccf61c4c37467f83e219fa6d9c3df19b51dde2e18cb10eee15bc6d94ddd90f2353a6d7c86f1a6936562ff981b0c012c6e6ca888310de352258cca37005927d63c084fa92870e7cc2496e52d9a0cfa3ccc7991e863e4c0b98fbc8f331e648da4367840e08fa153c4cd0b150a164a1828513ea060c776428592863cda13ec0e5028108ce51b827d06163494b9b839f04660cdc1988339050a0d9c10782a7163653ac2408fd116312c6e107833906620cdc1859307122e594c58ccb1b1b5e37747328b1918160f7461e4e65982e0f746234ddd983a0f746014daf97d60f745f74d8f8496439258dcbb717862eec5e68b198496515c1cb87ab27492a1e45d89f08f3305bc0c390fe854f0a14119839f06d209f41538135163248c2153c39f050a0da40748d2504660d9c160833904fa0a9c91598f122a21d9e2569224854f0cdc3bf87790f023e4cba38daf2e8638545dc428584660ce419b8d252e6e1e6c3e387cb0f32399407480e506c64cd43b3813502aa0bcc040867f086a363c03282852c8a2a1c15387791bb91d9e11987cb0f3239940748337266a5cdc072833104fa34943b38b1b1f2648e4733974703e219fc3c0959931b5399eba190d902e258da58dc76704662c663bf98f08ecf08cc3e387c10f961e6473280e9066e4cd4b9b80e50f2e1e6c19c8d25073e0a146c798491cce3a1458d81f703e212043bf87670d56195c4328e692c8a170c54a98711aaa0f7458c4e67ae8607c4805867e963708cc3e387cb0f3209f46929737066e2c6c1424e6586720cdc1cf96b5122e4c1c0a14da5a0de3e4c0c192388f331f2c1198339066e0e7c3cc96b52c52245c0fb930702791e663e597370f821f1c3cc823306720cdc13e8d25073e03a41b197dd26ba448c2c881f7117e591c1be8a871c2a1d9c355866522a20512543cbb931660a1688284951c2d08ce13e8d252e6e0e7c54387c70f821f2c11996b5050a5f749ae8da52c6d398e5dc8bbf07be2f3a70bccd919fe0f7c6904da58b2207dc70a86af05320512235c46b18920f7460c446b87ea0f846034285950e1f2c11996b50f82369427e846b08d25184bf282850d5d2c6e95090f502e648c2235cda504665ad407280e9150e1f2c3e087c704fa3494b9b839f163611ac6c9c2f302892c6eb238e1706661abc9ae9647086a111408b8d8f19a62c6c6c94da5950e1f2cb9b82332d6a03a43e08d251b4a1abc19982851c2f4cd46c796369b4b08ccb5a935d1b4937760fb82f308d618026d2c23304fa07dc54387cb2e6e5ad40728d25073e051458dc1550cfe5d0c73242f394164d0a119ca870f961f0413e973706c6399c6d282c1046607dc7374233950e1f043e58363073e3694733973704fa39c42348a270466607c0a14233ae6e09f454387c70f821f2c1b18e671b4a39c42349849144e120427e82c10f2e385c98382f304660cac37c8b1b19a639aa58dcb1b011a3ac2119d30709fa0cfc1198ddc85e713f443282f3067e08cc7314e17950e1f2c1b187c12e6e09f47338da51ce211a4c2484fd001e018c70b4e71858239be82496369cd7429491b92d1243e4b1a733d73704fa34941cf8da52c520b040fb813d02aa0a2cc0f867f108e399670a9636950f2a1c240839f06ce0da47e881f709fa04d423480e501d2385a731cddd1bb1385e6d298491bbb4a3414a4a87873e2a1c0a24da5851a1abc35682351cc531ae63d8c6b0b422f8258dce8709763ea2543c39f06d22a1c69297dd06ce09f4b9b82c11c2e38546d2839f06d22a1c1b397371c2e37741458b1b073e0d9c145836901ca03a431d8f07067e097c8f54e17873e38dc1458e170d5a398e6cc833e9c6f1f8cb8888bd0b21385e145823526861abc23587e29bbb0e7c5438ddd0289385670a90a71e85385670a90d902f642ca70ac16f02c6449a6eec39f06ce0b0c0aa828b067e4c1c218825f2c8e584c1844b1ba6225c32543ca871635373e31a86ae96373494b23839f06d20d9c1608d8f16360df4b9b91eb1b4b08d4b1b4d9b9b4a0f7c6848ce91b3632fa6d2ccbd19a2338c6cdc24b274536566a38d4b10ee353a669ccd31b2a22244388d349b2b352c4478d329b27452c9638f0b1f9652f42e385d709fa4a5a58dc39f16360d9a543c39f06ce2a1c1458144950f0e7c23583692686)) (q (ReplayFast.packedGroup 6 0x7c469297370ae6089c6b18e0f084e052c1f087ef076a435c4ad9743142e0da43d2846c844f05942b9839f046601c41be848510da120c0f88d252e6e1e9c11383970d0e1a1433c89b72e4611b24dbd737073e2c5c58a8e091c161f2c7348368924f167421697008d0f21b42b987a72e5627f44d68c3d08db0f84b9e42279aa235e4213814b07c21fbc6fa973c82cb5cdc5e1839f046601c41be848303ee5cdc23688090b22089c0b2848510da07c40e98d2519821a1c4548bc7179a15bc3e889fd140a26b44dc85e3177e2f2c3f788150e9a482a3dac7d10d9b26dc2ef4687978e2f344048cc10d9911b61138165046601c4692846c8ce72a4454c8aad153a2a9c3d5891288db0e7c1be848303e212140fb9737179e227c5e38caf0f69089e1cf823300e20df424284831a4a5cdc3e094e1280222ec4588369040e04d4113846d321251d4982446d86fa00649fb9370844f081c1318a2d1e0d059633387e50d0e199c1cf823300e20df42428d252e6e1f2cbd2822706d21f9451b8673115222d47838263054501c623686670fca11b40b2843700e208cc49382218cce0e7c14f936100f601e4117822114a61a0c5538aa50059294e54f8a53005932a66548e6d1a7532a66548cc50cd6331a654c6790d0a34da493c46d00e22f343478bb688db0e7c23687c71952249c0389737195f2f0c3d58bcc995322c43f14b4180be02da510c7052b51249e119846d1442249c0389849086637646928bc70d9b29043668bbe944307dc45b8488924f01c45e647d99ae236bc69847b5977e29045e686cd92262f42236c07108da0e7c8c097372c6d127e2c9810919610ee63f7824b072e5cac4fd895127d22514b80819b077111b63ec8071309210cc7588dd9046634942368619093e32bc49387b503ee2d0424486f910da28846728d470d9a46aa510ca210da245ac7c44a2199ce33843828b810d9628843ac47b5ae6e385c3da86190b2234049f8839f1a16353c65c8ce51226352c3e08f6b235245acb7d86f8924f349475880710fb208cc6ec846d093e32bcb9b8e17124e0ac41888ca9168216446808f730ade2f3a489c879122532a66a383df1a0d249e0388bb8893f1864b9b89271952339466c8ce719aa338c3f7886f246e63bc50692ef2e76127a654ccc30df232f46544cc3a3e236e49194cbd8ede46d2654d23714332f3c5e8886f1799249e8f88619073e1f045dc8db924661be445d87e288db1f640388eb11bb208cc692846d23e2249c3e094e1195208bcb298a1919a232f418a8ce0995333bc66e8311061a46d469c86a31989249e8f89737073e2f24bd2822f124e28666dc92330c6a46d2493cce519b2339c66a8ce3197a1ec443798ef13f65caa236c071309237646929737220a385c49381f708da16446808fd1143236cc6ee91dc924f34941cf97a5045e5cdc0388e170466122449388bd1a025cdc2c88bcf0ade474a493c2330912083cb9b8d2500e2385cc24843308363ac46ec8cc1124d28666848d4b07be338a493c86d195e28646548d4b199a249c6724ca990da366c6618ca919ce32f42ce8315093f127c66d4cc387be0c3465f4caf99d233d41ef8cd0943328646578ce907be33d2660c7ab0f62352a657ca19195e34241ef8d4a995f1f4449389fb197e333c9f496f4943333946738ce32e0228643e84cab872e092c13c4927861a363a3ecc7d9124e07dc9ae9628924f4d74aa94845872e58ca3ecc071309210cc20d8eb11bb23494b9b839f1a661f1cb89820f0142210c422886d116e22c445a87e91ab2330c3ec8cab195e33ac6918d1f1a3a3304b74824b072e0c543458927143d330e69a8ced1a3234c46978cc30f561c1426c8d029ab30e7cb89804d1ba64cd2681c68b2e5532ae699839f2e26028442188b5116222dcc24807108663ac46ec8eec8fb332ac6868d091a0e16744278a1f13fe35643ec8d03045e32fa776c39f2e26013499a91811ba62f343d58bbb17a229045e58bb7179219f4c484d3380e237641198d332e6e2f0c24481f7179e3f445e38db38ade4a9c6b8c88510e63532699d35d1dd932e66998cb90b3a353a694cd4b1972333469498f51a4134066808db31a650a8e1518d708d0f2edc34786871a753bb61cf847f02810596c2484331a4a0594268815a9cab305c3418c10978b2fdc24a8bf28eef199c330866c82cb08cc0b28777168307dcc1247779a4a612421981572b5e01c46ec8777208632c2520cbc7176a16745e847779a4a6124219815b02ae5d0c2ad80132b5e0524821877692271f4450c96f48eef0e7c1b487cb0f821e9469296b5170a01c4c2484330836376411997370282074c3bb891304521bda489cbcd178e2f145da8bcf176e22141cb89128eef10cc0fb846d013e2f0c5e38bcf05b21dda0b2cd25309210cc0ab839f2e860da43e587c1019a004c5c295af00e2376411986f1028207dc2368cd3013e48dc16c92d919623f145dc4071b09210cc692839f00e207dc0b297430281059603881f702ca6124788964280e361242198d2500e23bb4ba18f3502cb2d04520816502de3d22520ca411e652d065a08f6c8b17134c2c54e3d9caa15c42b98e3c9cab38d42ba8e549e0f0d8c07280e92eb63c1c26684cf2bca143a79ad35d1ddb554c038d849086637646929737073e01c41b48b852c521e6c64f8eed02ae) (q (ReplayFast.packedGroup 6 0xf342cd86730df22a1c36282570cda61242338e668cdb19b45f08427187d19ce37c86c5073e1dcc3b787710916106c21982571fa2399c336cbe118f231dc61f8c7b02961e9c43790548b370e7c038840b07fa10240b2816904665eb437c88bf1fa2050430098b706ba54543af87790ee20a7c37b86110cda461c113859a896b0e7c0758140854f012448b80808467119497c416982ca01c4a758465309105960388409073e05a423a816506ba081cb86813c82cb45cc0388409282e102c37c81692ce21de43b9847508ee0594bd683fd0466461c2cd90492a2a18043da9392846705a4038840922e6505c1fe840b0df259c43b98a870ef211d423b81652f5a12d414082331cd254543008ca90f6a0a9c25c8fa4854f0a9c25c912c854f058c8784233873e05a403884750281089e9c990f502ce05c47ab416982ca01c4205840905021be41fe83cd073e08cc54382a70eb6505c0b480e901ca0d74113867f04bf01a412f42278df20df411386c50f6a45a45db8bff17e62ff45fa8bef17a61eac4428427029641520b4d4172ce21be41be82272f5a04f40f8847902b605a433987b5993e63e2339cea521fe440c867827517fe2ff44428bf482d3178c3398169176e2f0c5e38bcf17921a142b792c68eb759fc153c0710816102415386b90ded1a1e28a903682d305a40b8816d1e5905a67e08169214119ce339868702962f1c4428bce8d0f31244428c3e8ce72f844428be68bc72f34623814b17c9166e5db8bc904262ee2153c0710816102437c839f06fa05941138233054e162e9a18140896b135437b425f86fa097a259d1431f76058c87e42a78df213dcb414281899e1bda12fc0912b564d12119c39f06fa059411995d504bd08b673382a7045a2f1a12fc25f00de195c254425f80e2102c20486f90ee20e7c1be876f091607c40b2823306ce45cca0b875b044e097c0728fd10d5609741318a4f1cce095c43287ff0f3e39aa12fc39f0285095ebd685c084670e7c07482330092050a129c1832b86537c071423380e2102c204839f06fa1be43b7848b03e203a43ad822702ca45cc1b594170f361e5c3e088650d56195cb2285c30466178c116cc9f253d05961cf816522e603ac116416580e2102c20486f906720df412b839f04b2059414384a904a6122c3ba97e684a70a1c038840b08121be419c837d073e089c12f86f882cb01c420584090df20594a0b825704b212a412980710816102437c8339073e0a841ae814284bf1bdc27b86b92d05094e3b891c7237e12d475f4233978e2f3c5e68bc3110a623a0b2c07108120e7c20586f906fa0ce4113816531f1089e0fb88bf09150596038840b08121be419c837d073e059424588bf193d0596038840b03ee327a096cd3d1a3615bc696407184660e7c038837d090607dc0f8812d02ca089cb5a822d84fe050a113d7370b22094c12b80d101d20394113822d193e2c649ae80251f6232ec0b79900845b28dcbff95e515322a145558a9d153633042b78101132d089ea7082810fc90596038812d04a6095c1cf823306fa120c0f881f7090a3494b9b9713170a227c45888b504fe0a0411680e502ca28dcc8497ff093e12cc339416586fa120c0f8974303ee162c247915c825b0e7c119807106fa120c0f881f7090a3494b9b8165044e5c4c5c2889f040e03a40729743025a47c412f859b054e178caf2806f0b15166e868816f26ba3e1212fd1f12e864d74adb8a9517ba1a1a096c37d090607c4ba18207090a22d4458889f10da07dc0e9812d04be162ca7c85e30b36170c29d85090b81166eba1935d0b3648ba2f1c59302120a9a2c5ca4f005a023cb978a670b1628c42ce89d484bf297451e8315146904b61be825f27ee56acaf28a4b14c228d452682a7025a2112113c165073e08cc038837d090607c40fb84851a4a5cdc2c882270f825384a0088bb06d25d0c2f187b5136e327c40a49b7840e0df412f93f71e0d205640a83e121ae052c5eb8bd3062a2f8a40acbef188a0c5460e47b58466468a2f1c39f046601c41be84831a4a07c40fb97370b22059462485e331ee1ed22f1c39f046601c41be82270f820da4a708207090a22ec2f18bfe8f6b1a1c0a58be68bc703940748a6514c6323c01683151cde30aa113c39f046601c41be848303ee5cdc2c88d25044e1ed46248d25188e05946928bef073e08cc038837d090607dc6928c3f1a4a08cc1cf807106fa121424181d303e215d45ec87b110da21144fd89fd140a271c4d689b90bc6177c2ce920b073e08cc038837d090a21b41238d25189622a4622868b0e9a0c543a08815183a1e4c6cc864d18851ed6113839f046601c41be848302ca121443681f10f6a15d43d883e10fde11b45098a0d13fe254451689b704660e7c038837d090607c45f24a2d884e4fba4dbc8452c660dbc1da814b17a51ed61cf823300e20df424181f718f20e7c119807106fa120c0f88be702ca089c213814b17fe3494119839f00e20df424181f103ee5cdc2c887b52e8631c23dacd2504660e7c038837d090607c40fb97370b2215c40e98485048e0da43d287cb219215c443681570026006c058809f1906324c342972d0f6a0e5c4fd894503422fa478a4687a19e5d0c0ab95db17bd089eb9b8c67073e08cc038837d090607dcb9b859118ba05941cf823300e20df4242886d0906) (ReplayFast.packedGroup 6 0x4fa4516959d2dea18f46b2450f8bce01c423b81f708120e7c0a0814506ba143c37bd69d148118f60a485931ce1179e0fb839f028201c4233812d0f960e7c07480e506ba179c0478a0b041635ba2f3ca630a1f01c445588bf08ce07dc25a840908160e7ca8485e7028a5b7c038840b0dee54241ae80e501d204b43e5839f0416138c287863c91eb579447a4a6380e20394074840907fa0e7c0fb8fb104be4e445dc4a419ee64694156915894633b749d78f4e941762dc32149658b264d8c6aa4815902a3dca47bc4311cde56aa47ac4930ec2190a339c435114a122a1b7d02d0ce63cfc79481611ea9095e15a91a4825b04b4b3f8071081204b48b980eb073e0594119814082cb012412b415ba5f623d2096c16501d201c4204933511ee0d741b7815b081604b44b28a0b03ee1ed2505cf590c4e3d1a4b2c39f00e20ff4204815b06de05941ae80e911ee4cd409680e504be58dc0b38f450c4e3cc2096c071081623dc09681f702ca03a4204933501ca0dbc1fe839f028a3e8c33f97431ea63cf40b38cb5031e3c4a47bc16501d201c41b788f684bf5d0ca8a867f037a133412f49039f7e189c7b34165873e05940a046738ce64e7c78e467382f2059c78d416580e2102c0fb87b502c9162ec4c937a82cb01c423a890306de05943398f730596162a339c071081219ca481c16502b601c4aa981f708161ed48f1458ba34a0abc8ac42538072094a1dbcef122310dbe1cf836f03ee0514038840b08120edc481836f03ee056c2c589652c6e05f40c1903f056a412a4b2c071081610241db890306de07dc0b2815b07fa03a4072835d1f4619fcba1963702fa3bac15d90b4920730645dc85751815162e0fb807108c6162a2f1c43308622d0228cc2bb1ba90ede1b781f7136e0594038840907fa102c1e686730bc62f246408c5f1882320c3d387ef14160aec5188cfd120631b41db895512ca14640ba911494630594b7780708bc701c420584090ce6282c36885e28ce76274608436f936e01c420483fd08160f341b785711caa305c6088c19181e2214518867286df01c420587b506dd28c6b7e95b8854f0a2c153436f936e01c41fe840b079a58d4b1b85e314161b446408c5f188222143d387ef08da284c50689ff12a258cc1b783b2941705940ad91e2938715c466d8ce519ce21cc96049b78f8201c41cf87e50fc611e42338141028a61241439342932f0ad48f148f788124cd40b28fb0902b456415d91e2825b38f40964571b1e620542b88dd0902b15d42b98dbe8f1b306460b87b518d6303a3aed137181e2ee40eb8bd48ae315c46e146739832301c60b87a72e79184e8d193f715791566038836101ca03a420483fd08163664c24825d02d2071c40394831cd20ee655e91a2838f1354b57416989a61334016416580e20e7c0b481f7096a059430983611c6e071c45f84670d5e4ba435241c7873e05a40fb84b50ce6184c03883611c6e0d741dc855b0aaa39c42ac936502ca1024b4e840b02b60ff41e6944d038e0a643ae8aa917a91d769bd8ed50bc61d747bd886f19021254632475d990a125463445e398ce125464141c78bfe199c35596591b32122c20d827d26f63b540e385e28c2705a42cdc1f72aa50ee6038840b02d207dc25a858e84fb300c60c8c07182e2f5460d8beb0f4e21bc1dc41c784fa30b4615886f0b3506462198191038d178e6498bfd1902178c3688213217d143e038836101ca03a41fe840b073e082c4e181090a1d166e6168c2b184a307461487a72c061b447b4427da6f60c345e2416582d207dc1cf827d02c90d7e2198af703230554245416582d201c420581650322179496c85092d3106461cf8071081605a40fb84b50dee0594af28cfd06ba03a41af87e5081219cc0ad859b03220424032931100590646ad6969d03ee15a41e685e709161e3420d84310322461c309937b0eb60abc7e446139806305460c8c1718361c143d388712c19166e1cf8071081605a40fb84b50dee059467e80e907fa0d84ad686732a1211dc23185ff041616ac40387a32a1e5f9a0b2c16903ee059421a8673073e22ac245858b94160e7c2c5416580e205a40fb839f02ca0d840a0419189161e341be829f2bed0596038840b02d207dc25a86f70ce654242e3815b08120ff41cf81170b36124c0b2836b01d25f74aba8e3706be082c218846708c6135c2aa819100ca184c47b91ef0eb73b549bd46139eee461c958914f0c4e30420c8c493005a184c255872b0f0a36447bb91870eb6441c965819122911d6e8a786271b91082e24998491f4e082c016435faffe6124231829e82cb1e7424987a100920d7c0b286f789a6163a339c1690cdb07dca75459b89c6143a0b4c07108161644b3f8071081616448b98409009205a412bc27f06cd05a6038823300e2102c25a859082cb012403c94d082b701c4204816502d208cc0ad84b5282d056e2cd8257073e01c420583fd081205946ec816904665eb437c815d02b6006c21997a30b7a073c0aa848b268a1d7418042578b360e7c038840b07fa10240b28dd902d208ccbd683cd0cda095c5da8a41179e2efc5e48bb917a22f1c3f784270f5e21ccb98960b109d095e038840b081205946ec859b073e5eb40b482330cda13dc12b420d86ba0834bad466d88665e8c2de81ca84af01c420583fd081205946ec81690466)))) (q (q (ReplayFast.packedGroup 6 0x349cb118cb68bcf0e5c18583cd2e56280c4fe8929135a09dc40b820f05764e0c9ed8f7a8ab3143c58d972b150e27f44d68a9b1a9210a49ba43b3977607dc25a89b700e20ff420583b28a1f33043d38d2088db364c0a043b3879a2edc5e78caf179a2efc1d99376844301c42048221177109ee2188331091508860388409081630644db80710812305c038840907fa301c110807108122fac3f787b100e20f3413d8a2d076725544ff835f872e1a3c3eb427b80e210241e6835f04f6306a1afc19b00e210241cf820b17a909ee3f787b110de566c50989ff0c7908860cd81f7096a26dc038840907fa0f341cf8d6d1b8236c41cb87ef04f6371443782210ad20d7c516959d1aa6059c0b8816d08663d7482693db09150d7e4a98a1d2dea164c2fe427b83ee12d403883fd081236c40cd83cd073e3764ad6820b048e36f46a98427145a0404467422183ee12d403883fd081236c43f789b71b821e9c0cd83cd073e11b45068951145a05040a28d5301ca0d7c0c895410cfd082e21a81f70b6a0d7c4338e712f7604f20cdc5590a1e066c1058575044222ac038846708ee21b40fb84b5136e10241fe83cd3092091c336807304f61b3c2f38613076635e4707971f072e1a2c9da43b3908a1e9c72683b32b3a390c4a98d99143a2e046f548458fde205c82a8a13085227fc726971f1b0d184e0b3817102da3d2c88f98b7207d179e18d83111b0e35e46ba8d992e8a1c046c0427b9ada37146e08db12e3e0e5c34587eb0f4e10a44fd8a0313fa4fa449489ad109a09ec39a88168ab307dc1cf8145073e01c423392e90a1e066c105857503ee12d4630807108125a7409696f301ca03a41cf822f08ce143c0cd820b0aea08842b488bf03ee12d44db87cb07fa102cc24829b11ea097cbff82270ce22d2a1d9c4290e0256745119596841701c423381f7096a04b4205820b169e2d442ac83b31b09156603883cd081607dc25a886d0336082c1fe8e111156393c2f38923136e392c2048dc30442119c1cf831b072e1a2c0a2807304f6091cc24420b844222ac038886d136e10241fe840b073e082c6da8e1d1c3e15644958d7a8ab301c420583fd04162c8c5908467025a0eceb7980e901ca5ffcc24420b844222ac45f807108ce11dc0fb820b30920e7c0a0807108162e545cb84091bbe0e7c07480e51cd25ffc47b8e791b4e1ca46f98703063646b2105c2210336143c45588bf00e2119c43681f7025a10241e684290fe60ecc4fd8845109a28744a9959d02ce05c42ac984904165bcc12a80e90e524cd47ad420b80e2102445f88ab08ce11dc30981f7073e05040a2807106ba039407488ab117e119c0fb84b5025a1f2c204840b073e082c47a8a0b11ee1ca47ad4559915622fc038846708ee07dc1cf92e90ab121164db807108161c143808a63108a37c46cc8e7694c701c4205839f191636649748d76876725449f48a628443066c28788ab117e21b40fb84b5136e01c41fe840b079a0ecc11089fb12a24fa453385751cfe298c70d4a679c9238343f9959d2dea28b40a485931ce235821d9ce7b0aea3912110c19b0a1e22ac45f807108ce21b40fb84b507fa102c1e6839f04420ecc5338d99154215d454a8e40954322fc110886d1ce62a5633b87d094cf2a542ba8d9f1bda39fc70d92e914ce39ca54acd831bd2392470692e91c82299e3839744876701c420581f7096a22fc110886d0c7908863d587a71c8d066e45588bf00e2119c43681f7096a26dc20483fd08160f341cf8a8714ce2a846a48aa3033633c4ba287071a7e61247348140833701c41e6886d08ee119c45f839f08160ff420489b703ee12d44558a8714ce35146a48d470fde066c4fd87a7025a36641d98cc92de6095407282210fa10ece682972a833710a44a893e907665674b7a884d19e205242c986fb1ce20c0465b824704aa066c66483971289299e1cf8071079a102c1fe8409136e07dc25a886d08ce22fc4558a8714ce338c6728ce70f4e1fbc2148a9513f64fa44268b810e0233446cc8cde952b2a546714a6794ce0e7c03883cd08160ff420489b703ee12d44368467117e22ac5438a9b1a9634846a78cc1153e27ec54a4a9f8fe610a44a893e90766213467a87011b32350a54dc7ef0d9e205c66087a71a3d299e1cf8071079a102c1fe8409136e07dc25a886d08ce22fc4558a871426283450a89ff12a227b4533826715362a943f7971f076633cc6cc8a3b153d2a96038886d03ee12d44db840b1a9621146904a9f86365c7c3678d411a9a1c043ac4a9b99c65c7c6724a67941a4fa41cf8071079a102c1fe8409136e07dc25a886d08ce22fc4558a8714ce33346a792e908521fcc42687011a85299e5068951073e01c41e6840b07fa10244db81f7096a21b423388bf11562a1c5338a0d27d20e7c03883cd08160ff420489b703ee12d44368467117e22ac54392e9153635046a684290e02565a54dca1313fe1e9c54ac6890fa12a1e66a8d071a16343467f8d090d9e1fac6608817142627fcb8f8cbf25d231cc3e84a67b0d2333a1d9c42507651566c2482630ab20502495c31b0d160e5c42289fb140624ac4948a671bc2366470c824d04f601cc6b74a6786361c14125842b05d9298e038840b079a10a43f98a2d2b3a5bd442681490b2639c46ad8d691b321c046b3463d8d1e5caa2f3c7f312a2) (ReplayFast.packedGroup 6 0x102c24244d3825a10241c096b5215a51fa25ac7c12db912ce3d487d68227044c8f944a3881622c4242449fac3e04b2236d52d27521bd2233c29922a1118e33386fb10da1cdc42593a91cea19dc33d8e7d27ce3682212c5870a3d0ee635984eb13150ece97e975085ef19c452e42f383ea02c2151ca0128790a0e18094a484fb375c7294265a87a4bcc987426385ce13acb60400589ba274c4c389dd11b24bec1738a11264602bc1928323084600142cf89490fe259ca119c4dd25f60b9c5089323015e0c9419187eb084600142cf89492ce5082e2b98818833721ec530419198720f3c624414591ca05a4a078511305504b60c8839f00e20512074cc7718f221bc63d4071825a01c4204839f03360b2c99a80e92705066e038847908ea08cc0c8819b136e1024205839f2cfe050c1ae820b0f19097e7658e8303063a42119c191033601c4205967f0b210646096839f032204d49c182392de601c4119806301010646038839f2fd2064212ecd9d191908861108ccb0d1a3512110c68f0d1233220c8c07100f2119c09687cb0812102c1cf820d146e3e9c0c8420d8926133c32086430ede10920c8c39f025a4e0c07280e9005a183c8b9819b00e201e4b0c819108ee10241fe840b041a096c9a2867f0f6a29043ae419180e21024b4e407980e20e7cbf4807882d300f49ef8496821312442c6852480f705542f1848a80f304b43e581090c8201c41fe8409025a0e7c03d827b02124e0c1d980e501d245cc03c819b136e102c3d084930f3a182c307825f032205a421a846316320194b2285c304420a8c24f91e684431644105825c82d361247d38264821301e4988839f00e20ff4096938301ca01ec074840b081226dc0cd807922e609ec236848b04be10cc20d93f30b2204242e18b392bca4cd4016806502d2082c5dc41698cce102c20483fd04c609f2084c39f00e20ff4096938301ca01ec074840b0812066c03c917308da122c12f843327e61a442c887cb044205a403293350212098c2b88d550965098e205859105ee29043b88a3084bb16442b88965096505a60b481c7100e520c016808f152e12a452084b302122592110d173044108b640394828443164499a9151093e270c105c7b5148101ee03883fd073e04b49c180e5081610243e589b7033601e48b980e900f6118c179938280f71644245837d086610d42189743077201ec1d9820b00ca4e34695822719a61ed4963420b86fa128a03dc37d0d5a182c321954f22a23a8203cc12d0f9601c4204840b073e08bcb79807b00f20a0c11080e504161a5414c848b045a190c37a98d5038d08b621980710816066c8b985911bb213f43d08da90b8608b2105d031028d066e096807108160e7c0fb84b50336082c117822104c60972251c8f531aa00b212ec58f04b90a0e1be82830915098e131812d04165bcc07280e9045e1f2c03884d3099a5ffc321860f30926084231834484c701c4205840903ee12d41cf812d0336082c11782210a1e097627c860084430ce434f848b06fa0a7a105c07107fa0e7c2cd80e901ca097c038840b03ee12d40cd84a30b3617fcc5b835d025a098c12e820b04421f2c2f3862d0c821dc46ca462d83ee1e84305862d0cda163c2aa92d9094a1a3c8c3876123de058c88b47619e660ab4860466d8d1e089a2ffc1f7073e05042ff81f70336082c110807108120ff4074835d266a17f417b863d8ac254522ffc1f70336128c11084b5025a01c4204840b0b360d74aba981b03ee17fc0a3877f0c271d6c7b844a383ee0e7c251455982fa060c81e44a3828201c41ae812d0f9615643058643025a0e7c0cd81f700e2102c20487cb096a0d742f3848b08621564305843506fa0394074954f31aa1bd43b086650946071a2f3c071073e07dc236c46308d91566038835d041608840fb84b5136e10241fe840b0ab2179a131c1f7073e098c0a242f7902a3b749d842ed90de3002131c59b01d201c4205819b01ca097410583fd0102018c02f8dd90cfe5d0c5f78bd317fe30040a5886f21f5097612e89b717f9097609687cb00e20bb4305825d0d22166c1ae864084bb0bb40fb839f05ee61240a0826304ba04b430587cb00e2102420580e901ca0d740e384258dea190a17bc2ed05ee08840fb89b70c2601c4231843506fa04b43058409073e05040a280e906ba0204b4e806526f6553c33242ed85ee082c110819b03ee12d44db812d00e20ff420583cd0b360d743098c65185232246498c470f62092c2ba87ef084a4ddc4ab895b125e285c176881b0df61c1c3628c95086a35ac4324559812a1ab469591870ab20aec8f44613861a30a22f3c1f7136e04b4038839f0d5a34ac0a0835d07663dda2acd66f2a2a089c287d5092dbd0ecec5b814685ef0e7c0cd81f70862122c13d84b5136e04b43e580710812102caa980e901ca0d7447a8a5f1285082e10589b71799082e4db8071073e07dc0cd83b304f6366451d8221096a0ff420583cd0a1e082c6668cbf1992220c54d8ea71425082e038840b136e07dc25a850f073e066c1d9827b1b3228ec11083fd079a0bdc6858d4704162c6c6a7972b153e27ea105c1f70862122cad6820b2702164c69442f7872e01c420589b703ee12d4287839f033610c4245827b025a10241fe83cd0ab23764ad6820b27020bdc123859310ca1fa42f388831a3a)) (q (ReplayFast.packedGroup 6 0x133c61683a304f61caa577c86f14c12b3657c8aee95832b045664cbf997e28d266fc4930056005cade8cdd8f7a190266dd013047519e633c8ac899b3133c9c287e10f7a1bc2597cb2f16fd2b2e040829495832b044438aca965f2df44438b2e99ab005c00f808099a7133c26683a730b2121a665cccb170e2e0c4438b3299a333445b38b6b11062d8a668ccd1170e223c5c74cd1911222145c14ccf999e21fc4458b96999f2e2c43a8b86999b21fc5344ccb99962cec4418b36999722444458b8e9993065ca774cc7856648da662d3cf14ad33063e48a4a997f19e453045c5899a57942e24cbd80ba531233ac6710cea2b2a65dc2590cc932e652b870114d132de00b933496272c041ed8b12996b2dcc562868b16e92ba65748ad707e22c8a574c3d707b62ba2658c017013d32be51f83cf1485284e26782c7142532a63e68522993f123c14a4c838ea61d049694c6b8056005c00f8029149d3196048855f311104a607e839902521f52623c37b27c5309679d8f2502da3e92598c0930ab6540a4dec79b252504962ef89bd02492c6e41894f2943703c4a2080ec908b013c1ae82cd143520c6066968c86d30de41b496908dc706a4bfc43e98a8631aa110c74f2429004663286e9046200446238b31009e0124026863507d220c445782210bee5f92110c22108c7309458d817b02fe05dc79443e980220fa402486310c6a1b8c37484bd095e211476d87c318c2197477184631dc13186590938d0e45004600b80110dc631846414c8b8a2a57849334c83988e2cc4027804d0c6a202430c8c8325412116008800f0dc62114b274c838b8e320ca71909299073ef47958fc30a861454b35926698e73ea494194e3210d31c6bb3857c98db574c9334c6b8b9650b2633c8b10c01311e02486350dd2311a632c01700221b8c630c4d70fee1574b464845908a129a62fc55f2d19311e27a97e4966318c437187c3002e00445984c439d3612c483c4b3189c6135a44cd237056248522a9cc1517d60c5460143e9847208c431886350dde1ba462f8c471062227444f88991662513ca2585531a560fa48da4b31988e227459887f5009218d4b468c430529311e62f87f50c6218d437186ef0dd2219c623968c98bf1b8c00b80110fea22f4b464c4986fa19849dd4c47887e0df400b8011117a11b462186610e49310e008800f094e1424a8148458ff22112620c48d268209022a9c37d10b6197a131c735056a098c17380010aa530fec70941a958f0ea4563420b8f4e1fac1054c3d81ae2f4a616c3a306724fca615c86f0fd6566a614c4450e5a0c7cc2d4c25a0822c6c78e81851ea9307678f81791f052be657d888715f1301ea3280272aa92fbe1478049010a4c441cf823a96372fbc8368b1b1f212fbe8208f4c97d3024c030980c97cf10cc21894a497cb1e9c44287d4920b10c4196848a84231ecc108834f2afa241247fc38b01a61ecc1f988fe92470cb44914be191764fd25efc40f1ba5085e33e82170399120e1cd840909050d4e08e8352920b0c34b8e48fd8aaa16323c8c39910f203f409388fd120a4dcc503852b0f221f524acd7070312243c4ac4bdda9f212aa297c375133e14ba5ecd8b128152f5681c8b691e7d28c65b48a30834b052c0d24bd387165c6a5e2c57520712efe06c80d514e52ed63db821519f12e563d680d32792567a5a7c39b081212125a5c12f02592d069f6924696431c8c1308726963705e40bf8f2096330b14b4e49af80760adc04c46fdb01e1984249802c8b4f150c26f808b0bae26bcaf486ff0dfa02bc4da85a6953f1d3440685d5153d03fe28d80fe962f1dbcb13475ba8da0954bb0458b8eb6162a58ac77f2ec92bde418835d059a5a4a563c2550b3d2af601e966c8a1f20ec2874aa5902e5422287d6df102e143a550c4df1b6d2a7ea1c8a869537395c72c88871c412a5e2fa96f694cf53243b78a66952b5724a6e4a87acda500caf94a67ac2255a2531c6b3128d297eb3692fd264528c68478171206d288e418876f0df128761bd8377039d0d4606c8350942f0e6c1d182409427276437a4a0b871a2b1a500c81d1052520a4ecc825106e520a4e1c543101a53a24dbc7f728a5262e1be8377054916e62dc9668876b092c18a9456872b094438392d4834b109c1da81a5072a256213bc24b062609da4b2c41f2b1d256e22982ab0649255e4258fdd0e1e132432385a30a524dfa4a9c5430e651d76359875c92930ad498789d313ba4bec4739323000259b24a1c55b28a254bc0e747458b4e0b7c424872685931d4c3a291f1059248ca3c6c2af04de1e32497c8a510c924ae3f78a2c92470e8c12a829c876f0edc7a448f7abf258e247ac50b0955233e063804f06ba146c07a48bd8aba135a422c5092d19205e26894ed2a35205627482e710961c3a3f8d86d03951ec6037865b095115ae2b595ee8d6b1ad432746458caa19123cec543278620342e5956f13b11e3639a96c2800b0b9c3a689d313ba503c002898711b226445088325110259e23b0c11704a51d7639795a28d5b4dac255468db106525a33fcbb717960c7c5e0466d8f4e5bfa316c1f12e7d183e1c981d52b21182e0ee958e8c030e9c3f045ff874e22f4c2e45e786ba013cc0c45e383c215cc84595948b3f10f4bfa459b8f660f9c1a740f787421f0407b94e08ae31efcbae4525913e) (q (ReplayFast.packedGroup 6 0x3f45a28017003e00a453c80f301ae362c3518083158a01d474b443ba3ba21cc1b083a7092a10ecc2e8b4288770d841d388490056005c24780fd1fa22c0c21d81f7269209ecb8c95e523761a5cb5e8af115862cfc5a38707042a126c8bd443b81fa0e9c581838794ee00ac00b801f2e3246ec5618083042a01d4756436181d6477459d887101fa2ccc59381a7092a2cb2075d1dd01d6212443a8b97199e03f40d38b51061f12545bb40eb81d629920f9c69119c503f600b8491005233ca07cc69719c503ae8ee888d01d62a740f980eb19ce10ec18783610e320b845be843f0e36624cb1788690f2e164cbae93f501f210841c38ac3168e29dc07e8b3e870f12545628b7114f22d5407ec38f049a03f424d852e86c30c3c8ee888b18850c3e8ee888b0926124424790130f7a4044bae81a7199e2d245648a7d16f62df49be838f049a2d6458e84ff01fa10741ba899f093614b2170cb79092a2d4a0d3c1a706c107ce0758ce705c25c640758ce708760b840f982a906c20fac1c386670d2e0c3c5798ac5071e08447e88b08861f1ebc3688495061d10ee24887bf154e147a187caf115862d1c187838f0496084c3018924870f339c00b801f091e4d24041915c86c3404c34e8cde85c347744458aa283e703ac673802b002e124400f8029154e2a240d38a53092a342454c41a78dd6343207ccab3092a2ac2075d1dd110e111400b802907da03e4068881b19962d9c5cb8ced01d603b453f94cf01de0d840ee8b1f083a069c55b84410b6a564c21d41a78922052c4ac85690a3d03ae8ee881b16ce2e5c6768445199603441f68887091e07cc55b81d5107e108407593d9161e202c5ad83872e362c7c0808939127620049c58945122225a4c498593034e116c1708acc907f075406883ed002e00a407a8b4d06c215d458f841d0296256240dc0170052206c2b88fd101e9206e00b8029313510ee597843b23ba2d9c5cb8ced088a332c06883ed110e124c24885690a3a4df458f841d101603ac53f839103ba25640a58ab719d6545c38d8b5b159a03f41289386901703441f6801700522c3c07683872e3624e44a8892b156e07ce22081f3319110ee8ee8b9716ce111466588870922147c9a787cd0a4e624c5878b5b159a0e1cb8d841f04a224e44a28101156e1104ba940f98876202c41f91dd110e148407c881b161d03e68ee8b67172e33b42228ccb07da221c2498491091e0e1cb8d893911fe33949ec8b5b0a461e5c3e4989316ea2b3420f891915824f441d48b2f01f209444a248ffa3ba221c5b38b9709220774291852716b603f447f483fa3ba221c266858f169a15d482f480b8876283458386671fa233d429083ed23ba222c654883f0d2e1a8c34e8cf9101a202c2ba8b03168e2b0c5a283872e36180c10a9839127d33e600b809f1e5120fe2478b490aea20fc83a4ca999ea14848ee888b002e007c04090130d46310e5b9849516912c1e506843b091e2c1c7958f1118852c1e25784bd1e463c447494a0d887633d4290848f141a2c1c83a84af21392c1e24799070aea05c45a98ced206612bc81d4a0d887633d429091dd1116123c50699070aea05c45a48b530d2e33b45be8b472066126c59f4a0d99ea423a41fc4b11d3110ee21d8fd119cd206e2668491195110ee1f691dd110e111426684930922123c41f85690b1a163c67a8ccb172e2c3c67683870f66034c67293d916b6148c3cb87c931262dd4566841f12322b049e883a9165e094407c8945129e24e450689d10b36189c311881b25aa1fbc37d843b163d03e607c8101028207cc55b4919883e0e1c10a824b0626166c49c893b128a25a407c810108b62adc0e98441318d20fe1f691dd111a222c0158017091e20fc69385211a4a2efc1d68b0519da2df4bae934912321ef4b8c91bb0d2e15d40b68b3f168a2c0c5618b47042a126c85d4b05960e03645a14919977e123cbae93490f4a1ef4b8c86670d2e246406c8b05249d24662478b4516062b0c5a3838712320854126807319f1349e4438b0f01b214845a64bbf977e2c0c0698a769a4b2d2406c8b0c907f148441f4d2381ea15c40764d218f76338267ac4cd0922163c3df852286c3124c24892e706c24df2676c4cd0052057467a8158972f33b4443887b172d32a6654858e9a3f1f1468dc4910a3d3466bb8938a907f2d4c06c8b10880b1f1c3fd8405107d343624987bd0d3a18ea66dc02b002e336c1214ce799ce47725bec491091e2df2582c491091e2c1c5888b0b09362df45824d0b8f96190a684c7bf0a3d341e24987bd0c852aae249863b0c861a84bd34aa7a3ba133400b849100522aac2c78887154e33ce2b88fd10f7e33ca084c4cd0f7e0422668d1dd002e00a407680f503ee15c46684d058056005c1d391ba9a07133c680c43122c533fe19b848899fb027c16c4cf58b6a4e2a671c493091e338a65accbf14ad1a063408cb499e703b429142f3803e0bca38cc493091e1c649704b6796ce2e3c4498b6a99df10945a444b3873212ca212c7c5084933b65c98875171d33ae8ee8b67110e21d4b178b9299d3133c35186a10de1339e4438a6096cf221c4468b6699cb29fc4438a7499c71c5c32e4c4986f24d5a5bec5b10a6d19f65be867d16e119e62678493091e312233ac6750cf22e0a670c7f52905166e1c3859a95cf2b9c3358ade95f3) (ReplayFast.packedGroup 6 0x4dda140c7bb18cd092e28485b8848f10d418240b7901202da11fc2b724d908b601c8f50803b01a400e421389ba5482108c2bd0d8d07ce273854c83e3492474f41a7806a52520d2c17f216103f63b2967681f70aacb0a40f98926123cc6240d594ca02de05b80f914c102de8ee80b71106297205bc0eb01aa0c3c2668491003e00a424780fb07460ce46168905188e122c219842f157602dc0af9845155103ee07c80eb01aa03f407d8a35002e007c0d283a527e6020424783610efe4c120d2c1f314c21e9c1cb868f034a092c0d393f309120e6c51587d713fa24ec1e68a3f17a6034c51741a786164e9c51541a58f4e0694185833114e22bd412693a6834b1a3c1cb87a727e612241cd83cd034a2bb453887d713fa24ec5e980d3151906969f98379086a639a07ec0f901d6035418780fd17260b845bc8acf0f4e069413d8afd0496069c58887cd087613fc540848b06164e9a0d3c683042a2ab41f989de834b2de45c98683159e00ac00b83a50736285c5408b11096601d4c5d821514061aac494871919562bf207ec0f901d60354249848f01fa0de43bb81a501d6035407c8489079a03f4249848f06f21ddc1cd8a61146a295419d8a3e834b03ac1cd8385066e0cc42378b89146a28e451e8a3f15d2084207ec017003e123c9f9808102124c1421a876d0f2a2194687934e81f303f407c8115834e042207cc0fd01d60e9c06a830f01f2334c243843529061ef417040f981f203f4075830f022a397c170411581aa03ac1d386731426045407e81a5065604243de8fd115550696509833f057e341c084411581fa404c084ca55092a292a07cd1dd0056005c00f802903e203ac1d380d5034e03e408a8c2d021228d208ac1a701d6035418784cf099a0b8458887bf0a5a08b2084c26701d603548ee84cd0056005c00f802927e60cdc140823f266a293c52a8a3904261b441db858d0bb2463a07cc0eb074e035413d81a7061e0424288849505c22bcc21a93f3185a03e42438337158a2dc41e68adf071219ec108410981d60e9c06a827b034e0c3c084857105c22d14578843527e630b407c8487066e2b0c5a383cd15b60e243378210821303ac1d380d504f60c3c08a860117c2520c084866719a62a045388a6d079a4fcc1c48211066e29ba08ac1a7074e1efc1c38b4482130e2c07583a701aa09ec0d3830f0c022f84a4186670d2e334c1e68a3502122de457993f304220cdc56f4109871601d45da824b049a2bd207bc19f215d035607581a5099a03dc07e858f0212035407dc30f14d1035623283cd005203f40fb84cd03ea05641d3801f16fa04541c182472766290c7e88029002e03bc266815901f62abc5398a8f1606052c06a8bc481f700a400b80ef013e13340ac8333177e0f842ba8a7715620e2c07d8bd3084e4c321f0cbd5029628ca199ca99150a29ac213838b01f64c3461e41098052005c0fb80ef013e13340fa8159050a28ba07bc1a5061e1334248848f01ee0dfc21a8433085e13fc2328b6f164a2aec2e087c10a7e2c445af83db26f103de07b81a5074e121400b802906660f845a78d2319620694084802907fe13340ae81a70b6600ac00b801f18d62004529849515312006247857309ee20045b48fa5095a3e6a400d075095a420a2d9c4cd0b190f8618781a501ee069c14083e11fa2105a1f0ccb700520ff466d861315d634642d9433381ee06941998cb723ba200426786f507c2184a400cadd11122b92199c0f7034a0e9c24291dd099a0ffc5a7858d19a2042440d880b107e200427d8332900300a4266815d16c62c3458e8801154520fe00b801f2db5206e1d391dd0c0233643de881b11122a8c6928b73320e427430f909e90372d8c54e8b0516c2641c365909e901713ec16d480196922db455a433391122a74582990721061d5483342db891e4c120f8ca5d1112293a07bccb123ba0c3c07b880b08d206941d381f127fe24ba0f8c0f7034a133c24781f106561c9480886f1034a07c419984751a0a0b6a0f8c80103e1202e5c5888916dd20060d283e19fa2336a0f8c475061e133c07b86f5034a53844008b89099a163466881f081ef11d40d283a7061e00ac00b81a7066e0ce4140823f196e03dc1f0480195d62c441f898b287c3133400b80290b1a52b40f88b8915d62ab41fa98b283e31334014815d07c2200207bc1a5034e11d40158337067203dc65b8017047e0a0423481f1034a133400b802902b207ec2c683c30ae20f8407a8801b1660a1454443e190022a241f08ad690030fd41ef8a9081d703ac52341a581d6291c8ee8a61110a0c3c0158017003e00a45278a2f03a6133401481f503ee05645198a69145606942d98a42834b03ec21a91dd110629743f783e1084e28b40d289550b26335c3ca95930e36295c34ec25114790ff6217839b07fa12122d9c435276514be2d981ca861f0c3c5328aef23b914b61cd842f07fa121a27fc4cf099a10bc116443b892226ea1b0c017003e123c040915c861f47741b0843b09fe03f4296852f1cbe0c3a297d1dd087613fc07e887106c2397c621452d96a221c45a444ff89fe21c44398b6289ff2e1c43e8b6a8877069c21d8b7706c20e9c24a985d16a110ee0d38361074e21248ee84cf091e21cc21d8b611fa213fc0fb934904f6579434b8af30e562d545b887070936495a27fc1a71612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac00b801f00521c8c52b88a5115619a496d8a61149e52044d1837113fa2f9220fc255003e107a241c4610906121e14982da8907007c0f880eb158e02c412a842705fe19e4181446183e213e220fcac71d0d0fae05b886d07d50f7e3388b5716162d1c06b8a7a87132e0c5ac8a7d161a035c5a44337866e0e245c1439994aa1b2c52e4389866e2dec3358b72866f19f4334867116e90c1e3f9820d89b254d20a7c5a113a903ae0f884cf01d61c9c214842714ca29a451e8a5d14ae02dc4388b81143e053c4ff973514aa096446188c114c21e9c33887d32a6a0e6451f8a2b045e1f2c0fb820d0712120a12cc6a107bd03ae0f88259086a03ac42e83071146299420f8a46860f09642498491086a03ac42b87a310b6299419b8a3c84b307c453280b7060e22ac452825885c346841738fec84b302dc436801f0056005c0148a3d14ba293c53087a704b210a41708a570b26215433887d113f628144e389b92e6a295427880b710da124c24885dd0f4615bc66042598f4e297405b886d099e124c24786fb0e4a096433086670d2a1f4452a8a0309e21b2c4f6875685c31e9c05b886d092621aca258797148610a452b87030ce21f444fd8a03138e25444f6973514aa0b8451c822b0c861b1427887568853124c2478cba860f299405b81f1084e133c0158017003e00a45238a3d14ba0c5c1838429083e03e4451872514ae13ec527870324121744910441f947a297418b841f016e21b42678493091e29843d3839308c21c9412c86610cce1a543e989eb090d11861c987a7016e21b4a258a4307aa25b422e8a5512d65df44ff8a570ce21f4a214ca47016e124c248885910aa1e8c19b85b5146607545174307884e28f452381f114ba0c5c53280b709261244183885910aa1e8c19b85ef22390cde52381f114ba0c5c05b8427099a00ac00b801f0052232c52780f90f7e295c2c48a4b0e0615bc90d4307947a291c0f88a5d062e107c05b801f084e133c266802b002e00a41839475066e232c52780f90e4a295ca2587031486482491083d50b9247c454b921a866f02dc43688a314c21e9c1c98460860f109c88e41f194ca0c1c249848f27a202dc0f88429117217c42fb85eb14c2295c00b848f0cee4aa492992a12276457424d849d0b4a0cdcc4a44ff899a12442478537087714ec08885c081af035c094442989ee07c21cac491091e044429f436b8f661e9c58741f186d60c1c249848f27a221242678017003e123c52b8c9f00fe0e54563872b147a1c1c0f8439594ae2124248848f1466171496c8a4d0936168492284b924c90dae05b8395016e0dac53488a7148e00ac00b801f0052293c0f08a2e86d70dac53493c1016e22845308a47147a25941dac3ed145d0dae213801f268a09541da8a68860f0dac5328307016e0e564548a68860f0dac53280b70ec621b4214842f0d3e199c249848f27a2109c3f5843b060e295c52a8a3d072a1c1ca2d95a88877299405b876f084e10ea214c36b07461a7c35186670926123c9e880d510da22fc4548a6908522dfc5c78b7716462dacadc89fb138e4fa41ca96f52dd22bec2cc8ab91b8e2d72214c6670d461a7c1b583a301aa22fc4548a6910da1fac249848f27a200ac00b801f0052295c5308a551486293c21495b913f6271c9f48395109e0cc451e85991466371c526443b803e4d14c3694b10eca04621b5c427002e03ac3b7843b06d612ce99a846f8c2628e21b5c0eb0ec6109c00f836b268a61b4a5843eb94c2290c1c987d3083a0f54b9389fa86d7291c21d80eb0ec61dbc436869f0d46199c249848f27a2109c0158017003e00a41b58a6514ae298452a83eb07261f4c4fd89c7060628f4128839525aa59ec53482e70936229c5268a4f094628cc0ed81ff1fbd0dae1b580eb0ede1a7c213846f09662952237ca470926123c9e88a57084e03ac21d87630ede21b434f86a30cce126c5328a6114aa29341f5839308de128c3e98345146627ec5038307138e4e5451e839525c629a44538a508967123c31391fe8947124424794b688df005c00f95e500fd0dae5238a65087603ac3b786a3084e298434f86671c6228fc1ce81090f9a0dac9ae82d688771a8c333843b0452291c5328a3f041e38c4530443b841e1a7c35186670926123c9e880eb10da299452b8a6114aa291c51c87a707261b4430187d32c8218aa1efc4cf09260f7c3de822b0dea18ea213c42714ca11bc14c843b05b5121e3338a5d016e21b4249848f14aa1a9436586650df61d6221dc0b7087613e2237ca65016e10ec23784f9193d11be2478493084e4f3c52b8a65016e10ec52e828b090e13e423744878ce219a453083df14a911be213848f09264f3c53280b708762974267846f065228e437a86cf247511be52b8a5d099e123c51e87250e06492494a443b891e1df43c097e6884f299405b84270efa10de66a84f905b5109e00b801f091e630c56543eb89261e943d787a70c862dd21f0c3e707aa2bfa1efc49319b908fe01f823e876f1344a064337866e3e8a1dac43f31cd0e2621a84fe870f05543ad43518f720d421c2c491117909de1c7827686c31a2c1da435f886a149219dc3a1094501e60388078824f0e640934337ae9a13da199c3eb15a1084601c8210866321cc493432b8c5e5242187c3a50c59040e0818436860b1eac1af42e187be) (ReplayFast.packedGroup 6 0x14fc2c3814f1499009612180b701ae292c3e28a2f048e005c04f84cf092600ac012801f005228fc68d8587149e082c179842f1b1a290c16c83d9198628e2105c02b0052005c00f80b701ae292c3e282791a36161c5278569147e074c436889f14d203e4366820a85e7090c05b80d714961f1412391dd090a0e9c6708a6110f229a2121c279016e035c52587c5048e005c04f849300560f342058479081a28fc51c8d1b1076184c1078cdb0486298431d866713bd09e605b80d714961f145178247002e027c249849104f21e8c413934e84f3124c24882790911091e00b809f01ae02dc2498491048e120423b8a4b145e1f1413cc7a3099a00a43fd881f02ba3a12123c0b7048e1f146708a6905e602dc8ee887904f10bce1798a50860b02dc248842485e702dc2488425048d09ee2488cee84b322d467f424781ae292a105c0b723ba59744588a6083e30e942cf41018926123c0f8865c81af035c05b84930056005c248801f0052082c8ee82590fea091c0808a4f04f6297444787a305b71eec530427b8df602dc3fa82670926124438b87a314ae1f0c3dd87c7197e29545308a3f282a605cacf4101816e096421a820b2b16164c12380d704ce144497595b114662934080827b14ba045438b8a61196a266a13dc0b704b24bac51995b1149a040421a820b2b16164c3fa80d704ce124c248872d0f461f0c3dd86811336298212cc20b23ba02dc534825914ba21dc13cd71114c10966288820b04b2294406b80b709260454530839706621f0c374863b0c86199c348820f14ae0c1412689fb1406271c4948279096201d43288a2b0e0e0e940fb827b147909668ee887910fa298408a8a5c8417035c05b802b002e007c01488b5113e22dc4588a5d14d2293c530868b072e1eac07c8851122628f45218431080103e61b5825881af144405b8a3501ae091c2148a6901f2297410588b709f602dc0158029002e007c45b8a4f048e32e4278927c841702dc8ee887714c24f1c350810881f302dc19c88b501f2042206bca35016e124c247820b27a222d44568af923ba298416d80d719c10b6e53496bd10f24f141798a50841728d428884cf05b607c4105872285b7340c19683a3016e133c249801f091e227cac5848b2ad64f1416d432d899e124c2478339065a0b6e39293cf04171a5408440f98d3e1ba43c240d7816e1f1c3e188ad0672124c24793d10056005c1238b6511361bec1e68cb1081a2764121861315c22b545698a8915be2b9c1c6825106a2273496a40d5b016484205bc0d7002e007c04080d505b603e406b802b002e007c014886d146a299405b88b9114222ec6868a4f14d2291c52a838f0f5e0ed43f585e3145d02de07c80b701ae28d45328391147a0dc443682db0056005c00f802914c20e5c3d387d313fa281450389ad13724e541058a47145e0fb43078a33087a0e245279427118a07842b988190bbe1fa42c9886a87130fb443687a70fa6281c9ca89fd135a12444538a690fd6108c615845f1032182c52581791456282c4dd8a3e86631444084420b90da298453287a701ae28d41cb87d313f64fa407c84270056005c00f8029115222fc5348a4f066228cc1b596f514860e2451c820b07ea28ba105c7a7072e1f4c4fe89ad041628ba1c4c01707110e46436802b002e007c0148313148e22a445f88bb14d2293c530842b072e1e9c3ea89fb27d20cc4b80836b14650dc616d80f90926123c3338371193e295c3b4865c87130ffc67e42db81f203543b78775193d02de07c84270926123c53280b705b61dec3ba87690cba295c1b891fd09623b321b8c0d7146a03e43378cbf1a1a29521b5c5930b320e5452640eb846a03aa164c1f72625085651a8a3f042a295212cc59d146507c62678017004a007c014848f16421bf439141cd946a297418f8a4681f310dc06bc1f114ca035c0e6825901ae29940f880f884b308ac1cc41cd83e2299406b86c5084e0e4407cca5d0d9e28e2075c4931a15035e0f884cf07c21bc437a83df01ae0e748c040d783e2133c1f08a65016e0734378825911860f7c5c4837108c20f7c915842714ca07c426783e10de209641b581cd01d602dc461843f0dea03e443682550926124400f82d31d0e52c420f84a310a64f343d18da30f9201cc1c480d705920faa1efc0eb03e2299405b81cd099e0f843788259118610fc24784930e421bd44368255084e124400f83cd1d0e52c4251885308de0dac209937d279a107c3e48da300e60e245308a3f145628bc1ef80d3141511be24984912c55035e53a8b01166e2ca406b8b2687c303e421380170966109c07c8391802e027c16b437187c22c4a0e6c0eb04aa109c07c83a3053e199c491843114ca02dc43681f1099e005c00f81cd0dea33a4530807f09a628fc1b883cd07fe46dc3f78a4286e332c416941cd99620b5c23740f994ca02dc43681f10926123c10780f904b208ac1178a5d14c228e451f83f1039a199c3388cc481f3299405b80eb03e2124c247848306e20e4407c872111850e4610780b710da124c2488a5d1456291c52a8a5707221ebc96d89c5134626cc46989fd142a166cb718a3f14c21f0411487a314721fa4abb4371899e07c4378846101d60954213837102325e2a1b8c0eb041e1184532825503e2124c2478a5506e2121c33043718f5e297437d80b7099e)) (q (ReplayFast.packedGroup 6 0x173c5149616884f03bca3d8267084d16ce1568755154116861bd8538890f20c4243412f809e0d7409795fa81973e9c065802c87c70f8c14f44d989b2156c2d086f08047012409a900f2d5606b467b40198032008ca118b3504810fee0c28453102251f4ae883fa8b4f156c58d45a582e63cea07dd32701f503de0cb80f68b4320d44118efd2a75167e5b4816f2069166e31a82cd2da6009cc3b459988b217640f54583895a47122b3d44531a2159c3cd86408af3024c062802c84bb09743458d968aef143406745759f6215ce28a8f268ae3085cb3c456fa65e124a2b5c73d235915360be8175211d14fea6083948a6f40240c1917e8a5b58849a24525856246ca27fc8cf2f625eecc0044d9859a526226bc5c90aed004e009963c89a71aecc0e44cf8a1214da266c897202912ce2fc8c7489470adc8d8449f8b9e4ab224ec81d1185126e2eb817d2f55124e4099811285d1246133831f2d62020a247c2ad00761d542ea8aa0890f156c9ee448381424762240ca671fe911de09a983f1ec511be2af86c1072911861668a2288bf107c90a845523e1117643a8c90887b1b9c5524437802e0e0a21ac45911a909de985827688570314a97839888532cf41739814884f004c7974425823a423a211d3cd28b9107e2288d1087f70aac1a5881107f510760b590ae802f005c5f4440b802e3192200c01717b10ffe00b89b687e7005c2c143ef802e50221f6c0172d010fae00b849e8227005c08943e3802e5ffa1f0c0171fb50f7e00b98be87b3005c99043d3802e54321e8c01729350f3e00b871e8793005c3fb43c7802e561a1dac0172b550e6600b9512872f005c9724395802e135a016c01700590e4e166966687235a5c85443898b9e256c1b8d43b09e50dae28a857886c30384003932286bf20141e442c5858a46c219dc81d28bd0b4e19582d28673103cb894337833e13a40b894ee81831f2406043318a9227da087d575011e156c087432d806e125a0e7d68b098657b2087c017018a012ca8a81592a5e073c50e8105021e533c5c680ec865321d443d8c9281c7161c20c40df8b26065cada400381c6000c06f431d9326637218bd7871dc90c1eab28212860b5d0c89a856519650bde1f983ef18310bce6228bcb07b230da16dc39d045e5e9213dcc492f15091e34d93e68487005c51298b110cd085e044856b2be908565b49068841b11e4465420b8e8e276a002c6b3000a1b520e6c17d1991066e0cb85a6829f2064b03971a825321549e64115aef64252084cef9020344f408e909481f30e2c5ca40eb85623e6206bc2e7016f00f4a6b402b8f5204a2014c379073a3a82012d54526b65faa00fc4ad23ed005e00f8025002e04540148017860a005a014c1090486007c8ee819b016e1f0c0a74025803e477401280b7148e297401488911a422982014c01f23ba00945238ccd14b9007e00b80b70926124443688b3115e2274121801f0c8e00a41c9802b0f8e035c0e68a5d14d232e4211810108ba28043d187e90ff621345218a1f07a227fc51c80f901d5073632384930cce19d419b822f0c8104064b393e912d627fc121842300520e4c00f80b7002e22cc43687d30f1e1eac426870104f5035e0158243016e005c459802501ad00ae00b80b7113a29a4014801f0c8e090c00b80b7113a22cc43684230056091c18b87f314ba28fc65c8671041900ae014801f016e005c459886d005628fc0808a1f13fe0bdca9a41018486108c0148393003e191c00b80b7113a22cc4368a5d1972290c338884d2a6a2afc3c989fb07c6271c51c864d28de1a72015c243084600a400f8647002e02dc45788b310da28fc1c98493079e266455f896b0cce0cdc49e87c30c82083cb8b4029802e02dc4578a60803f005c05b88af14c2007c05b80171166297200fc029003e295c01581010486005c05b889d10da124c2488a69147e28d421195351b56280c1f18caf125228e43fd946f0f4628f43e1821506c1040601581010486005c05b889d116621b42678493092210a434a87271042073451f8a5514720f8c10b41cd848602dca378329195e47c2080c243002e02dc44e88b310da00940e6824708520c5c5348a3f0df6107418340d7839a2f7c123402b802e02dc44e82430f8e124c24887a30ff60bcc3f4886d091e00ac4fd93e914d2288442698c1147900ae05b87c7092612443d1881f04860e4c43687d30f564d3c525401f802e02dc44e88b3003d00a600b80b7113a22cc333801f8202295a00bc025148e00ac00b801f0052293c06b80b70416224c16d40d7a3ba02dc06b881f1056520a06bc017013e035a075c0eb14a90c5e05b8a4314ba51bc18b8a3c85e7108c20e8b2484f312c48ba424794720c7452e4243804a291a07cc7a90cd61f4a06bc0d7005600a400b801f149e03e410591dd016e124c24888208417009452380b71102053e6708a6881f3009452380b7105a1eec8ee889314c1035e05b84cd005254ec06b8025016e00ac00b801f005207fc1e38a43148e28bc52783d31a3e63fc52540d79d0a28ba012c24701ae02dc0158017003e00a4525827903a6090c0129737170a0e6c1af8a2b01a229a40a7833b090a298445b8a4f01f21e4427f8a4c829f091c05b802507360d7c5348b850486035c525973704f228bc00b809f099a1244247837f086654bcc2281fb1466) (q (ReplayFast.packedGroup 6 0xc3423282cd0142097c14a83113006012437c8223002e18e430083b10f2a28643e284ad08aa3092188c30d08e2097c14a84651f4e4bc2186c2cd0df20c341178418861b0b34050825f052a1be431c8619061a0ddc3f083110e4a0f4e1e991c2862304d45d5430d84be0a54024830d062257521e9c4ad0d290c3616686f9061318e43ef4289b0c21f8212fc0a1059a1be431c966f0762097cb6f95090a1e11b426a94c10d7a16342839755228a0c0c144847108ca07d40ac94f907960f4c20b4289883238bc117830d2429097e16686f90c7218c41d8877d09aa5304144830308d611c423294f90612097c024879380e24cda235c28907621df4a9682cd0df218e4a6084d50c6218643ef8e670bf238bc235921500ca1e4c184d2dd11ea0e5a144c77d059a1be431c94c109aa18c41d897d508ea5a3c14481132fa625ec11c83552b660c24a7c84ab0a164a323bec2cd0de911ae07486c684bf0ec43ca82cd0df218e43008553242a11ac0fb8a19108a097c25d877c8f5b34ac95a428988ea1be41bb87e105120cf4b7997d285130ddc1bf8475270208c671786c68227088c14492dd144e08c40898bdc87430e8434d8c8d10f232421d0cc7b18ee21dc63a4029874200a2091c7ad02451a8e99f86a28e0322243804259881a0962269c63109a508ce39a82328feb139c4ab455189b615421a9c08b14c503be02780ee8247048c1a9458b8d8a162a3f9c73f10290ee604583b884fb171c13e47f1a5da4eaa3f7c5f90eb50c5618a8c1e896b12d4009815d0fd30a14be747d99fa24c6c148801483f307e4bce81fe8faf061ca1647d5809227c49c2963f075a01f23e8c5d50b9e496a3e1d63f123d032e024828f0446032cc0147ab809202045f78fa68f4f27c49a893492a091c8630b84530e4238ac9c588731c5905ce3de87ab0f861e9c3ea84530fae204462c8c79091207d45e787d1030e05cc1828f388faf12e492141578fa6004c0ab47d5897247d23e9c0132bf91f4625c87588f8b1f147cd8f2302da3ce23e2cb6920b11f0e38c86171f2e4914a88924281d703ac8d7407980920e041bc827f2d2201e499b472188a61c82075c0eb233d1f069318fa129c641fa3ded24d097249ba0abc15705091ee6c7590788f573e7492e92652a22489a3d3c4b924551b3625c92a88d3f340434f43bd8d7220941de86cc8f4b37944398de686230a3c1aa847102760eba099c311242901c609980712d224be23c9c2cd0f261e9c09a87a48f4f21143d2c6950ea64ad23c9ce211b9a0c646c4479189724ad2392c7250f22222c4488c928f23315c4418c588abb157462f46a393e24d4400a4311981e0c4461144c798a2320443d8c848403131c10098731126325233ac9f127ce005218dc31b0b96175490245538cea154a18dd2170b9e480a186d85b0aa60c3418d8c268ceb19d45fd830d184d11ae351846a8f1f3234648886f191d1df69038ec68eef396c72c88751c411d6e6278c7510fe31ea351c69b192221cc647469b911e21f464a468b98ea31dc3458bf48ceb0c6c1888bec88d719d463c445d8d461a6a1fac46b1cc50f5662a8c4507aa323a1f8cc5508ba323a17bc3f105ee30e41fa8c0487e32ef45dc83f1179d1cae91591f1246e1cac3aa901318aa305418c8bfa8dfb48ac8f892370c2e1d5437e8e5710de396a350c6a10eaf1d5c448887f19291d66348922a8eaf323443d8c908d571aac60494cb18311cae91591f1246e1d54392cc8f191a221c62a4297852e48da390ce051bfa0f6c71545379b4a14dc79581851f7918b63168f7e8e3f619401647198baa173c25c92bc86e348ac8f8922f064e136c1b8470395361c0c72e88911c491c0e44588891106388a380c89510fa38ca37ed22b23e2185c3aa8e58852f1bf414b862a8dfb12e43474329af360ca4c3a8c5683f707eca53820285db2ffc1768bfc8dd3110412146d1897248c2351ce670d451b3e03289148d9b157c42f46c79d8649fa360c7d9179d04de0278093018a4a3409b46ab91323dc224ec49d28be230a2dcd22b245e48dc80185b921b11a8e3518e011c251a8e35183e707b6380a351cdf707aa37ea350cc5518ae21dc62d45e38bc648aa34fcb2105fe1c9a34dc69b245518ae3158fa8832330c40c883d507ce30ba34dc69b245d182e90c8f870c163fe234ec5a524551a6e46591f1246e1d542e78a9a8d2b3ebc94494e321191a463488fa5030a3c92348c1870302420a2d2c94d0b4a3e92341ce2726d2395c43d8e208bc712ec2f143338d0636b41998dff07ae381a347c4bb1e151a0e2228df91b591a06062804f2b0203d20b5d06302d6432a07dc62301f519f6a0f88468cf720141e24679823a0154a9545e389723b4a22acb6920b50fe602a83368763178c8e241a59022069422a818d07620fe233bc5d12225178e25d85e31d7919d663a888318ed19ce29485a28cd701540e64669a90e5eaa330c7f1016119760aa91a281f703ec9334651855a2a82326c0470af1190e02395250af1124624883208b07160c8fb463b8972461a317d26713520daa316d21524065444902462ba5064a5ca88928a8c1f145463645e38bc64712305d0d3243a05c4b2d95c08c0705c486645e3afb24d34c2745df897240622eec1872f55175e25c92a084431d4c11045b98eaa16e22e2d19d22ca0ac48b645b989be) (ReplayFast.packedGroup 6 0x110c11e84b4826704b400883b1060604cc00b41c78fb21a82099c63507624ea42fc8e670fb231d41d08132825b004400b812d038e0aa416698e90dde0ec49d482a704fe0a049259359074257dc0fa97430c161e642dc8bcb044218aa13fd8df0d41071e00883b1002e4ea4153827f052d04b600883b1002e04b416686ef27520a9c13f86a10f764f1c42087fb0ff212d2096c0110762005c9d4812d0c32071c12e82a7860605ca0e3c7bb0ce904b618193a9038e0a9c140825d0259071e1818c730d2a0bdc61382e1038d0a9e18182a7025b04b490a42a7a7520a5e35186a0818f5f5c063851b169603d2008c0170586004431a828d0fb2373a14ad22b0b4a3dbc01e91c721d250b42e591c880230b0c14a82c300220a9cbf24011802e0c341618011052e5f92186c01705860ec49d482310d410c2641d88230b4e4db214ac017052a0c2415386c686130b0c00886c7052f11a423d8308852b0b0cb4786c684ff17e414083a084bf2f345e5887717a108d69d4825c84634f1caef9384845f4a1c2e5928e838f4a5425e8eee8227399c2fc868281831d3c39e84bb1e11005e0e38235002e5ef40e3921502260ec418180c126a608bc3a091d0845f309c1738480838f0ec400b863502261bc4a9686bd09a25ef41818393038e0a4c06082230b0608a40658cb3046108a63aa8228838f071c659858f04be08bc6478c9110de21cc64685ff18e9097e8f8935304621cf49004231991e3244186886f1fa232320e3c3f1038e08be39f9352838f0fc42b591a08227005cb3383b12f7a0b3c1548393022608bc0e342298e7e473a0e3c2350446138418181c70452473c39f82e1184d08a625687d10eaa13cc1148c8e845f599c1d897bd06060b3c1548393018208bc0b9d21523a204b60968173184e0b9c7fa422f8f2a08bc11887550e7e48ac7d692872a224a3a118c795191e324443984b2845f47c4316822b0e7a323c64888111096485a115cf8b243654449104113802e599c16782a907265ef41d88113046a088c2708303038e114c11591cf0e7e0b846f1422b88a612b43e8875509e638ac114c98f1022237cb0e8f9a84471d9c91541c7a3e218b425691f91efa54448fd4113802e599c1d897bd06060e4c0608113246e48540658229044647440b9c741025b12ec78640cbb0b6032c614831482271c94add8e670fdd032e62a8313184d030603296d900920a4c0418dcf02765e2496c4017afce005c0b981130762032c06097e518920194024891f090a0dfc0e3807d03ee04b42c88c410d59071e115821f0de2071c3089832818331241d886f92cde1bd431893410d7a08c42c780c10956019412f411382e6005c23d8113052a0b0c024828b2622527ca514113858605cc37c863108d211ec9ea83b129f2044c117425f87ea178a0b9c173046f1e448e841738e4a05cc99f829682e70ec40b980cb002e097c4f8933f0de21af42f18191078a10e4c11898b0026211a118c6bd078a10e4c119451090d05ce16183b108da5a3c35182308197028400b80cb046e09fc1888172860b0fdc48f417382e60ec43ca84ad046a48ac1d08a1903ea1a74182869082e703ac0b9431187620e9c4f88601090a18e421786f9055205ccc6d84ad0c5a18ac186873b0ea24a72186cc45191e0f6c61b427f876208dc3ca80cb05861be431c860104fd0c26145879284ff097413f924d095e4a5a13fc4ad0f7909762fc83a0846f032c00b825d046e09fc14b42f78e6e1d4490442218eaa088439e9222852f1e9c14a427f93e21b9431c87e106ee0a5c0c898da84bb032c35182378e4a08d68e184ad23a1032e05080170762032c3ca8d8b046a019411b82c3123e399c2fc84850dfa0dfc217825d045230d212ec04900fa04b461a4237846a01241d898850df108d61d880170196362c13f82c326b208dc11a95f6846f1e548f683a1143207d43cc83050a6d08d613f82c30196005c9ac8c490762362c3ca8235046e4d0436383a105da28640fb825d0a6e451c3cc427f8df218c40658017076209fc9ac93d508d2044a13fc3b1002e032c13f8c492f16154c8f883f507fa0bda13fc6f90c620ec4065847b08d253e4117c4a92b660cfa065c0170762032c161822f0092097c186821f04520a3c13f85f908ba0c2421c81fe861b0ec412f807305860c0c0e98e670bf21c0c6118c4f17ea1a2c9c44309886e0f0a14bc67b0786024c1ca425fa67e4d444f8804900ca090424687df0fce12ac3cd85a0845f032c1548017045e4d4439282968447088c647422f81960b0c1d88303002e08bc12f87252bee485494b92d320521d0416dc2e7184d097e16183b10bf2097c144c86910c60ddc3cb87e084bf27c4363875b0e021c8418d422f86121c94363422398aa0f9c61b40cb81961be431c80170e56088c9f382db0e4a1aaa111c6f90c72088c3ef87248447032c1d892150606154a065c6f90c72005c1d8968f01964f9c16d86c71c5e512c19986170bf21c0a065d68f0df218e431883b1067a5c14ad980cb06ee1f8471791d11a561a3a065c3b10df20cf4b82968f0c720a24118401784be0b3437c86390762005cb6f950908da1354a6097550446119414a80cb0f55088e16686f907625a8420c8e2f045e1eb200bc25f01420b3437c8619052a0c3423280710622600c111801707a5088e06196d2802f)))) (q (q (ReplayFast.packedGroup 6 0x5c06384bb1e223ada065c3b123b5031e0658fb3002e21b400880c701960ec495691a71fe6137439e886d07620b9c8ad82ad29ba2a54472942512b60c9430b888d10760c0c6f64113926e5872065c0c710da004400b83b10b9e136c08980cb038e062c39e81fa8317173c26d873d152a15a40e982e7095a12e41c484f3132226344f392fb0fe63f7499194d30c0e016c32789c9121a062c1818cf0838f005c8d140cb8762005c4368011018e044c0e991671eca3f8426d873d0b9e13cc4c6898525f626444f3898f11be12b4425886d0762032c1738b911fba0aa435896df0fea1712089c4db0b9e458408981c6829700ec32840c790da004400b83b1018e052c39e84dd22b607dc7fb8f172042175454a41f7a34e3dd424791de829748848ca8fc7257e123c81240c78b9e136c00b886d0022052c39e81f7018e3f9c0fdca951e1d031e0fb80430972005c43680110296212c39e84db0b9e031c1738651095a13cc4c78991131a24b44b9942513ce4bec4c287f31fba032499186070992068c0d0805b0b46193c4e789d1133e3dcc0fcc4ad2796135c24b88090c32253c37c82a90645031e0fb8043002e21b4008814b10961cf42e783b11ed62a84154919d2e66031a0fbc86d00223f8400b886d0022052c39e84db0b9e0ec48b382e709e6263497d80c92646534c0008f5f031a173c39e9167109621b455082a9056229040fb8c9128965cccba190b883ef1cf426d85cf2d16414a065cc75192221a4a25879527525c14b17841b068a31541ea8c2717c62fec065838f08b60ba40d0863e8297136c2e783b12316052c0e3cffb1e321d5454a414b8762044e7db80430b9e16cc9094017a9ca005c7b840c1876650f200bc017238900661d8927c802f0ec400b801910da004406084bb022648bc956873d230a3b043b58391307a4242089c4bb007a0ec400c886d0022173c089873d1096052c2518aa11d1a1dac1c891b11fa60d2c0c08cfa8297071c75641138762462c089876b072246c484b834b03022ef2060c3b1002e21b400880c10d9a00f400c85cf03f212e40fd814b247e07dc81341fb8e7a4aca0fcc5cf007a00648c3874f02963f94be48aa081830ec44368011002e006406081f909763c120fcc03d0b9e18ec25c84bb0bc63a3c0fbc2b71541052e42581c6803321b441d97c5058e11d4be9952d1fa238ba00bc14b1ede052c93b814b002e48ac00c9274838f071c6484019807a00620a5c16b0762052c0e38fb303a23eda0a5c16b10da00441d88017038e052c91792ad0e7a137401e91df03eb17542ee414b8296074639e97a082974a948c5814b2361071e436879510c64ea4b8292990f2e1c949f38342802f05ac43695cb002d05ce27592fb2ef21cca0b5c12d2389055eb1c89b52855052e15b9510825b12ec75e411387624d4a063c5f91cb500660c3881107d1005e00b801908ea0ec49d48112803311d41638017076208c200bc011002e0ec400c87250f2a04b43c740199b160ec40088017025a0a2400c85f90eed006609683030e3208bc1708ded111a1e9200bc3b1058e11d437c944510c64cfc717401181420044063804923a208dc256829322a2470a008c0c70092004400b8019026a0744411883b106a5f5c3d1968d041252cc23b858730be285c0fd4019802e031c0b9804907624ea40e8883b106a07dc0a582930d4e45440b586e700320fcca3c8157041260ea00cc293009200620a5c1f7002e0744063817300220ec49d481c7170a492c2b481d307620e842c381f504be04b46468c37188a31fc63182f317c61ea41c6814b01b25d020fbc01703a220d441d80c702e600441d88303275218d43778631061204b41b4865f0d422e1460a8c91184e30dc6438c450e0e0f5c8dc41d1802e031c0b983b10469071e1d880172752031c350817382e6071c149931b1fa21f0a0e3d3c70fa905ce02486350dde404c9c289f1060905ae1b486f30d7619920abce270d06055c44988811cf9055e3418e271c5a21e47144133b1465f9a096c22105ee472a063d1dd025a04cc0278017106a20ec411801107620c0c9d481572fca18d40b5924b018e53043d1832b041208a450b822314b60bcc1f98b4b03f505ae0b986a082af04b4099804f002e20d4411801102d6055c06394c10f460cac2c14157802e0044096813302d618d41d893a90d42055c3ec416b9076013c41a882307624ea40b58281018e4d64b4695f7241d05ae3ef86a08267477400b812d107600441d893a902662e149259711074207d412f97ed02d646c417987550e7e167c7d6416ba3e205ac179873d042a3e2a099c1332fca005c00883b106064ea4350815702e7032c148931a82af0ec400b93a900221a843738635025a20ec2c182d309b24c6c0e881f882675f9431a8017025a20ec1d893a9038e2e1492587d92362097c73282f310ee306c1ee8c4a825b004400b820f025a18d409982cd02ae0ec4181817307624ea412e866710121eec42087fb0ff2545414a971107620c0c9d486c503ee0c6c3f741f78f761d540658c7f1922309c5ef8247186e321c3db82511ae5055e00b8133059a0aa4096863500220ec41818173275208f41d087570d42171c0fa81f7170a492c12f875902ae099c115875505e60dc2115d1f105e61cf4115423d86064ea43dd88410ff61fe4b8887e90dc6) (ReplayFast.packedGroup 6 0x39c26d8667095a02241d88a670022407c95d918d05ce1d0415694dd152a5d7c47288dd04da09a4a1289e725f60c9406484210b2e16740d082ae8057471401480e70f2217d4a6495692c1e138caad97e68053468c8ea91c5076200ac1828135008e12b40148297237900a609a8047007a12b404b874100520bcc80a924f23065d7c13398a2805304d4023962d228e06b40d4829b314600a499b4097826a011c256901d24ae4a948c598a329ba0a1c46e965521f258b48a381ad0352355a015d1c509b6039c1d8809700560c1617b874123a6136c2e4968b20b90bde84b98eb254902de26d85c92d162a5482940978762399c6418011152a4632015c02b007a0bdc57b80b70972025a17bc03d05c21d042eb82f389b6172454a8668805704d402380d100e6403c0628023228e5f2ca6787e52fa200ac3a082e0805731bc5d68c8d005631fa170c4b925650b4ebfe97e6855f253c4a3870f13a21ad204bc74109ba1e6404b97ab11ba172497d90ff29b6408a05bc03d21b6025c46e80b709724b3205bc4b9016d0a9e0bb91f081cf039c8d14263a41e4d34909425fa23a3b2408e9064828b0514b0e422fa84a279c97d822e84bb156c157422b856a557a073c0e723b108362e882a681cf4714073812c82d73f8c0a1d5232039039e78880e6815703dc05540e7a38a475408c80e7028605ac78991d5238a039c0a1816b09b6098caf9898d25f63d4cbac8e8082d7136c01e8a870976097a0a1d1c50232039c8ea81431e26136c01e8a870ba23f7a0a1d1c501ce47540a1816b00925fdcc5797e282d7098c3a682352fee4d347a982a71f6d050e3a682b5007a19dc55040e7a38a475408c816b01ce050c1068119203e08ac789979f0a220ad425c803d02d2186480c986305264d34354825d203908aebcf85111e260ad40b486271fc5050e07391c50232050c106c4bb1d19050e07391c50232050c08c84b9095a4014980901882873c4cb0484b9007a026425688e5281e40147f190192a464d3480e40e7a38a083407384bb1d89039e8e2874d041a296c11584ad02d617d4169979f106611e40a1820303fe231c073844109765aa476b420d845647140b582e1041a3ee403984ad09724ad4262828984624aea106d79f041a1efcbcf84ad097246f417982890a450bce0248135052e475a172c2972fc50b868e282d393ca1d34a38422ba38a1d342c5822a858712b425c84c51f72561495d42b785ba582460a42afa8a254bcbc990ee852f0a4cc5140258d660092144c557152d05ae0b592a302d6594408c816b20360a5c8ea82890b9205ac1408291269a44f495b82a7863a61f214bc28902d65924144816b05020a4414ac065269a51cc29081153012318a148c4b925610a2693d816ba38a04b48e2816b04f7614c980984e82d747140b5827b09763bca13dc16b023247143a68235230612b4927934d202a0014952416b82d647148ea81190522614c144934d0e9a150c26d9687131e26349fd92fb052a548c13d913e852b3f841a99160851317243a681471f560a22148d1c523aa1d342a185c930a60194148934d28e6148452c8c632f8e257a148c74d046908a6114929a851317ec728415d8a12142c0ae427f89d209fa140c4ad24a909fe018866a829f1ecc0a7427b9fde63748ed42638ba23d4a12fc5d11d510976323855084a3547c29e424da08660a407a420d8bea20cc10642478d66547211ec54302fa17341b941438bea11e441998570406232c1d68142846f00c4b3142359f566102118c26304ce0b9c15a89490c321aa432382e513c227a446f88f3172100163a682af0c4e0012117c2b50e6a1acc17384eb1292098c9918a11167a0324191870b049a59f402c842d288d08ae16b8c14845323cc1dc4223807a0ad4759966c84430acc4098934842b05ec0fd420989d6549a0fdc03d060d07e60b3836b11f651220fbc03d2cc50746a9688630ffe0e520e3c03d2c3a0aa437c966f2df1068e40b8394802f01ac42584db0b9e263400b9689130a0b7c32390892be212aa0c5c2df133902de8138a292211006626e81f48003475400091c4802f01ac39e85cf09ce212c4c8898d2d12279c4c286471fba12ac26486728003000443683b1002e0744065401790d25c14ad24001800247240008017016e00640e3873f10960b8443683b12ce248ac229818b2e0a09ec716418b9bde1e546f140b7800202dc7f640c7935e4ce44ad40b7800200640e380c7016e3dba089c2b1022502de173873f09ce212ca1982ad29ba5d7c05b88e511ba09b4134942513ce4bec19287f30e1a032422586070c9e0684a2340c790da00448aa4019803200060008ff303160ec400b8001255a1cf41738303184d0006063886d0022173c26d80cb00023c44b38818b03463fa4229873d09e62644a128fe105560c9c1378e8a834759c4788873d09b6173c17381a309e626444c6942525f60324a69818d03ee114c1c483251d3a0aa433e41f79e223ae20d1d6572535000606580c710da00440c580012ce2212c39e84db0b9e13cc4c889951fd25b447f8400190961cf426d85cf05ce12b4b3884f3131e26444c6892d12e650944f3899525f626143f9870d01924a6c99186070992068c0d0800100b6168c0fb84b90712193c4e789d1133e07e47888ed083ef07dcb688f111d5d07de7888eaa8317)) (q (ReplayFast.packedGroup 6 0x3acb6c94350a6214d434b86570ca62084462885510ba1e8c1c183590f9d03ae9568005255502de9a69053212a561484b4023807a3e54b0e88dd11c24beca5a80b7030614540d982872312008c91940b78366425200fc72d007a12b4039984b0466587455088e511ba238447185c70b92503ca1289e725ee52d499680eb0ec604cc0c18515276e054400f816b036a02dca83977082d714540c1803d00ad054628a8183095a612cb0e88e1296a237497d803d045e45e40119270803f007c9194133895a414483e958520f503ae3e092730c4e45f2070d2fd0191008e1a583608033474c8e2800100325fdc14a91c52fc600668e284ad003204d4000802301c203ac3b78295200a4964247917481d7000409a80e10762011c07540e18b362bdc0924023803204d402391c5000203843c3802306ba0a4c50d86370fa5008e000813500461b3cc219434804712b4140802322e9038600091c5309e12b40398667269a1d8c26282210501008ec258150803300647d88019202a47142568019076204d402380010e5a03840118133052e493a099c3b10a4a04ca070d18301c24a9200cd1c500020a4400c82952fed0066000828505221dbc1d88135008e4714396801903ea40747f1816b203d006625683b1052e006492c41f589be0004396803d0ede477424781f522dd0a467b880010e5a47141d896f1026a011c07580230bbe04ce25c82e102661e64133969a81d70b8425c85df01c2461a00cc5d5095a00f400c80eb154100662568ffd0032401a142d1c5000212b41428291052a493a148c28500020a4414ac6cf0d3250d2148d1c5095a00043969225050212b414897f7045f061c40996c9045e15ba148d46324660ad47c64285a38a175c1448001238a1cb436882912fc6061ca1784c905090a264f2916b1ef10a1640982850afa26ac47396c92fc50a16bf1822f892a4cca092c3b10f150016472822f11b900068d181250762001400094cd238a0c0c7f7875505b6476a136c51520b9098e1588937013505ae2ea816a8467137c25687550baa5a2c2479050824b3c448d1812523b108c626d85cf152905ae26e8a94824b3dc4c1a91c5000a1d54110822d30a64d3498082b52c3a2394a07816b007a0ad45508231024a171c0a2918a845b613c8e24221807a2a7a0d4c183101a4a1411688e30992523a0a8d61d11c225d44728921008e55142888426828b189c0a240118c3e183a002cf1123ba5f6400291c5002201942f79435094e14d429881a9309d0386173874129ba4cf446e826725f6020c0299322800b00148d140578a9202f4a0e81510afa03740708ae307162554480812a803f0ad42569229046657ba002d1c50022007c00292b9050217bc03292a30aaa12e4b6b92b12db212a429a853104c500168e28011299a015c00891c5003e0884a668fb10aaa5b5c78997f700ca12e47da96d9269a12a429a8fb70cae0a6c00292f924d6628a110d1c50022007ca66822130a61554b6b8065097217bc25384a90a6a14c48eb82638cae194c23f94a11d2a5ae2110c5d700564d3480a812584624a9200fd1d9238a0044a66801f00af3ee425680730972613c2628289203d007e00f8479002217bc8e29853309e5b64a1a85350a62195c3299756803f00442f78569003e14848e2874d024a015c11097e30ac206bcc4396612bae5b5c2e087fd0a6a50d414d86570ca611fc97c838329421e8c3ee87c7075d08862b482850ae6347202bc5690e9a0ad402b81b3856a1d34b0e88e511ba238c46f940f265a263c2b89097246a060c28a8492824b12b49128f9905661d342b4942f00ae1acc9dc40b7835e521202bd281050a522200fc0572422015c8e28f81003e04d402384b9241e098c14b958522cd015e8e2801100ae02dc95c80b7026a011c0929420816f17bc05b412580e612e416192b5052e463202bc1b3257208840d98fb9036648dc15991c50e9a0044ab68135008e03442c981d300e6015c95385e900e61e44136829705b9015e91b82b32c3a237c4c7874d095a03440e990e300ae05bc2798125193908868e281b3257215a442192370e9a08820d9c0110bde47142c9829503660b9491941b3852a00442f791c50b260bcc25682b703660b4c7cf41b38b2617bc15b8753095a04d40239255055e019414b8915097e4b0c0d9945485e70a5400885ef238a164c172c74d056f04d406881d300e62eb40928c74852b46c48e282b7095a15a4148829524a90ade09a8047238a0bcc3a684ad056e0b947cc42f390260acc3a680472d92061ca178c15191e238c264932d0afa14449d0808517be03ca169c7410ea63f349a68fc8855f0ac4256925505ba17bc09a80d10b26074c039826d0e821d4c143d435256e1954958426d9b9a049465042238c4e42f20dac4ad1fae437c85d800521c106b625396a50e3d06a6329865708fe0cecb6340b788f2617a04bc7470c3e088a008cf11002100ae256924e80233dc48e280110056025c0d0801e812f471407380110056025c25681a114ce496204bc4ad016e12b40d0809724b1068602f81b4816f017c0da9250812f0ec4bd7852105ee1d0463184db095a017c24a97b318fe02dc8c1924f055a2a545049855182a171cc3681b10cae1bbca50402b802200a61d882d28023039c8e280290022485453396ec80234714014802b23aa) (q (ReplayFast.packedGroup 6 0x166895800389da0ec400191da802f18d42304003852a00f402c84dd010e1d0424d91d3052a016401e80af0a9e17442c9812d0006017c26e984f03b6614cc2a964b002e021c3a096852f562a544c7817502f6237cb0e82a9050a012431a8293052e2c5c9b592370bce4182043c087000502bec2991d5309e000cc2a8653052a592c02c809103b6155429883d1015e47740fd817529da4172057c1db105e5562043c65d02590166276812d0006055414840039fde04b413d800280175a943264003845e002c3a091a30016021c00180590336475202cc05923a5021e005873d23ba002c39680030e72016414d812d03b6137c8eb8299095a46f48e980652bc65b6425488dd0a6a14c4329865725f64bdc23e8087029a2174863849d0ac207043ed86930b820764a6088af050d016602c800b0e82468a02cc0db0192076c005873d000612b426f812d007a614c278806522ae06bc8ee91d5273a431c02c8129236101660cb808b02f626bca7788dd11c6016402d92fb130a246c05797df05d61bfc382844f0b5104a6163822d094d036e00587410536468a064c00b0e82468c005873d025a614c03281af056e4772005c22f0016000c26f80db025200f424d814b0192482a0a5c12909be000c01e849b01b6460a094c0db0016000c26f81db025a455c8d182e71ee201148e996bf13225094b65976d2361036e005800301b6455c8d180c98296537415688e511ba509497d80c881b7000c06d8129041a4752094c00b2345036e0ed800303a604b42aa8f71011e0114c2980652db20e5429a821b2831002e117800309be036c005804305020a6a005c00301b6002c26f803d0936460a06dc29b007a000c25681db097246f48eb877301b647742ed81fb042a2a840ba91b10552143c82e40db825a019401e84df03b620bc15b91d50ba24e74bd590c702ea024c0d1905c8017002c0964087825a0a6403281db2db212a429a85310ca611f41c187dd0d5e04a424e4003a2260abc27681db025a000406d82c32b9646c4043876b022e455c4d788e1296a41740c08002858706bc27683b105c1036ec2784ed025a00040ed87732b9646c43b58391186e455c1a5905c801744940ed4003869600f400180db092a002c11f41db83b6476215bc4a921ce129a0edc2b7097204b4c29930123ad032617380c903b60c9215bc12d30a60a54c27934d22ae56148ed42af825a13b4148829b825a3dc4c27804508ce614a095c2b90a2a061409540418a2a010214ac0c702590a460009112850f0f044034285aa4a42dc326904e8503126c8e942698e3a0e52119c655271e57fc29c42318036410c25340e1ac9a063c07041e5a5220792117c4ed019508b631985032f0d08ae2ad842a844354cc33041a38ab6068cbba421b887a55d210bc48908be3292109c11d20a507f608e905c83eb0e04c0241d9a01a1aa200bc2130e7a005a0e7d0430a72158c0ac41b5866e4302056d2fb130a02b42d182df302506ce0c7833082d3200c0b441af8e72475a0d0c1af2bb65dba0b5d53102bd05a64028394828b0d7416697b1028a33dcc65948b077620dc20b4151aa464ff40644041817a01042a481670c5e499c4a581d926dd05161ae868082870d7460391352a5e5a44888838282671cd44f982e713ba2364052412b9026189caa2812512f21324bf840e790da1d8c0734125aba65512089d43500ca190a081c73508510016002822a81d70124c01807c816f15240b895eb2b8100068d191c5000208b4980985280330ac468b4001afb2006400080b7018f3c447b8400180ca0004a6681192b32068450483b12a660494bdf85f5105e12ac29c824b0a06162205bd1571fde4714a6e88e5284a000411680b70ede0ec4bec80190e5a476c17380c7280a47744ad91b0818f052c15691db2ebe099c36794dd11ca50941738325088a237497d80c9031a171c063985103fa4dacb6c40b7845a0ec48e2803d2fb2006478880010e5a184c16b8789013203ac05b8fe122c200148af40eb8bea5e7c23c88332db250d4281841508321a5c32987cd26fa2312063d4dd11be263c06380eb30fa407c2e79016818f537447094b511ba4bec4728921055a00f40a5861702060b9c99180c70012001c84c821b06960604c1b4103893e4aea075d025046240aa05bc03d01322394a0785f5016e050c80d40b7807a026447094b511ba4bec472942500e62a84075958505ce5d7c06493232466044c191826704d2001c02c84470d9e0dd405b88d10696060409580da81d7051495b402b856a05a2014c103002500667888018803f14546104019803200a48e2802b003200a48e297f70032007c014c1a10051007e8e280010e5a12b400c8119076253344b7801f2f5e1dbc83984ad0a2a5a2cbb485d524d1007e00c91c52f5e533425c84ad0f72499200cd1d31ee208b40759301045a000400f876f07621cb48e2801923ba175409981510a2a073a0a8d7b9152a3f3a099c4df2d16414c247909881d70004116801f0ede471425680191fd612b4000872d09be4164b4585d523b9007e11691c5007a007c075934d2036407415a809909ba239446e8a87281e085a075d863003f08b400f93012fb102de84a909700470ad40028098803f471426f822d0cce00043968019003e4d343c4802308f202dcb4594e32b86171c2e486190a42) (ReplayFast.packedGroup 6 0x68c02a84b1015e0c2c07385150a8613a4045819b030220342e589c30caa4e3c26589a50a521ac405640038002000c25e81a2800701640008087015e01cc2589303046647341b485f930e2066c406800280b3417402c800102ba07b42f984bd2976475a0f6c4bd03da4c7c9544217897a4aa20f6c055187e444a02cc1db0002057402c81af056a4bd4060818d09620604118884703b1016602c808d010d016602a8059187e06ba0aed05d019200040ae84bd042e524c95484bd227607b4ab192b4842f00040ae80c907260e6418580730eca54f409f82db24a244e419d811d2ac60b2c10b874b255d0b6e3b2830b00e60ebc32a86450676558c11982cb05b626f42c743afa25207b4ab19258873312f498f8fb483db04740cb975929fa07b20aec0010726032482e9749241a47dca4980a7223a5d6447584bd1212483c774815d21990e4e2588000872313a40cb85cd0a861d14aab4375a12a0234822400186ea00048de84af263e475a1c6d1f923f61454a944343810a0d0c08b94be87131454a9b437580025f621b9c61909410d4e25791d6846b189c02040978c46538a015ce971d5a146477940019d7a4764000838901925d243d89435269a0d4ca49802b20ca424c84780970e8e203411a8769213100ae7d5814700560aec9eb92a1241609c43a38bf7046a535414f87690e2e0eac26392a68057459c8c1851500550d4e82e934d00020e240a3835322250d860cb97fa86a74d347d5817517910cee3b283532eca0d82172c177083900060008ebc83531d2c0d440118a86187c00893d724ce1b244a989708253002461f400180020e241b98129292614848ec949323460ad48e9826d009245445248c0b043e0cea094d1d900ca0004b6c804907120dcc09482e50a6a5062172d11323aa0dd482e4129a346444c82e812902ea5b6429894350cb24d3404a91d323ae0b9430f882709de50da094cabd11c6246c8e9911323aa558c0cb91dd20ee5fea000c3730252000403280492cca53ea1c4c0c71d790dd6a09934a86e75e5475e43718c4609c46bf435fb0460d7c1ca40038a42000c71c43698f3620f21b0c2330f364e621a9c7b10caa1d9496793150d490d163b288c88677272c19d433f8eca195425287232bfe16da195cb3916550c8e049855b07290a1e1d882af2db25d8c27a85ab0656117c1919502849b029c0e48047269a5b6412695630fca122422f833f1c2a0d140cb828702f648ba1a2cd5f0d12357219fcd151a2632b43448e60867b0bbc1d8433badb20f7ca1a43358d720abcb6f82cd076220ec378934d2db250d43d884f52ac61964320879b0a4e14e4c4f954e862f156c0498395102e0c5a0a2c1452a490cce35c83b1055e52ec9e68c3b0bf90cae1778488811f023c1174323ae722a4a18dc30b063503ce9a4975501e50c767428bc085cb0c2c14482d905ca0bbc20f42e585de61ea0e0c7b12db20314ae3831d05ca0e0c0e0976e85cb011ca1a96d90cb614cc29c83830ac654ba159c2e505650c760238131300e533cbe8431b85b20a24604415fa7a65c840af43158bca1554a5c96c48623141429141cf88b220344d3415d84664e3c036815d2202073a159c0930ab60314a2897dd2a5e0e641df979301fe0acc07897750be21012172c5e501260b92186d5dd1da10b9623782b38ab6024c07f957a856317941e394350e2213d2005c0650015040e2b4817d1839016e39a86b305ce13ac22882b302060294b6a89331262065c0ca93fb25f6261c36b9197261e4c8c1728a110c36016cb80945b0c9d098e0be84510562098cb6788e511c6509448d849086134bccba54307a932205ca0b4305a9fe43b2030d7950516012403042f78c4e1b4a030c77f262e0184bc1406381b6018a140c0652db250d48a8828100fd0bce3139545057260ba175c2e70d661cd450886d706460c94aca93eb2e050b96359978480af05b402b40ad89d202b206fc86d01bd0b8601d9430815713a405542dd80e6097a0fcc54903f10a26185828885b71344c5442d3a64a0ec2161d87f07610ade97f83b0855f1d7c1d841a582fe069206fc6fb01bd095e301825685374f3498e41a78eea51d20b0c18d28a203da0adc5f32651043ea498000806b09ec7b881d31e2203240ad855b021e0a548ab91a31d7a07f401a415b9e220aac9ae80c9056e056caee905d02c20abc75e41619d92433405e816129ee23dc2888ad92419056e10e815b1d2e41ac14d906482b7056c0d382af823a00d20d3c15b05ce1bec76782af1d45056e76490cd2362069c0ad8208856f42f48298ead017a53dc0b088f70a222b648c2410faaea043ca8a952f0bca23f42038906855f114418182ae806b00d402a826f11ad0abe1e681d3031e2f5c5a08c1e85573c4414b429b85ce09bc94d84510556557214bd1d7097a3af214ad5dd26ba2622148d1d7095e46f2143c197031e3d02142c5e511f90a06c4b92dc84f7052c8e9422f8bca2b641ff88fc804b1cd4012422d896244a2031c77f26ba011414c98a5262d018603180612b41000e001986a8437000c2f04215800649ea106c003098107ee0018fa483b7000c84041d9800643120d7c0032391068e00191ca8337000c8e84181800649020a5d113025b524c064412980063aea06dc0452d3a13e419a91508193000c8e240af800649d2043c0032401))))) (q (q (q (ReplayFast.packedGroup 6 0x364668605001902f6a1b861f041902dea0d88dd25f62cf48de40938c921822037c6b30eba0aecac18627041a145428b823f0daa1b644bf87310fda093a006d4b5001a0374102811f12390046064801100de043c02a803902be297c8d1401180de0164a4997ef23a6060cae188e3265a004495d98e313964ab2008d493002201bcbf791d32b86238c99691dd03060844c7191b108ea5c248ea406fa926474c08795c311ba4bec0b691d9056e0732008c09316d2524c087805503a600e40458059002256fc47288dd11c2238ca1292fb25ee52d4996929b256e06d495290f9056a164c28a94e3017a4f842a498470346057406e88cd033a0664365821b0242092477340119396524c087805500720044073920a8023024c5b49493021e01cc01c80b70b8e5d3c03781c925ea43c400890f68393023495540b7811a5dec87b80b72545024e0e781c911ba4bec08781ed2ec6024a0f6c1cf0392237497d810f25360adc0da41cf8392237497d810f0bda5e4416181cda3464a6c8ed41c996d256fa0e3c15b21990706876975109d64ab20dad2ad25ea43e20d7c7792bb1068e0c18c70821f3af40af81a32346043c173801f81a2148402c80a70606007c8e941a5af9a2cf20d1c08d019205b6bb191d882bf01648ed403b80760aec31083090139039e0da920c818f12dc8eb40aba21e53d48c240a9823a1164a5e4093a41a58e4866406f9dee4aa487a83f92541016615b815e80030adc00080ab07623be498f80f28003024c02c80c7076201bc053934d2db250d4298865900021ae4157976307b20cf4161939131be171c2d585b12b7e540c393869f11c64fdc99680a9226e42bc8a089c10af502a635c806f269a0abc19e98df050e0ef43d1883711d1000605583b101260164063803d227a4a8cba4817d2ae24844471891b000243dc0c785990151000606380ab227a00f404992a32ae2238c48d88e512c2000403783b100b25d2490880c50ac207049198019034a02a617792b88127016468783b080b3031c01e80ab076201bc0b681a3035e1ae40548ea9227244dc02a8337215e024ca81833f00b102a605580c702da068c0d782af00de029c0e380e715524e4489995bf09d2237497d80a905be44bc10b40e780de1ae41d880932a060cfc10b82af01ce50420e3cef501ce3bca0d7d13d1df24aac13f92a28347031c05583b10002029c0d782b7030344f4955939d21ed05b6063806f0002029c02396d9286a19640b6830b03020b0c0d185fd038e07245549391150614cc2b69502838f0abc35c90430f6201949a680932a06158ca45853925b220a41bd80830de20e5c14f41a3a226029c00083b1035e01bc0b6830b03020cd415780c7012a09320c0c06f01560ec4b6c8529018e0004053913d25564e74a9f90f7035e4a8a0b6c06f01560ec4b6c8529018e05b4bb1911d241a4e74a9f90cd1662482a0b6c3b12e9248420afc0ab23b103ce25e92b08157000403780c901564c7cbc08296815703cc05580c881e70324063816d02be03cc88982ef23a611348ee40f380de0324a1a8001008e057c98f82b12eca1794ab18021146e1c5c8ee80f30655057e063803d02da59b446e80c900de0004053911323aa057c0d7941323a505b60b691a282bf444c863939d23a9031e06480c701574c7c14b405980b23aa2037c1a3237a057c0c080ab0192017404684af292601bc46e92fb218e475ca35834523a906060c081a3856e47620c0d1bd02be02ac046800123462af446e92fb2a860634b168180815702ac0af91bd222600f4a7890c68157444c8de815f019202ac0538001035e00042b0803d00ba139489a818d298653ba055c15f0192029c0d181cd227a44e4894803d09d201740e78aa901564e44a7740ab855e13a401e80ab29de23ac52288df12e6448441d81c6839f1ae400080a7012606bc1ca85410aca158c89b803d055e1ae425782c32276171c9e683330de2448440487d6839b068c0af80a7039a2aa4001954311d6237c0e793912b7d073e0538aa92a8623ac46f80012c9a56fcb0e90f7148a0aa4157850f21a907360d1815f0192000405381af039a4954928924f055e039a0e6c093019200f40e686b9055e0e5425785410aca158c16185c7039e039c0fb84232551073e94f9561197a0aa414d41cd80ba139495581cd254506be04982b30ab61ae41ca41a3a226029c0d18aa902be000caa188eb11be06a6b2690c68347444c00080c90d8a029c159815f03460ad40d781a9032e47520d7c0c924a2493c073844d291906a6aa1910b11d5068e00080c90d8a029c159815f23a6068c92891f70eda039a0d1c4e500ba475401e81cc830312c475e415f80024d747b840fdabc6444a073d7c1130a4bec4a986b1072101be55e95bf04ae5872001d251273a4372000c2b723b2417400180ad0001000e00180c90eca2324064876502da000c00080a7030212c40738655285252ec07e84a5003601bc2e385ab0e52057c86381f92225039e28a8073225247dc08e817901ce0bbc7ff418181920004001816d00e6029c09f8765096246f432a942901fa01bcbb282ef0e52482c89b92a705fe04743a58459086232920b6d749019104962a4816d101a04920aec2b50351039e2ec81ce8007000400180ad897a475a02cc4bd2275000e98f81db035e01640008003097a) (ReplayFast.packedGroup 6 0x8c10e80c88017032400584af23ae0874011400ba37a002c06485930df6008c00097632f2a00e4023909520a61d7410e90928073019498b8280801703248ea80232f2a5d8c68780392f02002a01ccd0f00024254829908f05c21d7484c98e52125002ebca976300ca1bec0239317001643d487b90bd272200ea011c0c9234601648ed8011007203840119157055a035c86381132379008e01c80e105ce0044023802300b2014c0329435218e002c32683172b1205148e985c704c646c2029c0e1218e46f40d280d702fa0aa4b7891d30ab6050a01cc0110046444cbc091bd2cea0d4a010c021019a522c29f402382be468c8ec8015807a008a002c0051d7900269a391d8800b000482e800500124754018801480130024002815f09d6031401c929b05ce23ac15188df055a5bc48e9915701fa04bcbb984b1026e46f201cd1a3001347540028031001200568e998b5218d00260048015000a057c06291d30a86015437d80a701921de401c91b1030e56fc5e5817311b900e6bb982c70ef25e649df81ae801300140044015802a02348ec4015800a4754004d11304fe474a002d1d5000241740af800509d60b9c15182ad0062015452f830b0012431c8ec96f1014e455c0df80c90be60972004d29b11d613ac17382a312e600c402a8a5f0616038488991d9055200c4b7880552a9a1ac441d94990c32125c28885912f3e171c2f9815703350016002818d033e065c00a816128a20764866808d0011005600081db20ca41140ad8374800b0014008c00120b900160af86fb038223ac2759133018200148d880110192030415480150a1e1de43b896ea802b029c2588015030249540368942802b1bec0e088eb11be030415d911322ae029c12e81a8802325cc15480110be600548d1808d00575d3c07940158be6614428883070c320cb2008c087011a085428787732fc900161e682bd02de05ec8898005042a0c5c0ec4005800a00260e390f6800b17cc06294d8800300540ba800109d2065c89980048003000475e80ad019259d40648059002a047401588dd25f600240088d0f255a4a6c906401180220004068813f00b214845d38515092a623408a894925490026064877f09fa03243bf8059002a047402a80390056238446d807704ce238c996891b11ba4bec0ba85c700120aa402981ef031642aa029c4c309d64ab4bb2836b254900aea0d80148013171c00a811d02ea61e4471891b03ce07bc0c9819500b200540ba987911c64cb4064877f00124ab495b98cf2eca4aec1c492a48013005408e8055007205d4c3c88e111b601dc1c788dd25f62394a0780c90efe199c27590ab05d24754c67976504ee47648e982f723b9001675e800180b2032400096d90a52005402e800913f20874002802b2836237497d898523aa13ac0cb98dd2f1a4852015c00501920174004821d13f2484c00a941b11c6246c0ba92ad06c24aea002d1db01920174004821d0bca5624002400980ba0324687802b002a506c46e92fb11ca279ca078001286a01742b4817500a6191c039801101164d9ca1b85170a26476c2758061230e46148c480ab265607cc359872f24f2002415e87090126212c46a406180c24aa43ae92aa80c3506c472940f11ce000424c8c3f001201bc8ec402b802a05d402980c92ec600ac90992b323164ab4094821880570324bb180152836237497d802a80bb00548ed805d23a6506c47388dd0cce014c00096d90a5201cc24c94e3041a25fc4c08061012e46241dc861b0c4a020a04bc51509d6022c30e86290106251c35b80b5017e1402041c5450a8e260a030d4e30a2a506c0ba88e3265a0324ac485c7293a15fc2a285470f5e455c30e898280bb476c029805d23ae025c8ab405d80a603248c192a10eba629c95197632415014e0af800101920344008805d002a05d40299795286a5b6429a806123320a4c3b892d71b9d018605386fb060601240328061310e06b48d182e71515018635d861125ba5a9c041405d80025e54002d1a3000a4762029c001002a506c46e92fb2f2a00ae8d198dd23a9000600080158022444a006d74923b5000605b801523ee005405b805d187e469c06480110002506c46e80b7001a005425792fb2a86063401c94f10aaa1794b6285bf219a483c08689f902d5005600691bd00ba30fc25780c91a1e032410e92a8801b506c471891b11ba4bec06480e700a612c484282df017200340ba80d1002a00acab0936729c500ae3bf829909fa171c1a1401580565892006c0b900a612c402e84e5283623744be801100020324068801500c21dfc1468ef31df6538c0068372802b014c25791e101721454a718619021e4572006d4e30c321454107941b11ba4becaa1819509ca017461f81752d5a421425888e10072022c174800d017e14ac4d0894f023e094c1a38349002a0afc75c40b9816e468a029c0b723ee039c8df851500a64704ac1917480a70044000925701ce46fc28a94e30c32043ca0d88e1296a06cc02988e702ea00e427580bd023a44cc06e818d01725dbc86140bd9dbe0ee405e861b0c4a15142a39694821f4c1c145963f010a0d1c3b0405381ce02dca0d88e3265a237497d88e5281e239c0088001071a4944bac943f187e497c76c800900a64c1c8bb926100df01bc1dc40e7816e0324bb191a2816f02dc008800123b5)) (q (ReplayFast.packedGroup 6 0x96c02f986d289a024402480a101d6134c0168055059a01641ca86e50dc2090401483eb01ca5734231867e80b303ac0a9850d0052033c2ae8915267501560248c150476059436e87cb01ca0e54a45857680a70324b3a91e2806b4a8c39d80c92cea4a82006c77b0fba1aba002c0051d7e00341548319002a5a741858a410df60124057838728da59d48a891e10b2a62ac8df401580023fc2002c0011de63fc4002800d932e0aa4b4e8f72800b02bc002805f05520c2c37d9675289a51b4c36800d002a012403e91510b2a47848df83010a4a192ca8c830f18a5005615486f6801b1bec1c340058df60e1c02f82a92d3a07ecc36946d289a0c2c0028bf117f61dd4520804900f207c403e400580be1becb4e967528da61b47de82711ece012403e91511f3616543258c53190e01c41d2877500f5000e00283948003000c8e980c9001a057c0538003000209ec029805d0556199c01a82cb002a1b1402d922f13f2023a029c0552345005600a935d00190056064801500a617c400694070555015600680590006000405382c100c5014e006801500aa0a5402995dd058201b402e80590006000405391b1006a01840bb90f925760d2c15c89bf12ba0892029c05300ba016488d805301ee003402a95dd00da13a4043912080ab000c13d805d02be00340cb806f00ca01540a882cb231901be0cb815f00a60054006806d09d2000c00080a7242a174c7888ec904be00d418282cb054d01560cb84e900ba01540328cc680c700d48ed4055883e020a029c1d300dd0056037800d000600547888ef2802b022c06480150f020034036806300a50056064800d01160b040368003002a0154019811d2eb223b446d807700c6014ca80877f0ba6464c13992c680c705dc16280a2802b0324006808b032e074c036805d00b2000c00a808d0efe018c781884b0e6251a406f408d80da0034064808b011a005616081d300ba0164001919125923c0458c8063247a4b143a18014811b0234b4e8b190552000c8f2805d0ba6212c398880f23610236006808b058201b402e80031e063abc77f87310c42258c186408b80b2000c952800d00ba0164001920b0e6a637417388f1284a0294916808b05961e34030408b8116000c75f408b9e220032043d0af05ca510a036c003211e000479398ed00b201b484b408380ba0b9c9aa405d8106017410780030002029c01a815e8107000c8e9406f800609ea032d8dd05ce0192036c0a70006000401a405d80ba120c00640658e7e23bc4d888f113ce13ac42585d3032e454c7ee4061800600040539183006a462a02ec0030002029c8c1803500b2462a029c055023a3ad4a80401f823a037200ac62112c500161db80390b79000e0af801f2346000ca72800c8007007c00181d3001a0014908935d2bba00540298109027e2e62029c6fb0006074c00680c901b6018cbf040058df6001400181d3001a032402991672bba46c4409805d01b6018c8ba84af230d017600280c9001a4d74829800303a615a4756813f0cf2084c8c28bb1319e210a029d1a3001a57748d8800d26ba04ac82e401f85ce0c2c006856926ba007c82e40458f3e157c01c843b0b7900e62af87fd072900c63d086c30709001600682cb26ba016400682c1000a000c8ec91db236204cc8d140058ad2148402c800d0582000c0e980a7059e5a748ed830320ba468c75e813f05ce001200ac17f02f241aa001c00302be476400696710df64d7405394e50606468c8d8905d05ce06145dd400382be0034001801504520042011c0451d79005600a8003001a032488985490a8600c494d88eb11e24feca1289e700560baa00ac003001a032488989f313a64bec94d8023002a00e42a48543006300c478881a11de900e6275808b2a95008ec76800c802b008c0064003801a032400a800323460b0410e91868007000c8894031939643ca001c6b309d600349ae808b006246c4409812b00060bcc2a185490d0e06848484031801a57748d1402b8552028a011cf111d59005600684bd00233c4475e400d80023dc2001d5470005001608e85151945000e15c984c80030324000905d0056431c00a80110046000c0029791001a00c402a815f09d6444c0be94ef031a3262015c0150006001400880232f220524006803102be00e4c334015802a474a011c00d006200540af8003000a00048e9905d23464a6c47588df2ae6619c889956d218d00560018d0f0009004600180050046005400882151df248442f2802a802300548d18003002a004402980c90046001425e808d162a44ea029c2f91d910046001815f09d600440c7816322663af2008c0031d7a000c002802301920044258805302f62b6414291b10a22146c86391bd104e560c31e97970c2a455c203860d30ed014e0648011002a008c0af84eb00060014899818d28a2433425e8b1521e900568ec801502bd00ee04d92f32bdd008e06480230006272c002402380063af48e9911302be13acab988dd25f6000c0be9133031a00440028c99004500e646e92fb0047431c1049112801b000c75e400ba7361662001c003004600340654003807a13ac0058149019200eca78964d11ba4bec97b814d0072000c687924e8073002c01d81630072008c06497632f2a4d9c0a38bc88077444c01d978100720a4201dc0c900460004bb183748073) (q (ReplayFast.packedGroup 6 0x11e0238ebc8093012475e405f80be3af2088c1d3022101e603c80c88063179401841098212037a050c0c5014100e601c81c083670764064417ba63e05ea0afcad9019101fe02f807e8103017c040407d80be01f2081c3a302a5024e04995670a45016e0d9810302ea057a01cc03900b505be2d685b502de04ca020c0b700810766419828483af0abcac6419d833a073a0e8c4e73159031e04784128187074c06381d7189e030c5d440c797b62e6c061c1a9074a054a050c01b018606f204bc555099d024604880a08003025c0004055818e015400040838106000202ec0c700ba00020b4c09102d1023e048808e80b7016c0004061812201820e7c0c70a5a000203cc07900010736bda800080f701ec0004031812200c201cc0910071040e06381028397024411741c981220f1a0e3c091018e0f8a0e2c0c705b9070e06394d4838302440e841bf86b600020dec661000106ee063845e81ab031c06a41b9818e0b220dbc0c7296106d60638c488367031c60e41b1881600020d7c0c7188d03fe04880fe835b024420041ab818e2d3a0d4cbe70001069604883ee834702441f641a1818e29020cfd5cf000106761f08000833714f40004199b20600020cbc0c724290656063988c820f041c0004193b0aa00020c8d86d0001063e06397f28317070c0004185ad6600020c1d5410001007600e80008303592c000417f85f600020bdc0c72ffa000208cc001018e04620bcc0c72bce00020bbc1bd000105ce844800082df02441e7416d941e00020b5c0910791059e5048000816702cc0004165818e1e12034c0690001058e063921082c3031c906415f818e419a0aec0910729056e063830082af031c8664155818e12220a9c0c70915054606382d8829b031c82b4145818e0a920a1c0c70539017e02f8000827f031c1504137818e459a016c091005904cea528000816302c4000412fa68a0002095c1ab000104a60d8800080d701ac0004125818e482a090cba500ea2fc208fc0c704ea468a05ac001016a0942089d0fb22824a9c1988fb88223031c244841f0639043e000802901da4cec058410d800216543318069268903de00080c701ed04261568bea81370004048809a81ef0d9c48b852c80e30004063807081e700040348255268903ae063837906fa122a073c09100021ba403094a481cb109408e823d2121023600086bf0119038606382d6802b000415a95bf11c6246c4729425281e237404484e7261e1cd400a81f3128e186c31281e50a96114421a40df818e468a06dc0010122592cc2a95991412092c13440c78192036c8de800102aa3af410e80c681b7000410e868c800702442f28555000502e65e380b91731035e27c80c8811b634404640cd86f6542a060cb99175207845d240b983c62f02033c00100ce06ec058406d8b9644e2029cdcb1f56188c8cd404180da0bbc02991d331da011402090af208a443c89e914106820492020c06d05de014c8e998ed008a010405c91dc8083425487b804109f21d949b340b98182455c11a905c80db01b410e800100da0554c41915c80db00040e18045013e3c440078ebd01624d14c36852d031a52c41bc813d00da519c3bd8f111d7a014c8e998ed008a431c88980b902ce539c5db406d80a663b402280bd091601b405c8459017f2e945f8826f0425014e048800131da0114b2f8059017e0f34a72848906be027c0518191001e014a065d8830001030640690af206e42f42ec81790c4e322a05ed2a72132463495c93bd21f501b689b913d221e450489f8341017a0bda029c05300da0d9205fc001013e028c00786e70dda02c4c40808c817b275c4ba954481730004905906501aa010416a90cc816f0b5400040b5838614ea057d7b700010246048800081570ad413240a7856a4c3a052c5c709ed02860a386dd0ace0e5204dd86d076a4d1204bc1ab03fd01e61ad82fd016601e2049c7971b75023e0b483ca811b02441ca408ba22601160458000806315540018045006214ec18a837f10c9022e06487f1011a032497681c328b25b5cbf797a9036e640c0458300811b023c046956a811f17bc4fa80c8811b17bc0db85c310ba022cb5d97a88117032417787f0810f4cc48a0408380d62824b25986d022214ba03dc0910372162203cc471215a01e42fb820280f311c485683571bb6080c0788029269e4d14b1893e480e30e04033852c80b721940e2805a80df01cc09f406d86f214b2032c67123ad018e3ba84f880c310fc121405d84424d1202dc43f29490166b3891b080ab14b403381cb0505014e15786b905a20b3c1b694ab0de100fe3b894e6807700fc137811d2a92007a01ad77f2f8500060008fee80271e6c0098363019d00ce15a97290db500a600d800f01d9007e019801e802b0ad401d4005800a482c00084cc800b3bcc002801500be00a402486fb070e0202014c0011fe21bec1c394af22b21cd43598f7329ba2394a0797ea800b3bcc01a800500a6478c064801500be00d418586fb28da0e1cc36953306020984a1a802900aa304c98c91e080ab00d402a86eb09f1015637d830b00aa51b402f986d06020984a1a8379070e01643ba91e1237e192c5fc8c7d0d0a1f9c6444059990e2fec3788c7f067219bc1788c3680ab51b402f986d060209841c386e50dc2321c5fd8c7f0cde4782014d46d04c2) (ReplayFast.packedGroup 6 0x5c3c60780e301e25b9a05acc09180a0324096805300ea2fac1d58c17024e5c3c6068c0f0bca03340cd40a7825a014c025804d17d60e9c08f89df182d01fe02980df019204b40ee81df1812303c0d485f10096054c5f583a70736047c1378c1702463012035cb9f00c3000c0d9405380060464a4980c900a6017c0c881e3263e073c0db808503b65a9a029c05300fe13da029c05300be06440f1976509f60914030934903721a848ee406584b615e4b53405380be064405881e30006009427b85e50be2036c03f8053036e043403e806500920382029c4f700fe078c2f285f100c2036c02f80b1000606cc012806b0646318439181bd019a603c0d787e7034a1a84024805301c23042035c4f700fe17942f8805f0162078c00180250e3a019407080a70092042c0de4065800606cc60a8c1300d6019460b40a780be0644001802501c20294059407f8be2179402f81910162078c001807f02ca1c5419140a580920732021c1053179000e06b804301921dc43a480028087010c06440038006025e01980c880f7011c03e400381ae000c064877101b5000e02f80d7055e01ec41d80c90eea078c0c881cf000606dc1919775102e07b203dc07b0ab6017c0ce822b01e604aa03dc05f01ae03243ba800381ae0abc058805d00f6000a03fc2f5019a01fc0428049065d01ee06b98d3012e02d4281807a813f59d40f181e50fcd0246034805f2b4e245c1ce8144811b13ec0644079acea0322035c7e72eaa5c2cbba80cc80af039c38981c8809b06a40a9404b8352040a019d4930003012c026800100223dc4b3a80db03c6011402f819f034e039c0468595267e475c0c881b70066011c0248a31012228ea019c05f008a067cb3a81a701ce036c04681e3032206dc0f28595016204a499f91d7034601f409a8a310aee28ec011c6dd02b900068e980a70066011400092ab212a008c2a18f7100ae02c40cf818d21ee06cc4f7405780d602f402f4001800201e40cf40018002010eb3a80da80030004053804d00be02c40c681c123ae417402184af21b9010e052890a8003029c0198045000221b4021805700be02c40cf818d013e59d407380db23ae188c04680cf017e05344a58156811b1ae4157808d317102fe0008057008a00cc053805f033e02c40c6809f2cea475c3a880430c4621b4073852120ba14544a58e3b1c7e43cc157884b21f1027e95592a3212a43dc2e5890a80af029c00080430a4200cc8e9905d01be011428a80570b8e172c95584fb0ee2475c09f837080af145406f804500ae02c40cf818d121643dc879854307f657b402c8f7080af01ac02b809f017b12c492a4043806601148c49183230a414c2e580790085015e25e805e808702c40cf818d121642f2000c033000246240d3918c8003029c2908033008602f43338623017e058c9519095022a4ae407d926706e217dc4b88977027e03cc0e18e3525ee23e4996800100ae43da05fc1a723b902f601991d72cea628495c40a78096013405f407980be013625e809e80974764019c04b23ae05ec8de80330096475c25881c0809700cc02686c50095013625e804c80671b1409d80df0066067c035805f00f2067c02f90eb11ca503c03582b5017a474a019d1d301be0ad4019818d0162059c02f90eb11ca503c05380bda78602b4c509308814f00cc0c680b100be059c03cc62704f100ce8e980df056a00f40198a31013a237497b80790c4e42f4a0e905280f300f48e980df056a00cc518809d11ca503c36293d7014e4f0c84b9477017900ce8e980df006605c411191d3030e05c415a80890d8a011487990d50a8601e40e890f88067474c06f82b5007a027447288e1281e25d405f84bd1d120cb405393c3006617dc8eb931f257500ce28884fd0e5a00cc40487b48277008c7b840cf800a4a9205fc047026a01fa04fd67523ad020661980d3174d01c60798144809701c404080ad00be078c024804b033e06440db807d034604d42bb80cf2ace0572040c081023206cc0bd81c100e6476ca1e88dd011201148e9982d13c50206a49811880e700947b8404d837e012e024813b03990096064802383e24c7c0f88023004a027c007804b009a04bc0c881e5036e020405f803902a601c403980df03e609bc88741f398022e745f8808710f621d45fe931b17fd02fe04081f1004a027c02580df23b227e43bd8521227e0d0439a8c62810307c4040877b09f102060f8802301be009404f804b00e2003c09781e500e606440db804d02a6020422c91dc810302fc06f402380be078c0118191263e06dc04041f1b1da051c00880df29ce04fc9b38bf6804b47640d9949331da4d748e9804501be41748ea91570a2a189c012879d23b651dc8ee41cd83b201f20d9c02b1ee206cc15a80de836707340b1413980be04e404d4031836600c20e6d6e11ee105a60b481cc83df0eb4c5e41c7a63e4532085c37b021604140d2807d043e071a059c06701660e0a095c05f016204ac0f6d6a70109079e1d298bc83cb0de41bb815a838301240e0808083c7017c09741db80be011c058812f027b0204563807e80e701cc09e405180e601420a2c0730289050e0398142827f01cc09f407f80fe3af2040c0811d7901f603e8ebc810b021475e413b82763af2098c1311d7904e609c8ebc83b30a3c75e41c185263af209ac1351d79)))) (q (q (ReplayFast.packedGroup 6 0x37c8898459009e002c2ec817d01fa014c11b94bd031a238c2a08549022e02c4996801b0afe14440ac80ef205d015600185fc807300e4027c00323a500e604b911300be02c40c6802b101221b42ec817d00165e3c0be805f0162063448d932d0af615fc28885150072045c0f481bb02ae5ec482e403980be02c4024807d014a03cc0bb8156801705f400595be8057025c88980030056004c0d081b31012176406b86df02ba15040fb8f70805700ac009402f874e0132009c00301920004009402998b20fc4445887118b5004e0018055019221b40098029009e018401c802f275a05ac42087bb0d4100be00180c900c201044368039005e02dc0c581db065207bc27c832901be21b4b8c806b08b20482035c083045900be064804f10da00ba030c0030192013c43685fd01ce00be03f80608053000c009886d005200bc2fe806d01be01ac627407f80064eb427d406d800663340368003319a44da035c86d0376114c890402f816e000c43680df0222022a014c0030026015401780290306037c04584591ee24e445e04029805e01ac001886d0bfa080403087bb27f23f4498d840706f603c401481bd0a0a147a035c86d01cd00be017886d01ce000c05b836f000614845e08bc3032a11641a0402f80061484436802f081e01ac2fe80b720ba0dbcb1d8bc117a25e7443d8bcc80d7000c436806b032a0d0422c82011782313c9fc81df174901ae001852118d231344408c5c805f000c436802f0bfa01860308c5b18b221cc627406180c2325c4468c7a80c321d44408c78805f000c05b836f17a22f0443a8bce80270154064886d03520554026804b035610341d383a500ae004c030802f000621b42fe807b01be0bb4074826f319a443a030c02f014257f2027c2d1004900be001852110da17f436080e90f6a63341a08081208d004e001886d0192015402b804d074e055420680b71432004c020836e8027000c43680550192012c0aa840d009a0e9c1d28057143202dc0d481ab01d606bc9ae802901e201ec06f82ed023e09bc113802f143603b43e4801300c203a41d0827d0ee24e4403f402f90da01540648155081a01341d383a500ae4d7406f81a9035600a409782df01d61114017804f00c203a434d83251266237c035407f80063d1c2ec890280d702647b84061816216bc0ce80e080bb000c0ed836e80ab017460d8061181221fc43a888110f6305460c8c0f182e22b4bce805480c3025c436804d00960e9402a405d819221b402bc03901cd01565cf8beb00ea021201cc03902de218427d81ad0e3616ec09940538bb202a200ac6b3002900c615a820a803b194c0c9401982d2105a001c0c9025a014c00180df003201bc083935d03ce62f41bc8377075200740188d0f03660c6c1158bb917d60c7c02a811f182a1d9470a4031803a0064029812d020e62f41d4839f06ee0de40f3841101be000c0d9808f18122fac191831f062630546018715031d007600c8053025a032408398bd073e0ddc0f3806f26ba000c02b80e1119e013c00e803115b2028407a40318a3a52a40ae83230b0a031a00ec053025a032408398bd07520ddc1bc806f0006056c0bc81cf003a04cc01882f50646183427f40578032014c096806f26ba000c0a840198006006402b814b00c24d740a8801900ae052c030805d26ba04b4001806b0aaa057c0d880fe80d70284b6980e080c307f4029405d8032000c9ae815126ba006400180e1019204b4877835d0052343c02e40578296006402980df019204b42b480bd00c20f3402b8ba90bca039c5d9806b174a116422b808717621fac03f8fd10cda2eba03fc0bd0192015c5d485e501ce2ecc0438bb10fd6014c06f812d003201840358ba508ae11641e68b990ad22e840a780d9174e160403f815c810f021c02980df025a032400c80bd00c2015c5d485e501ce2ecc0358ba508b20f345cc840f2636161c5d08baf174e036425e8a0a810f2e64029812d0192006405e806100ae2ea42f280e7176601ac5d281d51736037c22b83cd019a05240438407081e161c5d18ba1174e5674b928350810f032402b8ba90bca2e64029812d003202f403080e7176601ac5d281d517360334191977500fe100c1ab8359062101fe05e80c900ae2ea42f280e717662ec43f5805301be04b400c806100d62e9422b844908b20f34001856917421ecc0a7960d01a21bec049406b879a037c025804d074e10242068b9d175e2e845d8811f04de0b8a02bc12d017a2e6400c80c90b8e078427d80c10186096402688fd2a72033200cc0df0006028c02b801905122e7a030c15503762e9200cc057025a037c05180031ee200640308c05177201fc05e815518120f948904061819202d409680c901be028c0018f7100322ee403f815503963f4460480e7182e306c43d914080af014c09680c9014601ac0308bb91ee201fc05380bf019e034c5f580f3028601c41ae89f91fa2012c0438c17181221ec4488c1b182a015c01c40d380ea014a067c12d06aa443a05fc0df041e09bc08480f3073a050a053c053014601ac7b880df00c22ee41e68c05017a029c107826f021203cc0a1813f0756199c07c8c16817b032405ac5f109ed029e09680a300d601845dc807f180a034c2b483cd07160d344a0890f0312052449d89fd11a23dc40538c09083220e405a87e3182e) (q (ReplayFast.packedGroup 5 0x840ca811503fa12c41368003211e4a7c9278175263e005495240218006008c0e98021038a040415a80e48043008c0e9806f194e00840018023211e05d464d4021806e008caf1817d006a238482e816111b652d406e831f2a91005e00f8011000e008c01080df08a241740e980df01fa2384a5a88db02fa1454bb5803b245e005c8c240218006007c00780230022001c010845102490086001922d0962005c9278051003a061200fd1d7097a0042007c02301be114400740118022001c03181b30006148400f805f0162078c003802303a60084b538ac701c2073c6058beb0ed2065418f8c148043007c01180e1173e07745dc401f8006148401181d3003e070401080670092078c003802d0ed200ac02d81dd005e2e9c6318141063e0ea45f9402f800615342ba402d80be06440e781b700ca01f2015c0030a422f0c0ca805f0322001c22287690cfe076405940218006012402f80b106de06f408581b31771007e001805f000e008c0e98445008217ac0c580af06de02e429096a702822f0c1d481950cfe1da40e740078002008c0cb845100420004011802b255e0254003805f016202bc0c6905d000600040e98112800f000401181970052578c47094b511b605f401e844908a2115c82e8515023a001c00f83192a91001e00081972bc62384a5a88db02fa00f428a93d7023a00ec00f8253000e02ec3db8077069e09ac986402b804600a4bb5800120c100a6000800323c9008e04b91128043003c7b8401b8002450200cc0032229004e00192a4801f0164012400b994a01d46be400190da032400982a9001606cc0eb8001013e032401980010036078a000c86d0192004c0d9805700160aa40eb80010066037c00780df0192004c00580332226116443681b300ae00a43b880ac801f06a4075804b005e056c176803f0aa5000600180c90002008400c800f025e006e00580130552032443681b303ae015c0f2804d0651006600c800b00260aa406481b303ae1be43b880f701e6006a010c01900260aa400581b30df2006400982a910da5c647ec401980260aa4064800b10da06cc0eb86390c6a015c0158021001e08e409781cf03ca008c07581b5033e0062011c86d0fc2008a015c86d0192004c0d9805700160aa40eb80f327ce073c02f807107460ca2010c0030192002c00982a90366075c31a886d0042073c08d89f100560e6c000804c805721b406480570047002c19440218006032400981b30c6218e40348207005a0084000863910da18d41bc87e10192066402b800b01d607d4717855d0045002e009800b055200ac9af8f7080370b4c04881ce801700ac04b88090072) (ReplayFast.packedGroup 4 0xb7c003400d800a0642005c0050161001e00081e2800b017c000c4b1237a037c00586c5002600440b6802500023dc415a913f000a006a000c00b0d8a004401280450082004c0068097000e002c7b880010112091c87540138022074c025804f00aa00da008c00b0d8a00440394007809a3dc406f80070023002c01891d6800f00ac00384b10021001e00586c5036605b4014804d012e3dc4009800580161cd40c986570302007487580ab11ca1864a12801f004e099c16f800502e6010cbd18433000d013e00e80d6809b002c36280248043099c010400ba3b201e40564007800e002a018c007006100060648001038d012e06580c880836284064400d80024aba002c00d0191000e0018004807f6394064403b8006118a01cc003032900de27b80c8806b000c9c840338eea0322017c00703d500b60038c088057000c0924027800e0c92010c0070641007e0038326803b1dec0644007800e032200bc027021e533ca634015808e04c409c4007802a076c0034015896246f40bd80ac8023000c927400f80024772003c003001e004401181d30a4201bc82e81fd1ee205d464d800300460054008905d0962001c2f5801f0ef611140ca851508a248b4927801d0302064c29885350cae5d5a00ac003004600442908007003e1dec0078f71002e))) (q (ReplayFast.packedGroup 3 0x15e40628015013601ecae28016801300440098025001200acadf88e312362394a128023004e00bc39685c7011900ae00e81b3005600740128001007a0274470897502c604dcbbb81db029900c60338020805302dc010c00f0002007c00e802500520704020805d03b6008401c800901aa44c2010c00100520704004800d0016003c008801f000200940148041007e0174adf88e5284a0bd401080848053001c000800b005200b6024813c805300748eb8147005a3eac014402d803a462431180288013009400e80088053009404b8035179100967b8801f804a0076007803301ad006e07081b30059004e0c6800a8023) (q (ReplayFast.packedGroup 1 0x1401280970012156400080970012000c0028019012e001c0188025003e0074007803b0f0605fc239801a800b008401880050002025c0068029008e) (ReplayFast.packedGroup 0 0x1c0058001005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34311 : (runProg 6 (evenMask 217) (s34311,get4 s34311 0) p34311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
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
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h78 h85 h98 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3144 121),Z7122,(R u1 Z3 1)⟩,⟨(R Z828 u72 72),Z3861,(R (R Z7660 u44 44) u108 108),(R Z828 u72 72)⟩,⟨Z1530,(R (R Z4798 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2487 u108 108),Z5636,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3274,(R (R Z7265 u44 44) u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨Z1019,Z4120,Z7803,Z1019⟩,⟨Z1652,(R (R Z4891 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2660,(R (R Z6718 u21 21) u85 85),Z2660,Z2660⟩⟩,⟨⟨(R u27 Z531 27),Z3434,Z7386,(R u27 Z531 27)⟩,⟨(R Z1196 u85 85),Z4428,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2086 u33 33),(R Z5131 u78 78),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2811,Z6872,Z2811,Z2811⟩⟩,⟨⟨Z688,Z3656,Z7544,Z688⟩,⟨(R u91 Z1390 91),Z4710,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,Z5385,Z2356,Z2356⟩,⟨Z2905,(R (R Z6975 u44 44) u108 108),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3188,Z7158,(R u65 Z28 65)⟩,⟨Z911,Z3884,Z7680,Z911⟩,⟨(R u27 Z1559 27),(R (R Z4817 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,Z5734,Z2554,Z2554⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3295,Z7282,(R (R Z296 u72 72) u102 102)⟩,⟨Z1038,(R Z4174 u78 78),(R (R Z7819 u44 44) u108 108),Z1038⟩,⟨(R Z1791 u33 33),Z4962,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2688,Z6771,Z2688,Z2688⟩⟩,⟨⟨Z579,Z3495,(R (R Z7437 u44 44) u108 108),Z579⟩,⟨(R Z1222 u8 8),Z4506,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5163 u78 78),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2850,Z6906,Z2850,Z2850⟩⟩,⟨⟨Z742,Z3724,(R (R Z7570 u21 21) u85 85),Z742⟩,⟨(R u91 Z1424 91),(R (R Z4738 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z5414,Z2401,Z2401⟩,⟨(R u121 Z2942 121),Z7008,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3207,Z7191,(R u34 (R u1 Z44 1) 34)⟩,⟨Z933,(R (R Z4002 u8 8) u72 72),(R (R Z7769 u44 44) u108 108),Z933⟩,⟨(R u91 Z1598 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u98 98),Z5807,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u1 Z417 1),Z3311,(R (R Z7320 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1133,Z4272,Z7836,Z1133⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5079 u78 78),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u101 Z2740 101),(R (R Z6813 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z614 u108 108),Z3569,(R (R Z7473 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z4594,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2276,(R Z5184 u78 78),Z2276,Z2276⟩,⟨Z2869,Z6927,Z2869,Z2869⟩⟩,⟨⟨Z766,Z3776,(R (R Z7602 u21 21) u85 85),Z766⟩,⟨Z1489,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1489,Z1489⟩,⟨(R Z2432 u103 103),Z5478,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z2976 121),Z7026,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3257,(R (R Z7226 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),(R (R Z4040 u8 8) u72 72),Z7785,(R u91 Z980 91)⟩,⟨Z1631,(R (R Z4871 u8 8) u72 72),Z1631,Z1631⟩,⟨(R Z2644 u123 123),Z5853,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z484,Z3375,Z7368,Z484⟩,⟨Z1154,Z4352,Z1154,Z1154⟩,⟨(R u37 Z1969 37),(R Z5098 u78 78),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2783,Z6854,Z2783,Z2783⟩⟩,⟨⟨Z672,Z3603,(R (R Z7499 u21 21) u85 85),Z672⟩,⟨Z1352,Z4652,Z1352,Z1352⟩,⟨(R u101 Z2317 101),Z5281,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2889,Z6948,Z2889,Z2889⟩⟩,⟨⟨Z793,Z3820,(R (R Z7619 u21 21) u85 85),Z793⟩,⟨Z1510,(R (R Z4777 u8 8) u72 72),Z1510,Z1510⟩,⟨(R Z2460 u44 44),Z5530,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3100 u123 123),(R (R Z7082 u21 21) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3158,(R (R Z7145 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z3866,Z7665,(R u65 Z866 65)⟩,⟨Z1537,(R (R Z4802 u8 8) u72 72),Z1537,Z1537⟩,⟨(R Z2511 u33 33),Z5674,(R Z2511 u33 33),(R Z2511 u33 33)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3278,Z7269,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,(R Z4132 u78 78),Z7807,Z1026⟩,⟨Z1656,(R (R Z4895 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u36 Z2664 36),Z6734,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u91 Z548 91),Z3443,Z7393,(R u91 Z548 91)⟩,⟨(R Z1200 u85 85),Z4448,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5135 u78 78),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2827,Z6879,Z2827,Z2827⟩⟩,⟨⟨Z694,Z3668,(R (R Z7549 u44 44) u108 108),Z694⟩,⟨(R u27 Z1396 27),Z4718,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),Z5399,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z2909,Z6979,Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3195,Z7169,(R u65 Z32 65)⟩,⟨Z920,Z3891,Z7703,Z920⟩,⟨(R u27 Z1566 27),(R (R Z4823 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 Z2561 34),Z5747,(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨(R Z321 u8 8),Z3299,(R (R Z7294 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1095,(R Z4182 u78 78),(R (R Z7823 u44 44) u108 108),Z1095⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5058 u78 78),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2696 u100 100),(R (R Z6786 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z589 u44 44),Z3512,(R (R Z7454 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1228,Z4524,Z1228,Z1228⟩,⟨Z2170,(R Z5170 u78 78),Z2170,Z2170⟩,⟨(R Z2857 u103 103),Z6911,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z751,Z3746,(R (R Z7574 u21 21) u85 85),Z751⟩,⟨(R u91 Z1428 91),(R (R Z4744 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,Z5431,Z2407,Z2407⟩,⟨(R u57 Z2948 57),Z7012,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3211,Z7198,(R u65 Z64 65)⟩,⟨(R u27 Z938 27),(R (R Z4014 u8 8) u72 72),Z7773,(R u27 Z938 27)⟩,⟨Z1614,(R (R Z4847 u8 8) u72 72),Z1614,Z1614⟩,⟨Z2595,Z5813,Z2595,Z2595⟩⟩,⟨⟨(R u65 Z443 65),Z3315,(R (R Z7326 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1137,Z4300,Z7842,Z1137⟩,⟨(R u37 Z1885 37),(R Z5084 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2762,(R (R Z6822 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z618,Z3575,Z7483,Z618⟩,⟨Z1319,Z4608,Z1319,Z1319⟩,⟨(R u37 Z2285 37),(R Z5189 u78 78),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2873,(R (R Z6933 u21 21) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z772,Z3786,(R (R Z7607 u21 21) u85 85),Z772⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2437,Z5482,Z2437,Z2437⟩,⟨(R u121 Z2980 121),Z7031,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3262 u123 123),Z7236,(R u65 Z126 65)⟩,⟨Z990,(R (R Z4048 u8 8) u72 72),Z7790,Z990⟩,⟨Z1640,(R (R Z4875 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2648,Z5857,Z2648,Z2648⟩⟩,⟨⟨Z499,Z3382,Z7372,Z499⟩,⟨Z1167,Z4364,Z1167,Z1167⟩,⟨(R u37 Z1973 37),(R Z5103 u78 78),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2790,Z6858,Z2790,Z2790⟩⟩,⟨⟨Z676,Z3615,Z7506,Z676⟩,⟨(R Z1356 u89 89),Z4666,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2329,Z5308,Z2329,Z2329⟩,⟨Z2893,Z6956,Z2893,Z2893⟩⟩,⟨⟨Z800,Z3825,(R (R Z7627 u21 21) u85 85),Z800⟩,⟨Z1514,(R (R Z4783 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2465,Z5555,Z2465,Z2465⟩,⟨Z3105,(R (R Z7096 u21 21) u85 85),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3174,Z7150,(R u65 Z20 65)⟩,⟨Z894,Z3875,(R (R Z7670 u44 44) u108 108),Z894⟩,⟨(R Z1547 u78 78),(R (R Z4807 u8 8) u72 72),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2525 121),Z5678,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3282,(R (R Z7273 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1030,(R Z4144 u78 78),Z7811,Z1030⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4900 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2674,Z6752,Z2674,Z2674⟩⟩,⟨⟨(R u91 Z557 91),Z3460,Z7405,(R u91 Z557 91)⟩,⟨Z1205,Z4468,Z1205,Z1205⟩,⟨Z2117,(R Z5143 u78 78),Z2117,Z2117⟩,⟨Z2833,Z6893,Z2833,Z2833⟩⟩,⟨⟨Z728,Z3694,Z7555,Z728⟩,⟨(R u27 Z1400 27),Z4726,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5404,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u57 Z2917 57),Z6986,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3199,Z7177,(R u1 Z36 1)⟩,⟨Z925,(R (R Z3982 u8 8) u72 72),(R (R Z7714 u44 44) u108 108),Z925⟩,⟨(R u91 Z1584 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,Z5751,Z2574,Z2574⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3303,Z7301,(R (R Z348 u72 72) u103 103)⟩,⟨Z1109,Z4220,(R (R Z7827 u44 44) u108 108),Z1109⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5065 u78 78),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2700,Z6801,Z2700,Z2700⟩⟩,⟨⟨Z593,Z3545,Z7465,Z593⟩,⟨Z1236,Z4538,Z1236,Z1236⟩,⟨Z2207,(R Z5175 u78 78),Z2207,Z2207⟩,⟨Z2861,Z6918,Z2861,Z2861⟩⟩,⟨⟨Z755,Z3754,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z755⟩,⟨Z1447,(R (R Z4749 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2414,Z5445,Z2414,Z2414⟩,⟨(R u57 Z2952 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z3236 u59 59),Z7206,(R Z87 u98 98)⟩,⟨(R u27 Z954 27),(R (R Z4024 u8 8) u72 72),(R (R Z7777 u44 44) u108 108),(R u27 Z954 27)⟩,⟨Z1620,(R (R Z4853 u8 8) u72 72),Z1620,Z1620⟩,⟨(R Z2619 u59 59),Z5839,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨Z459,Z3337,Z7338,Z459⟩,⟨Z1141,Z4314,Z7850,Z1141⟩,⟨(R u101 Z1901 101),(R Z5088 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,Z6833,Z2771,Z2771⟩⟩,⟨⟨Z643,Z3589,(R (R Z7490 u21 21) u85 85),Z643⟩,⟨(R Z1330 u25 25),Z4616,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2294 37),Z5199,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2877,Z6938,Z2877,Z2877⟩⟩,⟨⟨Z776,Z3792,(R (R Z7611 u21 21) u85 85),Z776⟩,⟨Z1502,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1502,Z1502⟩,⟨Z2444,Z5492,Z2444,Z2444⟩,⟨(R (R Z3073 u44 44) u59 59),Z7045,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z139,Z3266,Z7245,Z139⟩,⟨Z1002,Z4068,Z7794,Z1002⟩,⟨Z1644,(R (R Z4882 u8 8) u72 72),Z1644,Z1644⟩,⟨Z2652,Z5863,Z2652,Z2652⟩⟩,⟨⟨(R Z508 u78 78),Z3388,(R (R Z7377 u44 44) u108 108),(R Z508 u78 78)⟩,⟨Z1180,Z4388,Z1180,Z1180⟩,⟨(R u36 Z2028 36),(R Z5111 u78 78),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R Z2800 u102 102),Z6862,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z680,Z3632,Z7516,Z680⟩,⟨(R u27 Z1364 27),Z4676,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2342,Z5321,Z2342,Z2342⟩,⟨Z2897,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z809,Z3833,(R (R Z7636 u44 44) u108 108),Z809⟩,⟨Z1518,(R (R Z4788 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2475,Z5584,Z2475,Z2475⟩,⟨(R u57 Z3117 57),(R (R Z7101 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3181,(R (R Z7154 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z906,Z3880,Z7674,Z906⟩,⟨(R Z1552 u78 78),(R (R Z4811 u8 8) u72 72),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2541,Z5700,Z2541,Z2541⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3291,(R (R Z7277 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1034,(R Z4156 u78 78),Z7815,Z1034⟩,⟨Z1765,(R Z4906 u78 78),Z1765,Z1765⟩,⟨Z2680,Z6758,Z2680,Z2680⟩⟩,⟨⟨Z566,Z3470,(R (R Z7420 u21 21) u85 85),Z566⟩,⟨Z1212,Z4488,Z1212,Z1212⟩,⟨(R Z2140 u44 44),(R Z5158 u78 78),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2839,Z6899,Z2839,Z2839⟩⟩,⟨⟨Z735,Z3710,Z7563,Z735⟩,⟨(R u27 Z1404 27),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,Z5410,Z2388,Z2388⟩,⟨(R u121 Z2932 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3203,Z7182,(R u1 Z40 1)⟩,⟨Z929,(R (R Z3992 u8 8) u72 72),Z7719,Z929⟩,⟨(R u91 Z1591 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z5800,Z2585,Z2585⟩⟩,⟨⟨Z406,Z3307,Z7309,Z406⟩,⟨Z1113,Z4248,(R (R Z7831 u44 44) u108 108),Z1113⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5071 u78 78),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u101 Z2729 101),(R (R Z6807 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z605,Z3563,(R (R Z7469 u44 44) u108 108),Z605⟩,⟨Z1245,Z4546,Z1245,Z1245⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5179 u78 78),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2865,Z6923,Z2865,Z2865⟩⟩,⟨⟨Z760,Z3762,(R (R Z7586 u21 21) u85 85),Z760⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R (R Z4753 u8 8) u72 72) u78 78),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2421,Z5460,Z2421,Z2421⟩,⟨(R u57 Z2956 57),(R (R Z7021 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3245,(R (R Z7218 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R Z4033 u8 8) u72 72),(R (R Z7781 u44 44) u108 108),(R u91 Z971 91)⟩,⟨Z1626,(R (R Z4857 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2632,Z5848,Z2632,Z2632⟩⟩,⟨⟨Z478,Z3352,Z7349,Z478⟩,⟨(R Z1145 u85 85),Z4328,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1959 37),(R Z5093 u78 78),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),Z6850,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z666 u78 78),Z3595,(R (R Z7495 u21 21) u85 85),(R Z666 u78 78)⟩,⟨Z1346,Z4636,Z1346,Z1346⟩,⟨(R u101 Z2310 101),Z5221,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2881,Z6943,Z2881,Z2881⟩⟩,⟨⟨Z784,Z3814,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z784⟩,⟨Z1506,(R (R Z4772 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2451,Z5500,Z2451,Z2451⟩,⟨(R (R Z3077 u44 44) u59 59),Z7060,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z175,Z3270,Z7261,Z175⟩,⟨Z1013,Z4100,(R (R Z7799 u44 44) u108 108),Z1013⟩,⟨Z1648,(R (R Z4887 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2656,Z5868,Z2656,Z2656⟩⟩,⟨⟨Z512,Z3417,(R (R Z7381 u44 44) u108 108),Z512⟩,⟨Z1184,Z4412,Z1184,Z1184⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R Z5116 u78 78),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2805 u102 102),(R (R Z6866 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z684,Z3639,Z7536,Z684⟩,⟨(R u91 Z1380 91),Z4692,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),Z5354,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2901,(R (R Z6968 u21 21) u85 85),Z2901,Z2901⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z3854,Z7654,(R (R Z824 u72 72) u78 78)⟩,⟨Z1524,(R (R Z4794 u8 8) u72 72),Z1524,Z1524⟩,⟨(R Z2482 u108 108),Z5596,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u121 Z3137 121),Z7114,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3149 121),Z7124,(R u1 Z5 1)⟩,⟨(R (R Z829 u72 72) u78 78),Z3862,Z7661,(R (R Z829 u72 72) u78 78)⟩,⟨Z1531,(R (R Z4799 u8 8) u72 72),Z1531,Z1531⟩,⟨(R u57 Z2490 57),Z5656,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z191 u100 100),Z3275,Z7266,(R Z191 u100 100)⟩,⟨Z1021,(R Z4122 u78 78),Z7804,Z1021⟩,⟨Z1653,(R (R Z4892 u8 8) u72 72),Z1653,Z1653⟩,⟨(R u36 Z2661 36),Z6719,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u91 Z541 91),Z3437,Z7387,(R u91 Z541 91)⟩,⟨(R Z1197 u85 85),Z4436,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5132 u78 78),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,Z6873,Z2813,Z2813⟩⟩,⟨⟨Z689,Z3661,(R (R Z7546 u44 44) u108 108),Z689⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4712,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2358,Z5386,Z2358,Z2358⟩,⟨Z2906,Z6976,Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3192,Z7159,(R u65 Z29 65)⟩,⟨Z913,Z3886,Z7683,Z913⟩,⟨(R u27 Z1560 27),(R (R Z4819 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 Z2557 34),Z5735,(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3296,Z7283,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1039,(R Z4176 u78 78),(R (R Z7820 u44 44) u108 108),Z1039⟩,⟨Z1811,Z4970,Z1811,Z1811⟩,⟨Z2691,(R (R Z6772 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨Z582,Z3508,Z7438,Z582⟩,⟨(R Z1224 u8 8),Z4508,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5164 u78 78),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2853 u103 103),Z6908,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z744,Z3739,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z744⟩,⟨(R u91 Z1425 91),(R (R Z4739 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z5415,Z2403,Z2403⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7009 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3208,Z7194,(R u34 (R u1 Z45 1) 34)⟩,⟨Z934,(R (R Z4004 u8 8) u72 72),Z7770,Z934⟩,⟨Z1603,(R (R Z4844 u8 8) u72 72),Z1603,Z1603⟩,⟨(R Z2592 u98 98),Z5808,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3312,(R (R Z7323 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z1134,Z4280,Z7837,Z1134⟩,⟨(R u37 Z1879 37),(R Z5081 u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),(R (R Z6814 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z615 u108 108),Z3570,Z7474,(R Z615 u108 108)⟩,⟨(R Z1252 u72 72),Z4596,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2278 37),(R Z5185 u78 78),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2870,Z6928,Z2870,Z2870⟩⟩,⟨⟨Z768,Z3780,(R (R Z7604 u21 21) u85 85),Z768⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R Z4759 u8 8) u72 72) u78 78),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2433 u103 103),Z5479,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z2977 121),Z7027,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3258 u123 123),Z7230,(R u65 Z117 65)⟩,⟨(R u91 Z982 91),(R (R Z4042 u8 8) u72 72),Z7786,(R u91 Z982 91)⟩,⟨Z1634,(R (R Z4872 u8 8) u72 72),Z1634,Z1634⟩,⟨(R Z2645 u123 123),Z5854,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z485,Z3376,Z7369,Z485⟩,⟨Z1155,Z4354,Z1155,Z1155⟩,⟨(R u37 Z1970 37),(R Z5099 u78 78),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z6855,Z2784,Z2784⟩⟩,⟨⟨Z673,Z3604,(R (R Z7500 u21 21) u85 85),Z673⟩,⟨Z1353,Z4660,Z1353,Z1353⟩,⟨(R u101 Z2320 101),Z5282,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2890,Z6951,Z2890,Z2890⟩⟩,⟨⟨Z796,Z3822,(R (R Z7620 u21 21) u85 85),Z796⟩,⟨Z1511,(R (R Z4780 u8 8) u72 72),Z1511,Z1511⟩,⟨(R Z2461 u44 44),Z5538,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7088 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3170,Z7146,(R u1 Z15 1)⟩,⟨(R u65 Z872 65),Z3868,(R (R Z7667 u44 44) u108 108),(R u65 Z872 65)⟩,⟨Z1539,(R (R Z4804 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u121 Z2516 121),Z5675,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3279,Z7270,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,(R Z4134 u78 78),Z7808,Z1027⟩,⟨Z1657,(R (R Z4896 u8 8) u72 72),Z1657,Z1657⟩,⟨Z2665,(R (R Z6735 u21 21) u85 85),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z550 91),Z3449,(R (R Z7398 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1201,Z4452,Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R Z5136 u78 78),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2829,Z6880,Z2829,Z2829⟩⟩,⟨⟨Z695,Z3670,(R (R Z7550 u44 44) u108 108),Z695⟩,⟨(R u27 Z1397 27),Z4720,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2377 u78 78) u102 102),Z5400,(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z2910,Z6980,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3196,Z7172,(R u65 Z33 65)⟩,⟨Z922,(R (R Z3976 u8 8) u72 72),(R (R Z7705 u44 44) u108 108),Z922⟩,⟨(R u27 Z1571 27),(R (R Z4824 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2563,Z5748,Z2563,Z2563⟩⟩,⟨⟨(R Z322 u8 8),Z3300,Z7296,(R Z322 u8 8)⟩,⟨Z1106,(R Z4184 u78 78),(R (R Z7824 u44 44) u108 108),Z1106⟩,⟨(R Z1815 u100 100),(R Z5061 u78 78),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2697 u100 100),Z6795,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z590 u44 44),Z3536,(R (R Z7461 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1229,Z4526,Z1229,Z1229⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5171 u78 78),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R Z2858 u103 103),Z6913,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z752,Z3749,(R (R Z7575 u21 21) u85 85),Z752⟩,⟨(R u91 Z1429 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,Z5432,Z2409,Z2409⟩,⟨(R u57 Z2949 57),Z7013,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3219,Z7199,(R u65 Z66 65)⟩,⟨(R u27 Z941 27),(R (R Z4016 u8 8) u72 72),Z7774,(R u27 Z941 27)⟩,⟨Z1615,(R (R Z4848 u8 8) u72 72),Z1615,Z1615⟩,⟨Z2600,Z5814,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z447 65),Z3316,Z7335,(R u65 Z447 65)⟩,⟨Z1138,Z4304,Z7843,Z1138⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5085 u78 78),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2764,Z6823,Z2764,Z2764⟩⟩,⟨⟨Z621,Z3577,Z7485,Z621⟩,⟨Z1324,Z4610,Z1324,Z1324⟩,⟨(R u37 Z2287 37),(R Z5190 u78 78),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2874,Z6934,Z2874,Z2874⟩⟩,⟨⟨Z773,Z3787,(R (R Z7608 u21 21) u85 85),Z773⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R (R Z4764 u8 8) u72 72) u78 78),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2438,Z5487,Z2438,Z2438⟩,⟨(R u121 Z2981 121),Z7033,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3263 u123 123),(R (R Z7241 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z995,(R Z4052 u78 78),Z7791,Z995⟩,⟨Z1641,(R (R Z4876 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2649,Z5860,Z2649,Z2649⟩⟩,⟨⟨Z501,Z3384,Z7374,Z501⟩,⟨Z1168,Z4368,Z1168,Z1168⟩,⟨(R u37 Z1974 37),(R Z5106 u78 78),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2792,Z6859,Z2792,Z2792⟩⟩,⟨⟨Z677,Z3616,Z7509,Z677⟩,⟨(R Z1357 u89 89),Z4668,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2332,Z5312,Z2332,Z2332⟩,⟨Z2894,(R (R Z6959 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R Z801 u8 8),Z3828,(R (R Z7628 u21 21) u85 85),(R Z801 u8 8)⟩,⟨Z1515,(R (R Z4784 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2469,Z5556,Z2469,Z2469⟩,⟨(R u57 Z3106 57),(R (R Z7098 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3178,Z7151,(R u65 Z21 65)⟩,⟨Z896,Z3876,(R (R Z7671 u44 44) u108 108),Z896⟩,⟨(R Z1549 u78 78),(R (R Z4808 u8 8) u72 72),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u121 Z2529 121),Z5691,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3283,(R (R Z7274 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1031,(R Z4146 u78 78),Z7812,Z1031⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4901 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2675,Z6755,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z558 91),Z3463,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u91 Z558 91)⟩,⟨Z1206,Z4472,Z1206,Z1206⟩,⟨(R u34 Z2126 34),(R Z5144 u78 78),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨Z2834,(R (R Z6894 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z729,Z3696,Z7556,Z729⟩,⟨(R u27 Z1401 27),Z4728,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z5405,Z2382,Z2382⟩,⟨(R u57 Z2923 57),Z6988,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3200,Z7179,(R u1 Z37 1)⟩,⟨Z926,(R (R Z3984 u8 8) u72 72),(R (R Z7715 u44 44) u108 108),Z926⟩,⟨(R u91 Z1585 91),(R (R Z4829 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,Z5752,Z2578,Z2578⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3304,Z7303,(R (R Z349 u72 72) u103 103)⟩,⟨Z1110,Z4232,(R (R Z7828 u44 44) u108 108),Z1110⟩,⟨(R u36 Z1824 36),(R Z5066 u78 78),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u37 Z2703 37),Z6804,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z596,Z3546,Z7466,Z596⟩,⟨Z1238,Z4540,Z1238,Z1238⟩,⟨Z2211,(R Z5176 u78 78),Z2211,Z2211⟩,⟨Z2862,(R (R Z6919 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z757,Z3756,(R (R Z7582 u21 21) u85 85),Z757⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4750 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2415,Z5451,Z2415,Z2415⟩,⟨(R u57 Z2953 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z88,Z3239,(R (R Z7208 u44 44) u108 108),Z88⟩,⟨(R u91 Z964 91),(R (R Z4026 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),(R u91 Z964 91)⟩,⟨Z1621,(R (R Z4854 u8 8) u72 72),Z1621,Z1621⟩,⟨Z2623,Z5840,Z2623,Z2623⟩⟩,⟨⟨Z471,Z3339,Z7339,Z471⟩,⟨(R Z1142 u85 85),Z4316,Z7851,(R Z1142 u85 85)⟩,⟨(R u101 Z1902 101),(R Z5089 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2774 u38 38),Z6835,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z657,Z3591,(R (R Z7492 u21 21) u85 85),Z657⟩,⟨(R Z1331 u25 25),Z4620,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2299,Z5213,Z2299,Z2299⟩,⟨Z2878,(R (R Z6939 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z777,Z3810,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z777⟩,⟨Z1503,(R (R Z4768 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2445,Z5493,Z2445,Z2445⟩,⟨(R Z3074 u59 59),(R (R Z7046 u44 44) u108 108),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨Z141,Z3267,(R (R Z7258 u44 44) u108 108),Z141⟩,⟨Z1005,Z4072,Z7795,Z1005⟩,⟨Z1645,(R (R Z4883 u8 8) u72 72),Z1645,Z1645⟩,⟨(R u36 Z2653 36),Z5864,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z509,Z3390,(R (R Z7378 u44 44) u108 108),Z509⟩,⟨Z1181,Z4400,Z1181,Z1181⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5112 u78 78),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2802 u102 102),(R (R Z6863 u44 44) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z681,Z3633,Z7519,Z681⟩,⟨(R u27 Z1365 27),Z4680,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2345,Z5322,Z2345,Z2345⟩,⟨Z2898,(R (R Z6965 u21 21) u85 85),Z2898,Z2898⟩⟩,⟨⟨Z810,Z3835,Z7640,Z810⟩,⟨Z1519,(R (R Z4790 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2476,Z5586,Z2476,Z2476⟩,⟨(R u57 Z3118 57),(R (R Z7102 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,(R (R Z7155 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z908,Z3881,Z7676,Z908⟩,⟨Z1553,(R (R Z4812 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u34 Z2547 34),Z5703,(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3292,Z7278,(R (R Z271 u8 8) u38 38)⟩,⟨Z1035,(R Z4160 u78 78),Z7816,Z1035⟩,⟨(R u36 Z1773 36),(R Z4912 u78 78),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2682,Z6760,Z2682,Z2682⟩⟩,⟨⟨Z570,Z3472,(R (R Z7421 u21 21) u85 85),Z570⟩,⟨Z1214,Z4492,Z1214,Z1214⟩,⟨Z2150,(R Z5159 u78 78),Z2150,Z2150⟩,⟨Z2841,Z6901,Z2841,Z2841⟩⟩,⟨⟨Z737,Z3716,Z7565,Z737⟩,⟨(R u91 Z1421 91),(R (R Z4734 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z5411,Z2389,Z2389⟩,⟨(R u121 Z2933 121),Z7003,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3204,Z7184,(R u1 Z41 1)⟩,⟨Z930,(R (R Z3994 u8 8) u72 72),Z7720,Z930⟩,⟨(R u91 Z1592 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u98 98),Z5803,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3308,Z7311,(R u1 Z408 1)⟩,⟨Z1114,Z4252,(R (R Z7832 u44 44) u108 108),Z1114⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z5072 u78 78),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u101 Z2732 101),(R (R Z6810 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z608,Z3564,(R (R Z7470 u44 44) u108 108),Z608⟩,⟨(R Z1248 u72 72),Z4548,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z5180 u78 78),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2866,Z6924,Z2866,Z2866⟩⟩,⟨⟨Z761,Z3763,(R (R Z7597 u21 21) u85 85),Z761⟩,⟨Z1476,(R (R (R Z4754 u8 8) u72 72) u78 78),Z1476,Z1476⟩,⟨Z2424,Z5462,Z2424,Z2424⟩,⟨(R u121 Z2973 121),Z7022,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3246,(R (R Z7219 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),(R (R Z4034 u8 8) u72 72),Z7782,(R u91 Z973 91)⟩,⟨Z1627,(R (R Z4858 u8 8) u72 72),Z1627,Z1627⟩,⟨Z2639,Z5849,Z2639,Z2639⟩⟩,⟨⟨Z480,Z3353,Z7351,Z480⟩,⟨(R Z1146 u85 85),Z4336,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5095 u78 78),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2779 u38 38),Z6851,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z668 u78 78),Z3596,(R (R Z7496 u21 21) u85 85),(R Z668 u78 78)⟩,⟨Z1347,Z4640,Z1347,Z1347⟩,⟨(R u101 Z2311 101),Z5233,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2886,Z6944,Z2886,Z2886⟩⟩,⟨⟨Z787,Z3816,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z787⟩,⟨Z1507,(R (R Z4773 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2455,Z5504,Z2455,Z2455⟩,⟨Z3089,(R (R Z7061 u44 44) u108 108),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z181,Z3271,Z7262,Z181⟩,⟨Z1014,Z4104,(R (R Z7800 u44 44) u108 108),Z1014⟩,⟨Z1649,(R (R Z4888 u8 8) u72 72),Z1649,Z1649⟩,⟨(R u36 Z2657 36),Z5869,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u27 Z518 27),Z3420,(R (R Z7382 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1193,Z4416,Z1193,Z1193⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z5123 u78 78),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2806,(R (R Z6867 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z685,Z3641,Z7537,Z685⟩,⟨(R u91 Z1381 91),Z4696,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z5361,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2902,(R (R Z6970 u21 21) u85 85),Z2902,Z2902⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z3858,Z7655,(R (R Z825 u72 72) u78 78)⟩,⟨Z1526,(R (R Z4795 u8 8) u72 72),Z1526,Z1526⟩,⟨(R Z2483 u108 108),Z5601,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u121 Z3138 121),Z7116,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3150 121),(R (R Z7138 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R (R Z852 u21 21) u25 25),Z3863,Z7662,(R (R Z852 u21 21) u25 25)⟩,⟨Z1533,(R (R Z4800 u8 8) u72 72),Z1533,Z1533⟩,⟨(R u57 Z2497 57),Z5659,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3276,Z7267,(R (R Z192 u72 72) u100 100)⟩,⟨Z1022,(R Z4124 u78 78),Z7805,Z1022⟩,⟨Z1654,(R (R Z4893 u8 8) u72 72),Z1654,Z1654⟩,⟨Z2662,Z6723,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z544 91),Z3439,Z7388,(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),Z4440,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),(R Z5133 u78 78),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2815,Z6874,Z2815,Z2815⟩⟩,⟨⟨Z690,Z3663,(R (R Z7547 u44 44) u108 108),Z690⟩,⟨Z1394,Z4714,Z1394,Z1394⟩,⟨Z2361,Z5388,Z2361,Z2361⟩,⟨Z2907,Z6977,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3193,Z7165,(R u65 Z30 65)⟩,⟨Z914,Z3888,(R (R Z7698 u44 44) u108 108),Z914⟩,⟨(R u27 Z1564 27),(R (R Z4820 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2558 34),Z5736,(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3297,Z7289,(R (R Z298 u78 78) u102 102)⟩,⟨Z1040,(R Z4178 u78 78),(R (R Z7821 u44 44) u108 108),Z1040⟩,⟨(R (R Z1812 u100 100) u103 103),Z5008,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2694 u100 100),Z6773,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z587 u44 44),Z3509,Z7439,(R Z587 u44 44)⟩,⟨(R Z1225 u8 8),Z4512,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2168 u98 98),(R Z5165 u78 78),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2855 u103 103),Z6909,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z747,Z3742,(R (R Z7572 u21 21) u85 85),Z747⟩,⟨(R u91 Z1426 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z5416,Z2404,Z2404⟩,⟨Z2946,Z7010,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3209,(R (R Z7195 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z935,(R (R Z4006 u8 8) u72 72),Z7771,Z935⟩,⟨Z1606,(R (R Z4845 u8 8) u72 72),Z1606,Z1606⟩,⟨(R Z2593 u98 98),Z5811,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3313,(R (R Z7324 u21 21) u85 85),(R u65 Z437 65)⟩,⟨Z1135,Z4292,Z7838,Z1135⟩,⟨(R u37 Z1880 37),(R Z5082 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z6817 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R Z616 u108 108),Z3572,Z7475,(R Z616 u108 108)⟩,⟨(R Z1253 u72 72),Z4600,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2281 37),(R Z5187 u78 78),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2871,Z6929,Z2871,Z2871⟩⟩,⟨⟨Z770,Z3783,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z770⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R Z4760 u8 8) u72 72) u78 78),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2434 u103 103),Z5480,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z2978 121),Z7028,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3259 u123 123),(R (R Z7231 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z985,(R (R Z4044 u8 8) u72 72),Z7787,Z985⟩,⟨Z1635,(R (R Z4873 u8 8) u72 72),Z1635,Z1635⟩,⟨(R Z2646 u123 123),Z5855,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z488,Z3378,(R (R Z7370 u44 44) u108 108),Z488⟩,⟨Z1157,Z4356,Z1157,Z1157⟩,⟨(R u37 Z1971 37),(R Z5100 u78 78),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2786,(R (R Z6856 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z674,Z3613,Z7503,Z674⟩,⟨(R Z1354 u89 89),Z4662,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2322 101),Z5283,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2891,(R (R Z6952 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨(R Z798 u8 8),Z3823,(R (R Z7622 u21 21) u85 85),(R Z798 u8 8)⟩,⟨Z1512,(R (R Z4781 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2463,Z5540,Z2463,Z2463⟩,⟨(R (R Z3102 u108 108) u123 123),Z7093,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3172,Z7147,(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z878 u85 85) u89 89),Z3873,(R (R Z7668 u44 44) u108 108),(R (R Z878 u85 85) u89 89)⟩,⟨Z1541,(R (R Z4805 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u121 Z2519 121),Z5676,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3280,Z7271,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1028,(R Z4136 u78 78),Z7809,Z1028⟩,⟨Z1658,(R (R Z4898 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u36 Z2666 36),(R (R Z6741 u44 44) u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u91 Z554 91),Z3452,Z7400,(R u91 Z554 91)⟩,⟨Z1202,Z4456,Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R Z5137 u78 78),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2830,Z6883,Z2830,Z2830⟩⟩,⟨⟨Z724,Z3689,(R (R Z7551 u44 44) u108 108),Z724⟩,⟨(R u27 Z1398 27),Z4722,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2379 u78 78) u102 102),Z5401,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z2911,Z6983,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3197,Z7173,(R u65 Z34 65)⟩,⟨Z923,(R (R (R Z3978 u8 8) u72 72) u78 78),(R (R Z7712 u44 44) u108 108),Z923⟩,⟨(R u27 Z1572 27),(R (R Z4825 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2568,Z5749,Z2568,Z2568⟩⟩,⟨⟨(R Z323 u8 8),Z3301,Z7299,(R Z323 u8 8)⟩,⟨Z1107,(R Z4188 u78 78),(R (R Z7825 u44 44) u108 108),Z1107⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5062 u78 78),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R Z2698 u100 100),(R (R Z6799 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z591 u44 44),Z3539,Z7462,(R Z591 u44 44)⟩,⟨Z1232,Z4532,Z1232,Z1232⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z5172 u78 78),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2859,Z6916,Z2859,Z2859⟩⟩,⟨⟨Z753,Z3750,(R (R Z7576 u21 21) u85 85),Z753⟩,⟨(R u91 Z1430 91),(R (R Z4747 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z5441,Z2411,Z2411⟩,⟨(R u57 Z2950 57),Z7014,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3233 u59 59),Z7201,(R u65 Z67 65)⟩,⟨(R u27 Z945 27),(R (R Z4020 u8 8) u72 72),Z7775,(R u27 Z945 27)⟩,⟨Z1617,(R (R Z4850 u8 8) u72 72),Z1617,Z1617⟩,⟨(R Z2616 u59 59),Z5815,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u65 Z450 65),Z3317,(R (R Z7336 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1139,Z4308,Z7844,Z1139⟩,⟨(R u101 Z1898 101),(R Z5086 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2766,Z6825,Z2766,Z2766⟩⟩,⟨⟨Z640,Z3578,Z7488,Z640⟩,⟨(R Z1328 u25 25),Z4612,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u37 Z2290 37),(R Z5191 u78 78),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2875,Z6935,Z2875,Z2875⟩⟩,⟨⟨Z774,Z3789,(R (R Z7609 u21 21) u85 85),Z774⟩,⟨Z1500,(R (R (R Z4765 u8 8) u72 72) u78 78),Z1500,Z1500⟩,⟨Z2439,Z5490,Z2439,Z2439⟩,⟨(R u121 Z2982 121),Z7034,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3264,Z7242,(R u65 Z129 65)⟩,⟨Z1000,Z4060,Z7792,Z1000⟩,⟨Z1642,(R (R Z4877 u8 8) u72 72),Z1642,Z1642⟩,⟨(R u36 Z2650 36),Z5861,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z506 u78 78),Z3385,Z7375,(R Z506 u78 78)⟩,⟨(R Z1170 u21 21),Z4372,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2011,(R Z5108 u78 78),Z2011,Z2011⟩,⟨Z2794,Z6860,Z2794,Z2794⟩⟩,⟨⟨Z678,Z3619,Z7513,Z678⟩,⟨(R Z1358 u89 89),Z4670,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2339,Z5318,Z2339,Z2339⟩,⟨Z2895,(R (R Z6960 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨(R Z802 u8 8),Z3829,(R (R Z7629 u21 21) u85 85),(R Z802 u8 8)⟩,⟨Z1516,(R (R Z4785 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2470,Z5582,Z2470,Z2470⟩,⟨(R u57 Z3111 57),(R (R Z7099 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3179,(R (R Z7152 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z898,Z3877,(R (R Z7672 u44 44) u108 108),Z898⟩,⟨(R Z1550 u78 78),(R (R Z4809 u8 8) u72 72),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u121 Z2532 121),Z5693,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z247,Z3284,(R (R Z7275 u44 44) u108 108),Z247⟩,⟨Z1032,(R Z4148 u78 78),Z7813,Z1032⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R Z4902 u8 8) u72 72),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2677,Z6756,Z2677,Z2677⟩⟩,⟨⟨Z560,Z3465,(R (R Z7417 u21 21) u85 85),Z560⟩,⟨Z1208,Z4478,Z1208,Z1208⟩,⟨(R u34 Z2135 34),(R Z5145 u78 78),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨Z732,Z3706,Z7559,Z732⟩,⟨(R u27 Z1402 27),Z4730,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2385,Z5408,Z2385,Z2385⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z6989,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3201,Z7180,(R u1 Z38 1)⟩,⟨Z927,(R (R Z3988 u8 8) u72 72),(R (R Z7716 u44 44) u108 108),Z927⟩,⟨(R u91 Z1586 91),(R (R Z4831 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2580,Z5796,Z2580,Z2580⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3305,Z7304,(R (R Z350 u72 72) u103 103)⟩,⟨Z1111,Z4240,(R (R Z7829 u44 44) u108 108),Z1111⟩,⟨(R u36 Z1825 36),(R Z5067 u78 78),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u37 Z2712 37),Z6805,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z602,Z3550,Z7467,Z602⟩,⟨Z1240,Z4542,Z1240,Z1240⟩,⟨Z2214,(R Z5177 u78 78),Z2214,Z2214⟩,⟨Z2863,Z6920,Z2863,Z2863⟩⟩,⟨⟨Z758,Z3757,(R (R Z7584 u21 21) u85 85),Z758⟩,⟨(R Z1470 u25 25),(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2418,Z5452,Z2418,Z2418⟩,⟨(R u57 Z2954 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3240,Z7214,(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R (R Z4028 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),(R u91 Z967 91)⟩,⟨Z1622,(R (R Z4855 u8 8) u72 72),Z1622,Z1622⟩,⟨Z2626,Z5841,Z2626,Z2626⟩⟩,⟨⟨Z472,Z3341,(R (R Z7346 u44 44) u108 108),Z472⟩,⟨(R Z1143 u85 85),Z4320,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1903 101),(R Z5090 u78 78),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2776 u38 38),Z6848,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z660,Z3593,(R (R Z7493 u21 21) u85 85),Z660⟩,⟨Z1344,Z4628,Z1344,Z1344⟩,⟨(R u101 Z2304 101),Z5214,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2879,Z6940,Z2879,Z2879⟩⟩,⟨⟨Z780,Z3811,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z780⟩,⟨Z1504,(R (R Z4769 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2449,Z5494,Z2449,Z2449⟩,⟨(R (R Z3075 u44 44) u59 59),Z7047,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3268,Z7259,(R u36 Z161 36)⟩,⟨Z1008,Z4080,(R (R Z7797 u44 44) u108 108),Z1008⟩,⟨Z1646,(R (R Z4885 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2654,Z5865,Z2654,Z2654⟩⟩,⟨⟨(R Z510 u78 78),Z3412,(R (R Z7379 u44 44) u108 108),(R Z510 u78 78)⟩,⟨Z1182,Z4404,Z1182,Z1182⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),(R Z5113 u78 78),(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨(R Z2803 u102 102),(R (R Z6864 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z682,Z3635,(R (R Z7532 u44 44) u108 108),Z682⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4684,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2348,Z5331,Z2348,Z2348⟩,⟨Z2899,(R (R Z6966 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨Z813,Z3839,Z7652,Z813⟩,⟨Z1520,(R (R Z4792 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2477,Z5587,Z2477,Z2477⟩,⟨(R u121 Z3132 121),(R (R Z7106 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3186,(R (R Z7156 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z909,Z3882,Z7678,Z909⟩,⟨(R u27 Z1554 27),(R (R Z4814 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2551 34),Z5705,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R Z272 u38 38),Z3293,Z7279,(R Z272 u38 38)⟩,⟨Z1036,(R Z4164 u78 78),Z7817,Z1036⟩,⟨(R u36 Z1775 36),(R Z4917 u78 78),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2684,Z6765,Z2684,Z2684⟩⟩,⟨⟨Z576,Z3483,(R (R Z7427 u44 44) u108 108),Z576⟩,⟨Z1216,Z4500,Z1216,Z1216⟩,⟨Z2162,(R Z5161 u78 78),Z2162,Z2162⟩,⟨Z2845,Z6902,Z2845,Z2845⟩⟩,⟨⟨Z738,Z3718,(R (R Z7567 u21 21) u85 85),Z738⟩,⟨(R u91 Z1422 91),(R (R Z4735 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,Z5412,Z2392,Z2392⟩,⟨(R u121 Z2939 121),Z7005,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3205,(R (R Z7189 u21 21) u85 85),(R u34 (R u1 Z42 1) 34)⟩,⟨Z931,(R (R Z3996 u8 8) u72 72),Z7721,Z931⟩,⟨(R u91 Z1596 91),(R (R Z4840 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2589,Z5805,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z411 1),Z3309,(R (R Z7313 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1115,Z4254,Z7833,Z1115⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z5073 u78 78),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u101 Z2734 101),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z612,Z3566,(R (R Z7471 u44 44) u108 108),Z612⟩,⟨Z1249,Z4550,Z1249,Z1249⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z5181 u78 78),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2867,(R (R Z6925 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z764,Z3764,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z764⟩,⟨Z1477,(R (R (R Z4755 u8 8) u72 72) u78 78),Z1477,Z1477⟩,⟨(R Z2429 u103 103),Z5473,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z2974 121),Z7023,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3247,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),(R (R Z4036 u8 8) u72 72),Z7783,(R u91 Z977 91)⟩,⟨Z1628,(R (R Z4869 u8 8) u72 72),Z1628,Z1628⟩,⟨(R Z2641 u123 123),Z5850,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z481,Z3372,(R (R Z7363 u44 44) u108 108),Z481⟩,⟨Z1147,Z4344,Z1147,Z1147⟩,⟨(R u37 Z1961 37),(R Z5096 u78 78),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,Z6852,Z2780,Z2780⟩⟩,⟨⟨(R Z669 u78 78),Z3598,(R (R Z7497 u21 21) u85 85),(R Z669 u78 78)⟩,⟨Z1350,Z4644,Z1350,Z1350⟩,⟨(R u101 Z2313 101),Z5264,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2887,Z6945,Z2887,Z2887⟩⟩,⟨⟨Z789,Z3817,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z789⟩,⟨Z1508,(R (R Z4775 u8 8) u72 72),Z1508,Z1508⟩,⟨(R Z2456 u44 44),Z5506,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3096,Z7074,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3272,Z7263,(R Z188 u72 72)⟩,⟨Z1016,Z4108,(R (R Z7801 u44 44) u108 108),Z1016⟩,⟨Z1650,(R (R Z4889 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2658,Z5870,Z2658,Z2658⟩⟩,⟨⟨(R u27 Z522 27),Z3432,Z7383,(R u27 Z522 27)⟩,⟨Z1194,Z4420,Z1194,Z1194⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R Z5127 u78 78),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨Z2808,(R (R Z6868 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z686,Z3642,Z7538,Z686⟩,⟨(R u91 Z1387 91),Z4700,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),Z5369,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2903,Z6973,Z2903,Z2903⟩⟩,⟨⟨(R Z826 u78 78),Z3859,Z7656,(R Z826 u78 78)⟩,⟨Z1527,(R (R Z4796 u8 8) u72 72),Z1527,Z1527⟩,⟨(R Z2484 u108 108),Z5604,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u121 Z3142 121),Z7119,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3155,Z7143,(R u1 Z9 1)⟩,⟨(R u65 Z859 65),Z3864,Z7663,(R u65 Z859 65)⟩,⟨Z1535,(R (R Z4801 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u57 Z2499 57),Z5661,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3277,Z7268,(R (R Z193 u72 72) u100 100)⟩,⟨Z1025,(R Z4128 u78 78),Z7806,Z1025⟩,⟨Z1655,(R (R Z4894 u8 8) u72 72),Z1655,Z1655⟩,⟨(R u36 Z2663 36),Z6727,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u91 Z546 91),Z3441,Z7392,(R u91 Z546 91)⟩,⟨Z1199,Z4444,Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R Z5134 u78 78),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,Z6876,Z2824,Z2824⟩⟩,⟨⟨Z691,Z3666,(R (R Z7548 u44 44) u108 108),Z691⟩,⟨(R u27 Z1395 27),Z4716,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z5389,Z2367,Z2367⟩,⟨Z2908,Z6978,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3194,Z7168,(R u65 Z31 65)⟩,⟨Z918,Z3890,Z7701,Z918⟩,⟨(R u27 Z1565 27),(R (R Z4822 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2560 34),Z5737,(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨Z300,Z3298,Z7293,Z300⟩,⟨Z1041,(R Z4180 u78 78),(R (R Z7822 u44 44) u108 108),Z1041⟩,⟨(R (R Z1813 u100 100) u103 103),Z5025,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2695,Z6785,Z2695,Z2695⟩⟩,⟨⟨(R Z588 u44 44),Z3510,Z7440,(R Z588 u44 44)⟩,⟨(R Z1227 u8 8),Z4520,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5168 u78 78),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2856 u103 103),(R (R Z6910 u44 44) u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z749,Z3743,(R (R Z7573 u21 21) u85 85),Z749⟩,⟨(R u91 Z1427 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,Z5417,Z2406,Z2406⟩,⟨(R u57 Z2947 57),Z7011,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3210,Z7196,(R u65 Z63 65)⟩,⟨Z936,(R (R Z4008 u8 8) u72 72),Z7772,Z936⟩,⟨Z1608,(R (R Z4846 u8 8) u72 72),Z1608,Z1608⟩,⟨Z2594,Z5812,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z441 65),Z3314,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u65 Z441 65)⟩,⟨Z1136,Z4298,Z7839,Z1136⟩,⟨(R u37 Z1881 37),(R Z5083 u78 78),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2758,Z6821,Z2758,Z2758⟩⟩,⟨⟨(R Z617 u108 108),Z3574,Z7476,(R Z617 u108 108)⟩,⟨Z1307,Z4604,Z1307,Z1307⟩,⟨(R u37 Z2284 37),(R Z5188 u78 78),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2872,Z6932,Z2872,Z2872⟩⟩,⟨⟨Z771,Z3784,(R (R Z7606 u21 21) u85 85),Z771⟩,⟨(R Z1496 u89 89),(R (R (R Z4761 u8 8) u72 72) u78 78),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2435,Z5481,Z2435,Z2435⟩,⟨(R u121 Z2979 121),Z7029,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3260 u123 123),Z7232,(R u65 Z125 65)⟩,⟨Z989,(R (R Z4046 u8 8) u72 72),Z7789,Z989⟩,⟨Z1636,(R (R Z4874 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2647,Z5856,Z2647,Z2647⟩⟩,⟨⟨Z489,Z3380,Z7371,Z489⟩,⟨Z1158,Z4360,Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R Z5101 u78 78),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,Z6857,Z2788,Z2788⟩⟩,⟨⟨Z675,Z3614,(R (R Z7505 u44 44) u108 108),Z675⟩,⟨(R Z1355 u89 89),Z4664,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2325,Z5305,Z2325,Z2325⟩,⟨Z2892,Z6953,Z2892,Z2892⟩⟩,⟨⟨(R Z799 u8 8),Z3824,(R (R Z7623 u21 21) u85 85),(R Z799 u8 8)⟩,⟨Z1513,(R (R Z4782 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2464,Z5541,Z2464,Z2464⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7095 u21 21) u85 85),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3173,Z7149,(R u65 Z19 65)⟩,⟨Z883,Z3874,(R (R Z7669 u44 44) u108 108),Z883⟩,⟨Z1544,(R (R Z4806 u8 8) u72 72),Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z5677,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3281,(R (R Z7272 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1029,(R Z4140 u78 78),Z7810,Z1029⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4899 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2667 36),Z6744,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u91 Z555 91),Z3456,(R (R Z7404 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1203,Z4460,Z1203,Z1203⟩,⟨Z2112,(R Z5140 u78 78),Z2112,Z2112⟩,⟨Z2831,(R (R Z6888 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨Z726,Z3690,Z7554,Z726⟩,⟨(R u27 Z1399 27),Z4724,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2380 u78 78) u102 102),Z5403,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨(R u57 Z2915 57),(R (R Z6985 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨Z35,Z3198,(R (R Z7175 u21 21) u85 85),Z35⟩,⟨Z924,(R (R (R Z3980 u8 8) u72 72) u78 78),(R (R Z7713 u44 44) u108 108),Z924⟩,⟨(R u91 Z1580 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2571,Z5750,Z2571,Z2571⟩⟩,⟨⟨(R Z324 u8 8),Z3302,(R (R Z7300 u44 44) u108 108),(R Z324 u8 8)⟩,⟨Z1108,Z4204,(R (R Z7826 u44 44) u108 108),Z1108⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5064 u78 78),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R Z2699 u100 100),Z6800,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z592,Z3540,Z7463,Z592⟩,⟨Z1234,Z4536,Z1234,Z1234⟩,⟨(R (R Z2195 u44 44) u59 59),(R Z5174 u78 78),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2860,Z6917,Z2860,Z2860⟩⟩,⟨⟨Z754,Z3752,(R (R Z7579 u21 21) u85 85),Z754⟩,⟨Z1446,(R (R Z4748 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2412,Z5443,Z2412,Z2412⟩,⟨(R u57 Z2951 57),Z7015,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3234 u59 59),(R (R Z7202 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R u27 Z947 27),(R (R Z4022 u8 8) u72 72),(R (R Z7776 u44 44) u108 108),(R u27 Z947 27)⟩,⟨Z1618,(R (R Z4852 u8 8) u72 72),Z1618,Z1618⟩,⟨(R Z2618 u59 59),Z5816,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R Z455 u89 89),Z3321,Z7337,(R Z455 u89 89)⟩,⟨Z1140,Z4312,Z7849,Z1140⟩,⟨(R u101 Z1899 101),(R Z5087 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2768,(R (R Z6832 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z642,Z3579,(R (R Z7489 u21 21) u85 85),Z642⟩,⟨(R Z1329 u25 25),Z4614,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u37 Z2291 37),(R Z5192 u78 78),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2876,Z6937,Z2876,Z2876⟩⟩,⟨⟨Z775,Z3791,(R (R Z7610 u21 21) u85 85),Z775⟩,⟨Z1501,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1501,Z1501⟩,⟨Z2443,Z5491,Z2443,Z2443⟩,⟨Z2998,Z7039,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3265,Z7244,(R u65 Z130 65)⟩,⟨Z1001,Z4064,Z7793,Z1001⟩,⟨Z1643,(R (R Z4879 u8 8) u72 72),Z1643,Z1643⟩,⟨Z2651,Z5862,Z2651,Z2651⟩⟩,⟨⟨(R Z507 u78 78),Z3386,Z7376,(R Z507 u78 78)⟩,⟨(R Z1174 u21 21),Z4380,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u36 Z2016 36),(R Z5109 u78 78),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2797,Z6861,Z2797,Z2797⟩⟩,⟨⟨Z679,Z3620,(R (R Z7515 u44 44) u108 108),Z679⟩,⟨(R u27 Z1363 27),Z4672,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z5320,Z2341,Z2341⟩,⟨Z2896,(R (R Z6963 u21 21) u85 85),Z2896,Z2896⟩⟩,⟨⟨(R Z803 u8 8),Z3830,(R (R Z7632 u21 21) u85 85),(R Z803 u8 8)⟩,⟨Z1517,(R (R Z4787 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2471,Z5583,Z2471,Z2471⟩,⟨(R u57 Z3112 57),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3180,(R (R Z7153 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z901,Z3879,Z7673,Z901⟩,⟨(R Z1551 u78 78),(R (R Z4810 u8 8) u72 72),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2537,Z5696,Z2537,Z2537⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3288,(R (R Z7276 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1033,(R Z4154 u78 78),Z7814,Z1033⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z4903 u8 8) u72 72),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2678,(R (R Z6757 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z565,Z3469,(R (R Z7419 u21 21) u85 85),Z565⟩,⟨Z1210,Z4480,Z1210,Z1210⟩,⟨(R u34 Z2137 34),(R Z5146 u78 78),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2837,Z6896,Z2837,Z2837⟩⟩,⟨⟨Z733,Z3708,Z7562,Z733⟩,⟨(R u27 Z1403 27),Z4732,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2386,Z5409,Z2386,Z2386⟩,⟨(R u121 Z2931 121),Z7001,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3202,(R (R Z7181 u44 44) u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z928,(R (R Z3990 u8 8) u72 72),(R (R Z7717 u44 44) u108 108),Z928⟩,⟨(R u91 Z1590 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,Z5797,Z2582,Z2582⟩⟩,⟨⟨(R Z352 u103 103),Z3306,(R (R Z7307 u21 21) u85 85),(R Z352 u103 103)⟩,⟨Z1112,Z4244,(R (R Z7830 u44 44) u108 108),Z1112⟩,⟨(R u36 Z1828 36),(R Z5069 u78 78),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u37 Z2714 37),(R (R Z6806 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z603,Z3551,(R (R Z7468 u44 44) u108 108),Z603⟩,⟨Z1242,Z4544,Z1242,Z1242⟩,⟨(R (R Z2217 u108 108) u123 123),(R Z5178 u78 78),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2864,Z6921,Z2864,Z2864⟩⟩,⟨⟨Z759,Z3760,(R (R Z7585 u21 21) u85 85),Z759⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R (R Z4752 u8 8) u72 72) u78 78),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2420,Z5457,Z2420,Z2420⟩,⟨(R u57 Z2955 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3241,(R (R Z7215 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R (R Z4032 u8 8) u72 72),(R (R Z7780 u44 44) u108 108),(R u91 Z970 91)⟩,⟨Z1623,(R (R Z4856 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2630,Z5847,Z2630,Z2630⟩⟩,⟨⟨Z475,Z3351,Z7347,Z475⟩,⟨(R Z1144 u85 85),Z4324,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5091 u78 78),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z2777 u38 38),(R (R Z6849 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z665 u78 78),Z3594,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R Z665 u78 78)⟩,⟨Z1345,Z4632,Z1345,Z1345⟩,⟨(R u101 Z2307 101),Z5215,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2880,Z6942,Z2880,Z2880⟩⟩,⟨⟨Z781,Z3813,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z781⟩,⟨Z1505,(R (R Z4770 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2450,Z5496,Z2450,Z2450⟩,⟨(R (R Z3076 u44 44) u59 59),Z7059,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3269,Z7260,(R Z162 u8 8)⟩,⟨Z1011,Z4088,(R (R Z7798 u44 44) u108 108),Z1011⟩,⟨Z1647,(R (R Z4886 u8 8) u72 72),Z1647,Z1647⟩,⟨(R u36 Z2655 36),Z5866,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z511 u78 78),Z3415,(R (R Z7380 u44 44) u108 108),(R Z511 u78 78)⟩,⟨Z1183,Z4406,Z1183,Z1183⟩,⟨(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R Z5115 u78 78),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),(R (R Z6865 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z683,Z3637,Z7533,Z683⟩,⟨(R u91 Z1379 91),Z4688,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),Z5338,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2900,(R (R Z6967 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨Z822,Z3840,(R (R Z7653 u44 44) u108 108),Z822⟩,⟨Z1522,(R (R Z4793 u8 8) u72 72),Z1522,Z1522⟩,⟨Z2481,Z5591,Z2481,Z2481⟩,⟨(R u121 Z3136 121),Z7113,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3187,(R (R Z7157 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z910,Z3883,Z7679,Z910⟩,⟨(R u27 Z1558 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2553 34),Z5707,(R u34 Z2553 34),(R u34 Z2553 34)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3294,Z7280,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1037,(R Z4168 u78 78),(R (R Z7818 u44 44) u108 108),Z1037⟩,⟨Z1782,Z4945,Z1782,Z1782⟩,⟨Z2686,Z6770,Z2686,Z2686⟩⟩,⟨⟨Z577,Z3491,Z7431,Z577⟩,⟨Z1219,Z4504,Z1219,Z1219⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5162 u78 78),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2847,Z6905,Z2847,Z2847⟩⟩,⟨⟨Z739,Z3722,(R (R Z7569 u21 21) u85 85),Z739⟩,⟨(R u91 Z1423 91),(R (R Z4736 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,Z5413,Z2398,Z2398⟩,⟨(R u121 Z2940 121),Z7006,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3206,Z7190,(R u1 Z43 1)⟩,⟨Z932,(R (R Z4000 u8 8) u72 72),Z7728,Z932⟩,⟨(R u91 Z1597 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u98 98),Z5806,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u1 Z415 1),Z3310,Z7317,(R u1 Z415 1)⟩,⟨Z1132,Z4258,Z7835,Z1132⟩,⟨(R u36 Z1837 36),(R Z5076 u78 78),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u101 Z2738 101),(R (R Z6812 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z613 u108 108),Z3568,(R (R Z7472 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R Z1250 u72 72),Z4592,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2222 u123 123),(R Z5183 u78 78),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2868,Z6926,Z2868,Z2868⟩⟩,⟨⟨Z765,Z3765,(R (R Z7599 u21 21) u85 85),Z765⟩,⟨Z1483,(R (R (R Z4756 u8 8) u72 72) u78 78),Z1483,Z1483⟩,⟨(R Z2430 u103 103),Z5474,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z2975 121),Z7024,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3251,(R (R Z7221 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),(R (R Z4038 u8 8) u72 72),Z7784,(R u91 Z979 91)⟩,⟨Z1629,(R (R Z4870 u8 8) u72 72),Z1629,Z1629⟩,⟨(R Z2642 u123 123),Z5851,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z482,Z3373,Z7367,Z482⟩,⟨Z1148,Z4348,Z1148,Z1148⟩,⟨(R u37 Z1962 37),(R Z5097 u78 78),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2781,Z6853,Z2781,Z2781⟩⟩,⟨⟨Z670,Z3602,(R (R Z7498 u21 21) u85 85),Z670⟩,⟨Z1351,Z4648,Z1351,Z1351⟩,⟨(R u101 Z2316 101),Z5265,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2888,(R (R Z6946 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z790,Z3818,(R (R Z7618 u21 21) u85 85),Z790⟩,⟨Z1509,(R (R Z4776 u8 8) u72 72),Z1509,Z1509⟩,⟨(R Z2458 u44 44),Z5508,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7075 u44 44) u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3273,Z7264,(R (R Z189 u72 72) u100 100)⟩,⟨Z1018,Z4112,(R (R Z7802 u44 44) u108 108),Z1018⟩,⟨Z1651,(R (R Z4890 u8 8) u72 72),Z1651,Z1651⟩,⟨(R u36 Z2659 36),Z5871,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u27 Z524 27),Z3433,Z7384,(R u27 Z524 27)⟩,⟨(R Z1195 u85 85),Z4424,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),(R Z5129 u78 78),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2810,Z6870,Z2810,Z2810⟩⟩,⟨⟨Z687,Z3653,(R (R Z7539 u44 44) u108 108),Z687⟩,⟨(R u91 Z1388 91),Z4704,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),Z5384,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z2904,Z6974,Z2904,Z2904⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z3860,Z7657,(R (R Z827 u72 72) u78 78)⟩,⟨Z1528,(R (R Z4797 u8 8) u72 72),Z1528,Z1528⟩,⟨(R Z2486 u108 108),Z5606,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R u121 Z3143 121),(R (R Z7121 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34311 ok34311)
