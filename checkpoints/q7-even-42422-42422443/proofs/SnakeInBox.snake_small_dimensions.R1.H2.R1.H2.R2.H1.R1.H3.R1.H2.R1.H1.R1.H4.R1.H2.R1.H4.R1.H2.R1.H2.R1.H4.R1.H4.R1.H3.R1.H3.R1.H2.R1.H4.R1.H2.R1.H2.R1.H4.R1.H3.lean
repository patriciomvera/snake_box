import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s28927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 10847144907794660253702) (lf 8855274920576303972398) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638077641) (lf 124808529051708) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 7674566193072293806102) (lf 1941731) (lf 1941731))) (node (node (lf 1384593) (lf 1035922481221517356) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 8412679170193105797178) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 7010555458514021908492) (lf 15101206733) (lf 15101206733)) (node (lf 132507057660081) (lf 140747823611930) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570207763) (lf 1026932874152804428) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 9298240000213807661152) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868874) (lf 738668408241160206) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072701) (lf 8560181050895361425440) (lf 2072701) (lf 2072701))) (node (node (lf 2214813719) (lf 1144046255673950320) (lf 2214813719) (lf 2214813719)) (node (lf 17248428193) (lf 1044959918186889238) (lf 17248428193) (lf 17248428193)) (node (lf 1892579) (lf 6493974571253223391252) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 8560172052492199690288) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 9298194936729743179822) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 140752723673156) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 8191147084731138834454) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 8043744298613848326220) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1153040261258608652) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8191093047033168429088) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 1080981565829988359) (lf 12147925139) (lf 12147925139)) (node (lf 12013854871) (lf 1022407284762116108) (lf 12013854871) (lf 12013854871)) (node (lf 53332690034775) (lf 882783596854050830) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061709118554334) (lf 792723698397610020) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 4228046863) (lf 8043591158634331406380) (lf 4228046863) (lf 4228046863)) (node (lf 8338874188302428700867) (lf 1022407286104293408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1153011674492731412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178801) (lf 972881979022753848) (lf 3178801) (lf 3178801)))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 8486421107193269551156) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 140754334498910) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906480301) (lf 7969849206241004863510) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1026919677798285319) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 9298194953222417596492) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 6051207674188580175886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024117) (lf 8560081971703559094304) (lf 1024117) (lf 1024117))) (node (node (lf 5972893717) (lf 1026943867054456837) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 1022424877082640398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612375) (lf 8560145012202737745934) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293443) (lf 1153025969217847332) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 9298077842039919706156) (lf 11208532131) (lf 11208532131)) (node (lf 12027664485213765386246) (lf 140752723378208) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1071983720075411622) (lf 936830091722719252) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440955) (lf 999906875724562492) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 783720902088310828) (lf 204817) (lf 204817)) (node (lf 90673421184014633310388236) (lf 8486529193584326639668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966907023) (lf 1153006176397639692) (lf 14966907023) (lf 14966907023)) (node (lf 2089199) (lf 6493974574551758274586) (lf 2089199) (lf 2089199))) (node (node (lf 5436088337) (lf 1026922978548154426) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 8486511200076538052698) (lf 3557187619) (lf 3557187619)) (node (lf 6510288969) (lf 7305604285601620901902) (lf 6510288969) (lf 6510288969)) (node (lf 16443580633) (lf 140748226265120) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1022439171136667668) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 1153049057485979662) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178773) (lf 8560262118987189125158) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499043) (lf 8855464070661142249516) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 855780692867924016) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 1153049057888632852) (lf 15638257833) (lf 15638257833)) (node (lf 3195211) (lf 8560289153779092930622) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 8486421103894734667822) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 17181925436) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1153009475603660822) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 1080958477629521964) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9298140900131284402234) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 140746884055052) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 1153025968546758682) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 1080976069681348684) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 9298240002412830916708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956382669815962) (lf 7305658328797149446158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 8560226086891635212320) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214780943) (lf 1144052852743716988) (lf 2214780943) (lf 2214780943)) (node (lf 140750240481440) (lf 1022407285701640218) (lf 140750240481440) (lf 140750240481440)) (node (lf 57731139018789) (lf 7231844334202947633172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 1153030368069730352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9372080992216517935150) (lf 11342766245) (lf 11342766245)) (node (lf 5436448781) (lf 1130525565549002822) (lf 5436448781) (lf 5436448781)) (node (lf 7315693645) (lf 855766396733685782) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 9298122895628379537484) (lf 105015105872015) (lf 105015105872015)) (node (lf 729157) (lf 5682263785514463297550) (lf 729157) (lf 729157)) (node (lf 2056437) (lf 7010510433512864399392) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 1144031962157006934) (lf 5838675991) (lf 5838675991)) (node (lf 11946737814) (lf 1022424876948422668) (lf 11946737814) (lf 11946737814)) (node (lf 6510338135) (lf 1044913185855307790) (lf 6510338135) (lf 6510338135)) (node (lf 2105599) (lf 8560081973902582349860) (lf 2105599) (lf 2105599))) (node (node (lf 10551960982613844508694) (lf 9297969755648862617644) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 6778626117) (lf 137999447162912) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798918) (lf 7231916391796985692180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 140750642249784) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3539325) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 8265105214304626065460) (lf 12550791339) (lf 12550791339)) (node (lf 14966989003) (lf 6493893502061884063756) (lf 14966989003) (lf 14966989003)) (node (lf 8523751535) (lf 8191237156723686408214) (lf 8523751535) (lf 8523751535))) (node (node (lf 11745239183) (lf 1080962875541815348) (lf 11745239183) (lf 11745239183)) (node (lf 11879702697) (lf 8265123247394833252438) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 7010438366023221690382) (lf 122610110881943) (lf 122610110881943)) (node (lf 958517) (lf 882793492458700832) (lf 958517) (lf 958517))) (node (node (lf 10268893333) (lf 1035951068523839584) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 1044959917650018318) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 8560172033800502018062) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1153040262869221412) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 8486466138791496826924) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 1022424878559035428) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243913) (lf 7969849205141493235732) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195197) (lf 140750776483900) (lf 3195197) (lf 3195197)))) (node (node (node (lf 598057) (lf 837764097616855084) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 9371981916323250487348) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480043151502) (lf 7010483400919983849484) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129454063665) (lf 8191075029336124031002) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 1080966172666970119) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9298185953719744233562) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 1153006176531857422) (lf 14564384921) (lf 14564384921)) (node (lf 17181868248) (lf 7969849211738563002400) (lf 17181868248) (lf 17181868248))) (node (node (lf 14698373275) (lf 1135032459483644004) (lf 14698373275) (lf 14698373275)) (node (lf 8523341871) (lf 140754333892628) (lf 8523341871) (lf 8523341871)) (node (lf 141302345441489) (lf 675621311724306452) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293461) (lf 1153049059096592422) (lf 3293461) (lf 3293461))) (node (node (lf 125905692598437) (lf 9371981911925203976236) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 1022439173015715888) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 7010456384819777716246) (lf 16175145161) (lf 16175145161)) (node (lf 3490133) (lf 8191327254005001420868) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 9298140893534214635566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 1130525565012131902) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 8191093041535610290198) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 1135001673158066220) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 9298167921729048674362) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609772716176) (lf 7969849200743446724620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107209818288) (lf 8560289133987883630618) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161207443) (lf 1135019265344110668) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 9372026979807314968678) (lf 99517749035156) (lf 99517749035156)) (node (lf 745549) (lf 7010555459613533536270) (lf 745549) (lf 745549)) (node (lf 2089087) (lf 1153040262600785952) (lf 2089087) (lf 2089087))) (node (node (lf 6375612431) (lf 6862972516317008347180) (lf 6375612431) (lf 6375612431)) (node (lf 4765294659) (lf 1130507970409906202) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 8560009907512451268628) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326247) (lf 1153040263674527792) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 8412553066105004310580) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 1022439175163199568) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 140747555143702) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797121270329483268) (lf 918833288956182580) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 9298140910026889052236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063285182484) (lf 7010429358823966933006) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056403) (lf 1153012774809681952) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 1035947769988956250) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 171527639564328) (lf 1044959917515800588) (lf 171527639564328) (lf 171527639564328)) (node (lf 8523604059) (lf 936826793187835918) (lf 8523604059) (lf 8523604059)) (node (lf 17249050849) (lf 972867685371543588) (lf 17249050849) (lf 17249050849))) (node (node (lf 1297089471455625232) (lf 8264979109117012951084) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840344261) (lf 1130507970812559392) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 855765297222058004) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178809) (lf 1044953867785797688) (lf 3178809) (lf 3178809)))) (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 8855419039062914973748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027382927) (lf 6051198665889813790732) (lf 14027382927) (lf 14027382927)) (node (lf 8523735087) (lf 8191291199919214952470) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 1144013269854748679) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 8855446079352376918102) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 7969669057857863204878) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 999887084515164192) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 1135030259721961477) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1022405086275698708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 7969930266636251168782) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 8560081975002093977638) (lf 3293449) (lf 3293449))) (node (node (lf 29140078338083) (lf 8412697176895033917484) (lf 29140078338083) (lf 29140078338083)) (node (lf 14430036163) (lf 855775195309785126) (lf 14430036163) (lf 14430036163)) (node (lf 13282160193960348811304) (lf 7674728321559367811092) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178821) (lf 140751984590908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253511) (lf 981879285827190828) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 7896125300132025040954) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 738667308729532428) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488242360368) (lf 8191102050933888303130) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 1144016568860000314) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9372081016405773746266) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 7010483402019495477262) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 7305793446681575456800) (lf 1024123) (lf 1024123))) (node (node (lf 10403094669) (lf 1135033558861054054) (lf 10403094669) (lf 10403094669)) (node (lf 1564847) (lf 1022413882503069718) (lf 1564847) (lf 1564847)) (node (lf 1153045214564909216) (lf 7674521155976508391444) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293463) (lf 140749299974192) (lf 3293463) (lf 3293463))) (node (node (lf 8412490009117514285188) (lf 6862999539014284247086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 140754334122032) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 8559982887014198624278) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 8191327260602071187536) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 9371954891426951331886) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 1022431477776384068) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 792716001547780118) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 837765197128482862) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9298194943326812946490) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 7969930265536739541004) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 6493992592248802672672) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 981902375571374166) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1022398488668962828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1024097) (lf 8560081961807954444302) (lf 1024097) (lf 1024097)) (node (lf 14093884496544365527102) (lf 747687702123823140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375563287) (lf 8486285994806401679404) (lf 6375563287) (lf 6375563287)) (node (lf 14161584323) (lf 1022439171539320858) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 7231862348601457147924) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 114354578489400) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 7896125296833490157620) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1130525566756962392) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 999881586957058070) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 1008905281503756340) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 8855446073854818779212) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 8559955861018387841038) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7231916398394055458848) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 1135026961187028999) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1022399588314824718) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 140747018305550) (lf 15101321431) (lf 15101321431)) (node (lf 2105585) (lf 882795691481989156) (lf 2105585) (lf 2105585))) (node (node (lf 15100813465) (lf 9371783753541599313964) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878448541828) (lf 1022435873407041568) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166999238) (lf 999880487445397524) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3309881) (lf 972881979022753852) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598023) (lf 98965106622469) (lf 598023) (lf 598023)) (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966939847) (lf 5903633720499123699724) (lf 14966939847) (lf 14966939847)) (node (lf 16175194287) (lf 1153040261929697302) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 981886982408585274) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 9298194958719975735382) (lf 16174686353) (lf 16174686353)) (node (lf 999917878962077846) (lf 5903651735997144842254) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523800663) (lf 936836688792485920) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959644179) (lf 1144037459580928096) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810925) (lf 124804502355988) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 8191327224318187470862) (lf 6510223393) (lf 6510223393)) (node (lf 3260685) (lf 140748628885542) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 8486511174787770613804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1130525563401519142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 8191327227616722354196) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211591) (lf 7969876249829001691198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253509) (lf 1026915281966759980) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 8486421110491804434490) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192721) (lf 7969732107153134878732) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 1153018271965249562) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 981896878013235276) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9371972933313251541088) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 8191075022739054264334) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 8560172043696106668064) (lf 2072827) (lf 2072827))) (node (node (lf 10738679956) (lf 1135039056419192944) (lf 10738679956) (lf 10738679956)) (node (lf 17114325167) (lf 1022431474689376278) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 1153003977911222292) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 8191210149419573297200) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 9371756733043346669614) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 138003608223800) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 720658407778156566) (lf 811051) (lf 811051)) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3391845) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 9297996778346138517550) (lf 11342766243) (lf 11342766243)) (node (lf 15638143177) (lf 138003608223804) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 7969714098252183502870) (lf 2056429) (lf 2056429))) (node (node (lf 1646737) (lf 1035922479140667399) (lf 1646737) (lf 1646737)) (node (lf 26941189349391) (lf 9298122885732774887482) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948557) (lf 7969786150348663422988) (lf 16174948557) (lf 16174948557)) (node (lf 141303419314385) (lf 7674701303260138422298) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812127763) (lf 1026932871938015239) (lf 1812127763) (lf 1812127763)) (node (lf 64325524332597) (lf 9372026976508780085344) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331868826) (lf 7010501416418004992014) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389500989) (lf 1153030366995988512) (lf 8389500989) (lf 8389500989))) (node (node (lf 2214813711) (lf 1144046255204073479) (lf 2214813711) (lf 2214813711)) (node (lf 12752126112) (lf 140754333909014) (lf 12752126112) (lf 12752126112)) (node (lf 1859779) (lf 720657307998093332) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 1153029268558086192) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 9371981913024715604014) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 140754334285892) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 8560081966206000955414) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 1035923578652311557) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 8265105227498765598796) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698569923) (lf 1153043559793541132) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 8560027928508030550048) (lf 811059) (lf 811059))) (node (node (lf 12147957909) (lf 1135024762768031830) (lf 12147957909) (lf 12147957909)) (node (lf 12819161239) (lf 1022408384273760268) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701915) (lf 936826793187803150) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153061709118554302) (lf 7010555471708161441828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6375530511) (lf 8264952087519248678956) (lf 6375530511) (lf 6375530511)) (node (lf 1613893) (lf 1022408385615937568) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1153012774004375572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 999903577189630008) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 9298077846437966217268) (lf 12550774955) (lf 12550774955)) (node (lf 1062962225558880396) (lf 5534662810227242549260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 8191210135125922136086) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 1026919680147488820) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 9298239989218691383372) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 6493929531958414721038) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 1153018272367902752) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 1026943869269082208) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 1022431474152505358) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587355) (lf 1153025967741452302) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 7969876235535350530084) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 8043744281021662281772) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 140754333990944) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 972858889278554132) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 140750642249788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 810742499852582956) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 9298185932829023305780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 6051252709085342334988) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 720660606532976666) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 1026922978682372154) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 8855446081551400173658) (lf 3557187603) (lf 3557187603)) (node (lf 12691792317210438467608) (lf 7674539167076483022862) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248887001) (lf 7231979448788838760480) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698111123) (lf 1080989263820882020) (lf 14698111123) (lf 14698111123)) (node (lf 4228341807) (lf 1130525562193559572) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179297) (lf 5682272796012252938260) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 1153040263003439142) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565667) (lf 9298185928430976794668) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 1022424879364341808) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 5903651740395191353366) (lf 16175145189) (lf 16175145189)) (node (lf 3260753) (lf 7674737355146901635140) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 9298077843139431333934) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256454401242972170) (lf 1022424880303865918) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056431) (lf 738672806019235862) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 1135001672419213317) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 8412724206189379584058) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 855760899175579660) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014928) (lf 8191291202118238208026) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161191059) (lf 1080976068271767559) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 9372026978707803340900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794715) (lf 1153012773601722382) (lf 794715) (lf 794715)) (node (lf 140754468946164) (lf 1153035864554209312) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 4228128791) (lf 1144052852273938439) (lf 4228128791) (lf 4228128791)) (node (lf 140750240481440) (lf 1022408385213284378) (lf 140750240481440) (lf 140750240481440)) (node (lf 107598678076773038304280644) (lf 7674566191972782178324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 7969930285327948841008) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 7527109350565335220276) (lf 11879653543) (lf 11879653543)) (node (lf 5167947789) (lf 1044959921408114758) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 936831191234314262) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652990688889487364) (lf 1135002772669693998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 9371909871923351961676) (lf 131403384938639) (lf 131403384938639)) (node (lf 729109) (lf 5903624714399380570126) (lf 729109) (lf 729109)) (node (lf 2007267) (lf 7674593220167616217120) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 1008926169741606917) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12752044182) (lf 1022425976460066828) (lf 12752044182) (lf 12752044182)) (node (lf 8523620447) (lf 140747018272782) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904033) (lf 1153018272636338212) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10551960982613844508686) (lf 9371756731943835041836) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 97926681079912863791333380) (lf 124805307662368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 7674638249566820237332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 972886377069330488) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 9298122882434240004148) (lf 11745452171) (lf 11745452171)) (node (lf 14027415695) (lf 639588116927201292) (lf 14027415695) (lf 14027415695)) (node (lf 7584210991) (lf 1153029266813255702) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 1135006071070359604) (lf 11745222795) (lf 11745222795)) (node (lf 11879702673) (lf 9298140915524447191126) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 7231799294908138962958) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 891800691847659552) (lf 2072821) (lf 2072821))) (node (node (lf 10805780631) (lf 1035951068658057312) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 140752723230734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338137) (lf 1153029266276384782) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 1153043561404153892) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 9298122878036193493036) (lf 12013887651) (lf 12013887651)) (node (lf 14430052551) (lf 1022431475628900388) (lf 14430052551) (lf 14430052551)) (node (lf 62129454227529) (lf 8191210134026410508308) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244349) (lf 972891874627551292) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 918828890909671468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 9298239976024551850036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074081079438) (lf 7969714092754625363980) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488510992464) (lf 8560009910810986151962) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 1080966174210916410) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 9298194960918998990938) (lf 12148170915) (lf 12148170915)) (node (lf 15101272265) (lf 6493974567954688507918) (lf 15101272265) (lf 15101272265)) (node (lf 16376463576) (lf 8191210140623480274976) (lf 16376463576) (lf 16376463576))) (node (node (lf 981886983751221386) (lf 1144039658604183652) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564859) (lf 1022401787874983958) (lf 1564859) (lf 1564859)) (node (lf 123709622460577) (lf 675621311992741908) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 96761050234928) (lf 3162391) (lf 3162391))) (node (node (lf 125906229469349) (lf 9298239971626505338924) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973352521) (lf 1130525564072607792) (lf 5973352521) (lf 5973352521)) (node (lf 16175145129) (lf 7305604289999667413014) (lf 16175145129) (lf 16175145129)) (node (lf 3424599) (lf 1153043563551637572) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 8412724199592309817390) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1044959920871243838) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1153011674626949142) (lf 1859755) (lf 1859755))) (node (node (lf 5033271307) (lf 1144008872278605868) (lf 5033271307) (lf 5033271307)) (node (lf 105015240155307) (lf 9371954898024021098554) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 1153025967607234572) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 1153043560733065242) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 9372081023002843512934) (lf 134152566751396) (lf 134152566751396)) (node (lf 1024091) (lf 7674638246268285353998) (lf 1024091) (lf 1024091)) (node (lf 14093884496544902529118) (lf 8560289137286418513952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375858209) (lf 7527055302971760164908) (lf 6375858209) (lf 6375858209)) (node (lf 5033746499) (lf 1022424877887946778) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 1153009475469443092) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 1153043562209460272) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 8855274923874838855732) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 140752723771472) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 855766396733718550) (lf 16175177933) (lf 16175177933))) (node (node (lf 95117487743115) (lf 918833289090400308) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 9371927886321861476428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 7231790287708884205582) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 792721499105919008) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1080983766262743130) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 140752723214348) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523604055) (lf 972855590743670798) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 1044925280483213348) (lf 2105597) (lf 2105597))) (node (node (lf 1319065) (lf 8412553061706957799468) (lf 1319065) (lf 1319065)) (node (lf 918844288368394372) (lf 1022424878290599968) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 882786895388934164) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211577) (lf 140751984590904) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139271) (lf 3473791) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 9298140896832749518900) (lf 1417261) (lf 1417261)) (node (lf 16040845521) (lf 6493920523659648335884) (lf 16040845521) (lf 16040845521)) (node (lf 16175194343) (lf 8560226081394077073430) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 918836587491065914) (lf 2214731791) (lf 2214731791)) (node (lf 16174686381) (lf 9298167937122211463254) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176198) (lf 8191029986742780477454) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980549813) (lf 1044923081459957792) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 1135030260326170720) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 1022407285298987028) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018337) (lf 8191291195521168441358) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 1153018272770555942) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 9298140892434703007788) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 1022424878693253158) (lf 15503777987) (lf 15503777987)) (node (lf 13282160193960214593576) (lf 1153029266679037972) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3293509) (lf 1044957166320730172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384583) (lf 1008900880973791237) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 8043699252721969889338) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 7010501415318493364236) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 1153012774407028762) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 963882479369502796) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 8486529217773582450784) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 7231844330904412749838) (lf 6376087579) (lf 6376087579)) (node (lf 1040507) (lf 7674728328156437577760) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1135033558995271782) (lf 10805747853) (lf 10805747853)) (node (lf 2089151) (lf 124804636540950) (lf 2089151) (lf 2089151)) (node (lf 1153045214564843680) (lf 7969669061156398088212) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490079) (lf 855780690384879664) (lf 3490079) (lf 3490079))) (node (node (lf 8412526037914533249156) (lf 7527082325669036064814) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 15234203704) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 1153006177068728342) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 8560262142076933308496) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 8486529190285791756334) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1022435875822960708) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 792716001816215574) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 918829990421299246) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 9298239979323086733370) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839151171) (lf 8191291194421656813580) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 738678303577374752) (lf 974947) (lf 974947))) (node (node (lf 3556974613) (lf 1008923973201428566) (lf 3556974613) (lf 3556974613)) (node (lf 134152566636692) (lf 1022399588180606988) (lf 134152566636692) (lf 134152566636692)) (node (lf 8389402701) (lf 1153018271159943182) (lf 8389402701) (lf 8389402701)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228079631) (lf 9297942734051098345516) (lf 4228079631) (lf 4228079631)) (node (lf 13624729795) (lf 1130525562596212762) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 7674584206371291693076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359023) (lf 122052099407928) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 8043699249423435006004) (lf 3959791659) (lf 3959791659)) (node (lf 1062963875027697860) (lf 1044959922616074328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 1044917583901851670) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021453) (lf 1008905279020367879) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672361) (lf 9298167931624653324364) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1153002877996924942) (lf 52232641372183) (lf 52232641372183)) (node (lf 1126034062429536434) (lf 7674638256163890004000) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 5972893719) (lf 1135026961925505114) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1022401787338113038) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862871) (lf 7674701296663068655630) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105569) (lf 936838887815741476) (lf 2105569) (lf 2105569))) (node (node (lf 15100813457) (lf 7896125292435443646508) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878649892996) (lf 1022439171941974048) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1071984270166999206) (lf 140747420925972) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3326265) (lf 999903577189630012) (lf 3326265) (lf 3326265)))) (node (node (node (lf 139269) (lf 126452897726469) (lf 139269) (lf 139269)) (node (lf 33538393350157) (lf 8855446060660679245876) (lf 33538393350157) (lf 33538393350157)) (node (lf 13624729743) (lf 675616913677795340) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 8560289131788860375062) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 1008908577555300357) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 9298239994716249522262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999917328870719638) (lf 6493947546356924235790) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798679) (lf 972865486348320800) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959644171) (lf 1144037459110920199) (lf 3959644171) (lf 3959644171)) (node (lf 1423171021246464044) (lf 1022424877485293588) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 1153040261392826382) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 140748628918310) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414891845003001860) (lf 8855446056262632734764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1044959919260631078) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 1153040261795479572) (lf 16175145191) (lf 16175145191)) (node (lf 3227975) (lf 7969930293024530235454) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384581) (lf 1026915279751708679) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907596) (lf 9298077849736501100602) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632368042000) (lf 8191093036038052151308) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057856721) (lf 999883785980280858) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1008918473160097797) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286643) (lf 8855473106447699329120) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610245066955) (lf 8560009904213916385294) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089211) (lf 1153029267484344352) (lf 2089211) (lf 2089211))) (node (node (lf 10738679948) (lf 1135039055815114759) (lf 10738679948) (lf 10738679948)) (node (lf 12819243169) (lf 1022435872735952918) (lf 12819243169) (lf 12819243169)) (node (lf 811075) (lf 5903651739295679725588) (lf 811075) (lf 811075)) (node (lf 3293473) (lf 1153025970023153712) (lf 3293473) (lf 3293473))) (node (node (lf 10846892702916925472774) (lf 7527109347266800336942) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 127558583386168) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 7010483406417541988374) (lf 614443) (lf 614443)) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 7896125293534955274286) (lf 11745435815) (lf 11745435815)) (node (lf 8560262142083443769540) (lf 127558583386172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941707) (lf 8191075027137100775446) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 1080958477495304236) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 8265123232001670463546) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 8191147079233580695564) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314353) (lf 8191210137324945391642) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 1035940071326973957) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 9372081019704308629600) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331803290) (lf 7231862345302922264590) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050675347516) (lf 7969930276531855818784) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128795) (lf 1144046255808168048) (lf 4228128795) (lf 4228128795)) (node (lf 17181425840) (lf 1022405086678351898) (lf 17181425840) (lf 17181425840)) (node (lf 1859747) (lf 720657308266528788) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 7674737344151785357360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 9298239972726016966702) (lf 7046832169) (lf 7046832169)) (node (lf 5436448837) (lf 1022435875957178438) (lf 5436448837) (lf 5436448837)) (node (lf 7584194605) (lf 1153018271696814102) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 1080959577006932014) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 8486466156383682871372) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 1153049057351761932) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 1153011675298037792) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 1135024762902249558) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12752142502) (lf 1022413881831981068) (lf 12752142502) (lf 12752142502)) (node (lf 6510338139) (lf 972855590743638030) (lf 6510338139) (lf 6510338139)) (node (lf 1148555359906676926) (lf 7969786163542802956324) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375858199) (lf 8412526040109193527340) (lf 6375858199) (lf 6375858199)) (node (lf 6778560579) (lf 1022413883174158368) (lf 6778560579) (lf 6778560579)) (node (lf 1892455) (lf 792714902036152340) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 140750239547448) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 9371864822732938641460) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027648652) (lf 5903597691702104670220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1957999) (lf 8560145016600784257046) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 1035926879268028468) (lf 3154255887) (lf 3154255887)) (node (lf 11879702701) (lf 9372026965513663807564) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 675618013189423118) (lf 119311441748119) (lf 119311441748119)) (node (lf 958565) (lf 87964957212704) (lf 958565) (lf 958565))) (node (node (lf 5972959257) (lf 1026943869403299936) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 1022435872199081998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 7305793436785970806798) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 1153029267752779812) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 124805576065060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 999880487445430292) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 972886377069330492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 810742494416699399) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 9371972909123995729972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845455) (lf 6493974566855176880140) (lf 16040845455) (lf 16040845455)) (node (lf 1958063) (lf 7010483408616565243930) (lf 1958063) (lf 1958063))) (node (node (lf 9731956877) (lf 1035930177802911802) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 9298167939321234718810) (lf 3959840803) (lf 3959840803)) (node (lf 15101272279) (lf 8191048001141289992206) (lf 15101272279) (lf 15101272279)) (node (lf 140753864818904) (lf 7305766425083811184672) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 12550627467) (lf 1080989262411497479) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 1044959918052671508) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490641) (lf 5903633724897170210836) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227925) (lf 8560289140584953397286) (lf 3227925) (lf 3227925))) (node (node (lf 125906229436579) (lf 9371972904725949218860) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 1022431476434206768) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 6493947550754970746902) (lf 15638241481) (lf 15638241481)) (node (lf 3293521) (lf 8191291225207982391364) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8855401021365870575662) (lf 15503515811) (lf 15503515811)) (node (lf 1679563) (lf 1022431477373730878) (lf 1679563) (lf 1679563)) (node (lf 1958091) (lf 738672806287671318) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 1135001673023848492) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 8486511182484352008250) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 999876089398919180) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014896) (lf 1153035864151556122) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403111059) (lf 1080976069815566412) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 9372081021903331885156) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510305357) (lf 792711603501269006) (lf 6510305357) (lf 6510305357)) (node (lf 140754468946156) (lf 8191327234213792120864) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 6375612439) (lf 1144052852877934716) (lf 6375612439) (lf 6375612439)) (node (lf 17181311136) (lf 1022413882771505178) (lf 17181311136) (lf 17181311136)) (node (lf 107598678076773038304280612) (lf 7969714097152671875092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 8191291214212866113584) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 8043618184630142189620) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 140754334302278) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 999881586957025302) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797105876965343236) (lf 1144009971790233646) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 8265123241897275113548) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973254165) (lf 6051198666989325418510) (lf 5973254165) (lf 5973254165)) (node (lf 2007251) (lf 8191102054232423186464) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 1008926172358901850) (lf 14429659287) (lf 14429659287)) (node (lf 104465551376534) (lf 1022431474018287628) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825364451415) (lf 855761998687207438) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067249) (lf 855774093315080228) (lf 17249067249) (lf 17249067249))) (node (node (lf 1318945) (lf 7527109346167288709164) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 855771896774901792) (lf 125907571876035) (lf 125907571876035)) (node (lf 108202919607636519910162470) (lf 8191147083631627206676) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3424565) (lf 140751447654456) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 9371909858729212428340) (lf 12550758563) (lf 12550758563)) (node (lf 14966988999) (lf 8190993956846249820172) (lf 14966988999) (lf 14966988999)) (node (lf 8523735143) (lf 8191246163922941165590) (lf 8523735143) (lf 8523735143))) (node (node (lf 783705509597364358) (lf 1135006071204577332) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686383) (lf 9371927891819419615318) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 7305586271203111387150) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007269) (lf 936836688792453152) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 1080987063388209157) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998013082) (lf 140754333843470) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338129) (lf 8560181040999756775438) (lf 6510338129) (lf 6510338129)) (node (lf 3227913) (lf 792724797640802342) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 9371909854331165917228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 1044959919126413348) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227497) (lf 1153025968144105492) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 140751447654460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1106053) (lf 918828887084204039) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 9372026952319524274228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159822) (lf 8191075021639542636556) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312605488510992432) (lf 1153009475872096282) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 1135009369605242938) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 9371981937213971415130) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 720654009463209998) (lf 15101272217) (lf 15101272217)) (node (lf 17181769944) (lf 8560145022098342395936) (lf 17181769944) (lf 17181769944))) (node (node (lf 10805797013) (lf 1080990361923141637) (lf 10805797013) (lf 10805797013)) (node (lf 12819325103) (lf 1022405086409916438) (lf 12819325103) (lf 12819325103)) (node (lf 141302345441441) (lf 7010438369321756573716) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211543) (lf 999895880608186416) (lf 3211543) (lf 3211543))) (node (node (lf 125906229502117) (lf 9372026947921477763116) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094345) (lf 1044959919931719728) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 7674539171474529533974) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227993) (lf 1153040265150922822) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 8855446057362144362542) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 140754334236734) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 8191102048734865047574) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 1144008871808172039) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 9298185936127558189114) (lf 97318524510351) (lf 97318524510351)) (node (lf 712787) (lf 8191237151226128269324) (lf 712787) (lf 712787)) (node (lf 9445818463007429755056) (lf 1153049058291286042) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161240211) (lf 1144026464598868044) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751380) (lf 9372081028500401651824) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389353549) (lf 7969786151448175050766) (lf 8389353549) (lf 8389353549)) (node (lf 14093884496544902529086) (lf 1153043561135718432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127759) (lf 8264925065921484406828) (lf 1812127759) (lf 1812127759)) (node (lf 13356277955) (lf 1022425977399590938) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 6493992585651732906004) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 1153049059767681072) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (node (lf 1044931881915957412) (lf 9297996781644673400884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724033677) (lf 140754334384208) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 936831191234347030) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 981883683739484212) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 8412724216084984234060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 7674512145478718750734) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 792721499374354464) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 1135026961187028997) (lf 1677910037) (lf 1677910037)) (node (lf 171527639466008) (lf 140754333827084) (lf 171527639466008) (lf 171527639466008)) (node (lf 123710025195735) (lf 999877188910546958) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249050865) (lf 140748494667812) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319057) (lf 8855274919476792344620) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 1022425977802244128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 936830091722686484) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 140752387293240) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204807) (lf 3506559) (lf 204807) (lf 204807)) (node (lf 33538124898341) (lf 9371927873127721943092) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966988943) (lf 8191020978444014092300) (lf 14966988943) (lf 14966988943)) (node (lf 17114734831) (lf 1153035863883120662) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 918836587625283642) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 9371954913417183887446) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917878962176150) (lf 8559964868217642598414) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16443547829) (lf 140748226232352) (lf 16443547829) (lf 16443547829))) (node (node (lf 972865490711134356) (lf 1135030259721961479) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 68723570860085) (lf 1022408384810631188) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288977) (lf 8560226076996030562318) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 972868784883171366) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 9371927868729675431980) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1022431475763118118) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 1153030366190682132) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 140752387293244) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 1008900883457245228) (lf 1646727) (lf 1646727)) (node (lf 792728653582860428) (lf 8265060181606887161914) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 7231862344203410636812) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7010555466210603302938) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 963882479503720524) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 8855464099248444571744) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 7674566188674247294990) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 7969876233336327274528) (lf 1007707) (lf 1007707))) (node (node (lf 87971266199692) (lf 1144040758115811430) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325167) (lf 1022424877619511318) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214162190496) (lf 8191029990041315360788) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211553) (lf 999895880608219184) (lf 3211553) (lf 3211553))) (node (node (lf 8412526040113556504708) (lf 8264952088618760306734) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 124807723647032) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 6493974572352735019030) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 1153040265822011472) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 9298185929530488422446) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 1022439174357893188) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 7010555464011580047382) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 981880385338818606) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 9372026955618059157562) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1153035863212032012) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 738678303845810208) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 1008923973335646294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819259559) (lf 1022401787203895308) (lf 12819259559) (lf 12819259559)) (node (lf 1024077) (lf 78069352562702) (lf 1024077) (lf 1024077)) (node (lf 141304358887615) (lf 1153012775078117412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375563279) (lf 6862999537914772619308) (lf 6375563279) (lf 6375563279)) (node (lf 14161600707) (lf 1044959918455324698) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 7969732111551181389844) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 127550328635448) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 8265060178308352278580) (lf 3959808043) (lf 3959808043)) (node (lf 936861435992506508) (lf 140754334449752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484301) (lf 140747555176470) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 1008905281637974068) (lf 13758505101) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 9371954907919625748556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 5682272792713718054926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7969786161343779700768) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 1144034161046044762) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603743) (lf 7969849201842958352398) (lf 17114603743) (lf 17114603743)) (node (lf 17248952545) (lf 999889283538452516) (lf 17248952545) (lf 17248952545))) (node (node (lf 1335331) (lf 8265060173910305767468) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1130525562998865952) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 855765297222090772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 140750239547452) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204805) (lf 131950321729543) (lf 204805) (lf 204805)) (node (lf 33538124849165) (lf 9298167918430513791028) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966939791) (lf 8191029985643268849676) (lf 14966939791) (lf 14966939791)) (node (lf 1958119) (lf 1153043560464629782) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 1008908580038639674) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9372081014206750490710) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 693632411698937870) (lf 1777753) (lf 1777753)) (node (lf 17248985321) (lf 999887084515196960) (lf 17248985321) (lf 17248985321))) (node (node (lf 6107389979) (lf 1144037459715145824) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114732) (lf 1022425976996937748) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 12986944728738332016672) (lf 8560289127390813863950) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162383) (lf 1153025969352065062) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 9298167914032467279916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 140754334040102) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 8560289130689348747284) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 8191291221909447508030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646725) (lf 1026915282100977708) (lf 1646725) (lf 1646725)) (node (lf 1062944631225090188) (lf 8043744288718243676218) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461164236816) (lf 1153011673955860492) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856689) (lf 140747823579162) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 1008918475643289676) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 9298194964217533874272) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610245066907) (lf 1153009475066789902) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 7674737335355692335136) (lf 2056411) (lf 2056411))) (node (node (lf 10335977612) (lf 1135039056553410672) (lf 10335977612) (lf 10335977612)) (node (lf 17248542897) (lf 1022439171270885398) (lf 17248542897) (lf 17248542897)) (node (lf 811043) (lf 1153006176934510612) (lf 811043) (lf 811043)) (node (lf 3178789) (lf 7305793455477668479024) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 8043618181331607306286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 17181925432) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 7231844335302459260950) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3457381) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 8265060175009817395246) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 17181728828) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 8560009908611962896406) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 1080958476085460999) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 8486484160886587736122) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 1153018271025725452) (lf 15101206729) (lf 15101206729)) (node (lf 132506789224625) (lf 8560145018799807512602) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 1035940073541779532) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 9298194966416557129828) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126020317460381850) (lf 1153011674090078222) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 8191291205416773091360) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6375612443) (lf 1144052852273938437) (lf 6375612443) (lf 6375612443)) (node (lf 17181425824) (lf 1130491477735243802) (lf 17181425824) (lf 17181425824)) (node (lf 1876069) (lf 7010483405318030360596) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 8560181059691454447664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9372026949020989390894) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 1022439174492110918) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 82467399073814) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 1080959575597105159) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 8855401037858544992332) (lf 105015105904783) (lf 105015105904783)) (node (lf 981902380672499858) (lf 5534689832924518449166) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 747685502832132128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 1144031962022789206) (lf 1237015) (lf 1237015)) (node (lf 12752142486) (lf 1022421578413490188) (lf 12752142486) (lf 12752142486)) (node (lf 69825498701911) (lf 999877188910514190) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067249) (lf 8191147092427720228900) (lf 17249067249) (lf 17249067249))) (node (node (lf 6375858191) (lf 8486313016404165951532) (lf 6375858191) (lf 6375858191)) (node (lf 6778593349) (lf 124805307629600) (lf 6778593349) (lf 6778593349)) (node (lf 57731273252903) (lf 792714902304587796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 972885277557686328) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 8043744285419708792884) (lf 11745452195) (lf 11745452195)) (node (lf 14027415751) (lf 6051171644292049518604) (lf 14027415751) (lf 14027415751)) (node (lf 7584211047) (lf 1153025968278323222) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 1035926877187244039) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849709) (lf 9372081008709192351820) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 675618013457858574) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 855771894291824672) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 1035951066443415557) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 1022439170734014478) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479638) (lf 8191237152325639897102) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 8412679162496524402732) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 124805576097828) (lf 13490512067) (lf 13490512067)) (node (lf 57731273498697) (lf 140747420958740) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 999907975236206652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 810742499986800684) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 9298194940028278063156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065159878) (lf 720652909951582220) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974385) (lf 7674566195271317061658) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 1080966174076698682) (lf 10805715087) (lf 10805715087)) (node (lf 1482931) (lf 9371954915616207143002) (lf 1482931) (lf 1482931)) (node (lf 14564384969) (lf 8559982882616152113166) (lf 14564384969) (lf 14564384969)) (node (lf 17181868264) (lf 7674701306558673305632) (lf 17181868264) (lf 17181868264))) (node (node (lf 14698111115) (lf 1135032459349426276) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 140752723279892) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 6493929535256949604372) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277077) (lf 1153043561538371622) (lf 3277077) (lf 3277077))) (node (node (lf 99517413531813) (lf 9298194935630231552044) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 1022435874480783408) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 693636809745448982) (lf 15638241449) (lf 15638241449)) (node (lf 3342673) (lf 1153035866970128452) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 8265123225404600696878) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 1022439173955239998) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7010501420816051503126) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 1135001672419213319) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 8855446063959214129210) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353741) (lf 140746884087820) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 8191327230915257237530) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013723795) (lf 1135019265209892940) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9298240003512342544486) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402715) (lf 792711603769704462) (lf 8389402715) (lf 8389402715)) (node (lf 139105000128748) (lf 8560262115688654241824) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4228128783) (lf 6641611587432091074604) (lf 4228128783) (lf 4228128783)) (node (lf 1597507) (lf 1022421579353014298) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 8191075026037589147668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 1153035865627951152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 8264979113515059462196) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 1022435876628267088) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 1044917583901818902) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 837768495663366196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 8855419052257054507084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 565269) (lf 666610814203101198) (lf 565269) (lf 565269)) (node (lf 2007219) (lf 8560036935707285307424) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1035947767908483077) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 1022439170599796748) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6376087639) (lf 882783596854083598) (lf 6376087639) (lf 6376087639)) (node (lf 17249067233) (lf 936838887815708708) (lf 17249067233) (lf 17249067233))) (node (node (lf 6509830161) (lf 8043618180232095678508) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311491) (lf 1022421579755667488) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1153018271562596372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 999917870841004088) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 8265123228703135580212) (lf 12550758539) (lf 12550758539)) (node (lf 16040730823) (lf 1152999579327774732) (lf 16040730823) (lf 16040730823)) (node (lf 7449927727) (lf 1153030366324899862) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 1144013270325116980) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 8412724221582542372950) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 7674521152677973508110) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 972865486348288032) (lf 2007221) (lf 2007221))) (node (node (lf 10805780629) (lf 1080987064931844192) (lf 10805780629) (lf 10805780629)) (node (lf 1126002723126591642) (lf 1022399588717477908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338081) (lf 1153030365788028942) (lf 6510338081) (lf 6510338081)) (node (lf 3260681) (lf 8191147093527231856678) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 8265123224305089069100) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 140754334023716) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 7305793440084505690132) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 999917870841004092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 981879285692973100) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 9372080995515052818484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065127054) (lf 1153009474932572172) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312605488510795824) (lf 1153011674895384602) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1135009369739460666) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 9298239996915272777818) (lf 1532083) (lf 1532083)) (node (lf 1008925627905540248) (lf 720654009731645454) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056315) (lf 1153025968949411872) (lf 2056315) (lf 2056315))) (node (node (lf 10805797005) (lf 1135033558256893957) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 1022408384944848918) (lf 17114325179) (lf 17114325179)) (node (lf 141302345375905) (lf 7231799298206673846292) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227927) (lf 1044931877552980016) (lf 3227927) (lf 3227927))) (node (node (lf 6641602578041397330052) (lf 9372080991117006307372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 140749300326448) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 8191048005539336503318) (lf 909421) (lf 909421)) (node (lf 3277145) (lf 1153043563685855302) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 9298167915131978907694) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 1022425980218163268) (lf 1794251) (lf 1794251)) (node (lf 2056363) (lf 1153012774138593302) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 810743599364210734) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 9371972912422530613306) (lf 105015240155303) (lf 105015240155303)) (node (lf 745555) (lf 1153029266142167052) (lf 745555) (lf 745555)) (node (lf 974965) (lf 6125057710773940551712) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 981902375437156438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1022395190134030348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794701) (lf 8191147080333092323342) (lf 794701) (lf 794701)) (node (lf 14093884496544902398014) (lf 1153049058693939232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228079639) (lf 8412499018511429255212) (lf 4228079639) (lf 4228079639)) (node (lf 13624713411) (lf 1022431474957811738) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 7010501419716539875348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 104457765879864) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 9371783757939645825076) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1022439175700070488) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 972859988790181910) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 1008905279020367877) (lf 13758472331) (lf 13758472331)) (node (lf 1450033) (lf 8486511192379956658252) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8191020979543525720078) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7010555469509138186272) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1135026961791287386) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 1022398488803180558) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101321435) (lf 1044913185855340558) (lf 15101321435) (lf 15101321435)) (node (lf 17249050849) (lf 855774093315112996) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843361) (lf 9297996777246626889772) (lf 1843361) (lf 1843361)) (node (lf 1026930679425286276) (lf 1022431475360464928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 972858889278521364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 140753058463800) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335879) (lf 3539327) (lf 335879) (lf 335879)) (node (lf 33538393350181) (lf 8412724202890844700724) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040730767) (lf 1153002877862707212) (lf 16040730767) (lf 16040730767)) (node (lf 1974511) (lf 8191327228716233981974) (lf 1974511) (lf 1974511))) (node (node (lf 5435957263) (lf 981886982274367546) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 8486529212276024311894) (lf 16174686377) (lf 16174686377)) (node (lf 972895731106496662) (lf 1153003977508569102) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800679) (lf 855771894291857440) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1135030260460388448) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 124804502323220) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 1153035863346249742) (lf 6510288929) (lf 6510288929)) (node (lf 3244301) (lf 1044926379994841126) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 8412724198492798189612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503909063) (lf 1022435873809694758) (lf 15503909063) (lf 15503909063)) (node (lf 15638257893) (lf 1153035863748902932) (lf 15638257893) (lf 15638257893)) (node (lf 3162439) (lf 140753058463804) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 1008900883591462956) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 8412634134196832010298) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 7674584201973245181964) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 8191147086930162090010) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 981896877879017548) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 9298185957018279116896) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 7969714093854136991758) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 8191237162221244547104) (lf 1007675) (lf 1007675))) (node (node (lf 87971266199692) (lf 1135039055815114757) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325179) (lf 1022425977131155478) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 8559964871516177481748) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 140749300006960) (lf 3244321) (lf 3244321))) (node (node (lf 8412526040113757855876) (lf 9297969756748374245422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012103) (lf 124809468690488) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 720658407509721110) (lf 811083) (lf 811083)) (node (lf 3539291) (lf 1153043564893814872) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 8855473078959908634670) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1044959921273897028) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 7674638250666331865110) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 1008901983103090734) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 9372080998813587701818) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 8191327223218675843084) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7010501426313609642016) (lf 974899) (lf 974899))) (node (node (lf 10268876947) (lf 1035945570965700694) (lf 10268876947) (lf 10268876947)) (node (lf 12819259543) (lf 1022405085738827788) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 855761998687174670) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 792723698129174564) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375858203) (lf 7527082324569524437036) (lf 6375858203) (lf 6375858203)) (node (lf 14161633475) (lf 140754333941786) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 8191093040436098662420) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 17180360760) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 8412634130898297126964) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 1044959923018727518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 7674701301061115166742) (lf 16980484269) (lf 16980484269))) (node (node (lf 13758734477) (lf 1026919680013271092) (lf 13758734477) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 9298185946023162839116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103366625961301253300994070) (lf 5903633721598635327502) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566565) (lf 8191147090228696973344) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1144034161180262490) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 1022413881966198798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070935) (lf 8191210130727875624974) (lf 14967070935) (lf 14967070935)) (node (lf 3162371) (lf 140748494700580) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 8855355984270085161004) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1044959918857977888) (lf 56630687899719) (lf 56630687899719)) (node (lf 1044962122311188646) (lf 882786895388966932) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391803) (lf 972885277557686332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335877) (lf 138547391594503) (lf 335877) (lf 335877)) (node (lf 90673421238059478307651620) (lf 9371954894725486215220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845511) (lf 1153003977374351372) (lf 16040845511) (lf 16040845511)) (node (lf 16040911023) (lf 1153049058022850582) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 1008908580172857402) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8412724223781565628506) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 7010456380421731205134) (lf 6510288983) (lf 6510288983)) (node (lf 17248985305) (lf 1044923081459990560) (lf 17248985305) (lf 17248985305))) (node (node (lf 50031738707979) (lf 1035953265466703877) (lf 50031738707979) (lf 50031738707979)) (node (lf 1423205656064065580) (lf 1022431474555158548) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 123710025179345) (lf 1153043559927758862) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 7969876236634862157862) (lf 3211535) (lf 3211535))) (node (node (lf 125905424130211) (lf 9371954890327439704108) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416071) (lf 124806381404208) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 1153043560330412052) (lf 15638257865) (lf 15638257865)) (node (lf 3342663) (lf 8191327250706466537534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 1035922479140667397) (lf 1253521) (lf 1253521)) (node (lf 1062946280693858444) (lf 8265105217603160948794) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432137) (lf 1153012773467504652) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347121) (lf 999883785980313626) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3422724115) (lf 1008918475777507404) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 9371981940512506298464) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245001371) (lf 6493992582353198022670) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056379) (lf 8191246169420499304480) (lf 2056379) (lf 2056379))) (node (node (lf 10738630796) (lf 1144046255204073477) (lf 10738630796) (lf 10738630796)) (node (lf 17248542881) (lf 1130525562327777302) (lf 17248542881) (lf 17248542881)) (node (lf 1876195) (lf 6051252713483388846100) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 7969876242132420296752) (lf 3195173) (lf 3195173))) (node (node (lf 10847144904496058220550) (lf 8264979110216524578862) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 124807723647036) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 7305631311597431685142) (lf 1958125) (lf 1958125)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p28927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123401c803f21ce176c2e188c30dfa1bec37786150c161bfc348843f0bfa1bf428e851311ed17f615b8577126e26244768971121e1b5c32682d3059a18a4204888d115208ec1b285fd103a206c41c8843101a1e742d4828d077a42122d4c64d0b511d3641b874d00d512363548a3121ce17ac305848d0d22230c87290ff0bb6161c3598c35178603848818bfd02860b6404584e9029a05445c18b69008600cc6118c2d07be0c5416981f7179e087c8365105900a20e44224c2396d200cc07083d900560e5461183e5059a2e0c0218bfd028608445ee821920d9440e35486e8a2030a5c10850ffa1d61ba23b5c83b0ed54116276808a9063210c41886a6891b230c8738a310d5212343744763907a1d8a3aac51515790b0e3aa9045058543f61aa89b0937326ac1aa89b8a1f743b43a550f78eee06c2246c48d0bd6161c24183bb184643dc0458151095e2da287cc51d155943de026804b0d660ca287ad0f50a16144455d50f595ca145c55850f395ca14b456950f18d8e20ce41c88330d4d1fb641b87ec8ebb20ec3ae50ef8dae1934236846b0a3e0ef438d90950b51439630a860b21c943b641e8754a1d7054c079808aa1cb0124027846aa1c30d5c1aa886291871aa446185e30dcd28c630586a90bd21a2c1ff86e491c703d404548c394621aa437385eb0bd22ff460488e311860d4c1aa830113c643ac5b448e38c161bfc47188e121c2439404548c38d66185c30586a911860c5401d90ed12d2022c86e90e4a1db0d5c01d90eb10fa022c86e81b5071943ae30b82d3071a43a60b9827a9187230c53188bf06ae022c86e89a5017609ea518c6b30dfe1aa487385e318121ba45fe815302a20c545b4830114c628c41c6835705a62692873c6a90dcd43962468690a1c7250c4a2808aa1c3238c47090dc8f0320dc3c050df81d6022a86ec2d905ae022a86dc23b06ae0d023fbc3410fee13e286cc21d03ad435e86185070c361294251824521ab090401642f785ee0bd484c47f78f8e1f3c3fb47eb90721faa869c0f7011543463e787c6901f20ac407484b90961ef438ac6f30e2a1a7c19e50cf86ce0cf2866c6d90a661c4a865d033107d432633682b70561431e0b490b2a18b1b5c3268712a187184435a8506a183105c30d50bf8cca186a384c6ff0693092417783488c6318c439a8708a17b103421d50bb87fa022a84dc6ff1ff60d3c7fe82f505ee426a3a7c74f00d53fee37f8619049a093c7fd50b98eee1ed641b87b48f731fe43dc50b78c921c4a85ac6590d21207e40f85fc90831bfc28186b906a11d0e3a188408e8f1d1c41f8704a1671bfc124836d069942c6124861aa15b190485650af848642b605f827a8e331bcc38c50ab87ae3fe23fec36b0dfe0bbc1a547458e8a1ff2835c06b20d60cda260c4df098142a620c84150059429e84190a58de61b5c32687148b5f15e42d750a38b0219741eb85c0a14308b4114859ca13f16042c2821090331d1c40c85fc8feb1d143fa509d90861fca84dc41d083600b284cc413081e00b21a4c36d0691425e2e285aaa12b420442850938b06161401650918c7a1c32847cfff10451e6e312907f0cda1e6c4268822a11b1904825508b8c9242263798714a10f18e430d5085818611aa841d075109541e61779078a10320e4406507f84720ae4145507d8c1e182c1a45003a00617f283dc71b20e20a2a83cc60f0c160dac1a45077817e09f225ec49509791c4e3798712a0eb213441f479f90561e7a839c6f3047a0d94147871b20e31e7c4158852a0df0414092506d866a01ac835c7b70e9f20843a7506985e61aec08883268b6701342d9829b0421419e01f809b0862030218dc03d045207040f9431186221abc18d5065893a140a084c10b02121aea831c06300be0244055506185d20d2282fc2e7064d417682e8eb3044e3b0282ec223044a3b4a253c11509fa129a82dd05b1e1e0fb4782505b87de0fac78450598b0216dc30d5057838207c282ac04d047e090410850539dca0f8c7765051845608a413b4f018c7218cc2f64ef19de23c041ee8ef89de30f8c1f48ef085470a8c1a381c704a1413e22c904d07b211341ca843aa09b0fc41f9843aa0971bfc121861aa0931974757c40d0c353a5e74b8eaf042a3a8a74bc21b04423a5a823c223065d00060058001043e075a822c83d0f45410e02783f701151dfe41e877e8faf20ec3eb43758df6198c1ba8722a0831be431b86d10e1140fe37c86cb0e1540f6200808aa07720cc41c87c0a03b1bf429b901ca07301fc2775037892a137c25e50358cca11c2819c84d0f79401e37f9006a0631bcc1b28651047a1c6480c8340a02315dc363862b202140be2bf859aa05b1bf42088506a05705741a247fb9ffe1fea814c519204f2c3c812c6cb0df21ccc3855023875e00b2810c1e70115407e37e849d0a7e407620b8500a0371bf424e853f082e142280ac6c30c5a0d64382500f8de6406a3dfc6f3202a1d1c41f900f0f7e1d0c427901b8e2e1c6434b85ef0e09403e19f8699201d4066427901790861efa80ac6f30f7a212c19f869f0e2d404e16f833ca02307542c7500f868217c4382500d8492402e17790098dfe0d22803c243069940162fe884f2007210c40d5001872a0fc436683b69fff21344254ffd8a0e1ae41a74ffb8a0e128c252802c9ff3160432f820f0b81) (ReplayFast.packedGroup 6 0x1f9a3efc7cd0fbd1f263fc88148f531fe43d4478f8ff21e3a3c2c7f90f09102e41e840a8f1320f43e440a1907602823a9c83b0f111a9e41a86a68ea320bc353440b8fc2102a035c75300d51d2e3a8806a8e931d2c03547418e9201aa008c74100211f1e3e387cf10ae1c6a3f9c6470af2425a19fc53106ce057419f86a50de60d042fd869f0bea1c6c42788430fe613e219ec6f706790d1637b8344867f1bdc19f43438dee0d0a38dc6f30e3513e637a84f88b1b15dc2c6458f8aee163a472c58311c9195637d86548bfb120c2fe43498c660d2237cc641215d123637c848c8c631be431845b3845616ca850c57f214141be01d906ea1231be484850658dfa4192830c6ff20c1415e11490568547028c1514211809a08421ecc04f07b11c8e37d87228e431bec39047258df61c920f8c03d03e1141637e85048a071bf428143518dfe0d42284c6fd0a11140637e85008a0f1bf4283470b8df21c2a0e6c58503990e862c183a08b8316042e04131809604c2066c0490199030601c80c0824b00ec092459d8afe16722d0c57f0b4116fe2c085be8b7b16042de45bb8b0216ea2dcc5810b7107be01e81ee83ef00f40fb41f3807a07ca0fac03d03e90ed601f83b4876700fc1d943b9807e0ee21dbc03f076d0eee01f83ba86971bfc1a5434d8dfe0d321a7c6ff069d4496398903ea02b1bc480a459f8afe167a2d1c57f0b451c3e37c870e8e1b1be438647078df21c1a872c6f121c9007601e801c8b3718bc2cd50c38dfa430a84fc04d213d448e3948374a00300fc800473f84b6095c63e464f86d214cc32740a18e7e004204fc0cd013e028430d512180d604743b1874aa23f39cc75881831a1544766b081831d29446e1ec8583073a1aea88cc613049e093435d84a1893e1284016511182fe05e404b80c08b5719342d5510d8c56075412f50e78a5614c457250e58dea1bcc57850cf809e1362327c64f0dae1c6a13cc5850c2607cc13c50a78aee15e458350758dae1b6456c5045825a0ca21c4c12d071123961fa83fb0741220627590448e8f053437445fd8cae1034236438989d2136200ec073003a07ca1a4c65709061a42036c48d007a00ec1c4806d069217f418891108bfb00ec01e83110bf91c163e387cf21c91bbe37887468bfb1c14246806d059a19642fe85db0692170c1ba8389007e166c1b8838b036e1bbc44088e106ce25aa440c88106ce231628c895891031afc2bb862d115e239447888dd03aa14ac2c690c51ffe2002377c62d0dde238445f896112d608ec36190748ddf18b437886bf110208ec37788cf118a41d6326880a8ddf08ec0ea82df0dde433a440c03d223222ba382c48d00da17f42ed834921ce0e2401f859b110221e431388630d860dd444988690de21c141b390a680db00ec01e8311091a0e24036803f0b36444483a8655221a225c45f88af119e189c35f910f847a445a886c48d20ea19541c4806d222200fc2cd86c3221e18b488688a111c225ac11c911786ca445a886c48d071201b48889075221e075432a911b113222b41b3910ca237123432a911b06c60da4478511b807a44660ea8f40a21f00e401e911b00da443c1b19118a0eb0e24036911120e9446e87f8860a23300e401e90ff10d1444601c803d21fe4384457835910d141d61b0806d007e166c888862d20ea225c45f88af04721afc1b988cf222f1944405c6f11015445609f906ca22714744695111807200f488890ff10c544461b0910f80da00e401e90ff0d861bc401f859b10c221a443c8f190c4e1d1a881c6ad098a1ba2036c06d00f6005c03e80792205443601e8f40a2171afc313857710021eac2c784af0615442635f8627220f1bc4382510385de0dac40e8327213e08442ed86530d161bb42dc84cb091213ba867c57710021e4c2c6825f0b860adc34647af8f5e1e5e4158796a0eb00ec01e90139e7e371c1828f9e9e3308f48094c23856e0a2a425c1d51e7d203632b84890d21202e382907510951ef629687128e8f1d1c3de4389901a176c4b885c3007e166c4b3803b007a0e2432c90e7111a0b341ba8989184640ec32686d70de618ac2bb86c70b1a200442687bd10160dc42d581f9056208dc12488ed05be0d4c8674c23807600f40ea903a87130e246118c35a1f6232a611c8a900f601b440685db002e084461a85c3007e166c4b385770d8e3c6419282dd05de23b437b823d1846223431583530b1a200442687bd06c60cf278cc8a900ee00e4009806d007a0dec1b588ed04fe033444683531e323c841428d00a1ff0b4c13f50e590ae42921c4d0e5059a0dc41c450fb807600f41884807900e20ac3d750e7807200f4163823f04f1439601d803d115230d481d803f0b36259c40685c3071a1b1c2bb82b705a6223431582390b1a201441c879504be0d4c1c3836b11d9421640288390f2930d601d803d186a40ee18888ca986b00fc2cd896703aa2234611c2d3007a00e413f48fd87d623f25e7d03b0d4d28c60ea8bc691fb43ec03548c380d643ec058481d86d60c9240dc3a91e89195632a8722901b00fc2cd8967007a195c346868b0906243c1d48f45007e166c4b386e70d9e232c0ea82d311191bbe42687bd067917f632c82cd0d19166e2bf86cd0bc6166a246c48d0bfa120c37e86ef0a3a144449b479d9056201a377c90f11ee143c24488fc8bfb)) (q (ReplayFast.packedGroup 6 0x10ec221902f01e2179c2f2808aa43709fc13d81e1048a00b290cc5c50b15485e3618355220d48568478712a42705a4908c49d2059459631d9164a41740a457d5209a416053409884c5063e4822906d20d0a1614644e9520f8bd601b4045520d939e144c4ee520b821e0444904c6e10d75481e82483d8a40b044408786baa2eb10343329174a4071d5c3e783c0a403197c15851dd829a47728ffc5c10bd911162228605087947f608e91fb865e47e63dc876883fb169c0fe4eaf876e0ecc31c8eaea3ef1d4c0fd8281019947d63038619088119d620084910cf619d430d446f87ee16d47808eae88d311a423751f3808e010c72642bf8e961ea415f475f8ebe1df28f8c0f7092147be8e48490a3db17fc3068440a2eb19048ba51eb87c61d328f4c2e70649478632f820f0b754736369870ea39310bc21b861a840b01340a482050115414e20684409dc70134025832a8ebf1d4c0fe40af81ca46ea034c0af1dd201a41ed875f1dda414c1f683e91dce3b8c1ca83b323c247248e651e78b2e0eda089c1130d7547260578ee9098e132c8e48eeaa3cb1aec0e2c1c503e50c3e118802702120c3c8f1c59503e5478624084eea3bf047400480aaa3bb132c09851db8c724766366859ca3af0c8435d51c78f023aa63ab80aa8ebf02bc8e38ee8815f0f84772804f07ce3b8c1f58ee707de3bb4034806508a233c48eb841f086a121463490bb011e08b411882331d523a7c75b828504b2472c3af80aea3af0f8477283e71dc60f6c8eac395076501a60348ee907d63b9c1f08ee5089a11447758cf1239201a477481490956361a8e6c45119e101a603483db02a23b1c6c384e9239a3b9c1ef83e507da3b947718eed11860f4c2da85a51d520edc2c385971d3e0c140df81db23a707fc8e8c7530ef947360a68dfb238e47328e7c3951186175c1db51cda0a611348e6475fa1da1d7a8e6c4511dd6068c67851cb811e031a8e4c1a31bf5471e3718eee8e2b3ffc8198714a38b1adc19451c3a112470680c833ca37f08bc0f950bb807e42ea8dec597077546ee04a80c0a373103489d51b7842e07fa8dac5190a262b828d9cbcf105146c6882858a8d3f1a7c19e4ebb81aa034c75d51af81c2035c67551ad806600dc01a8d989877085c10047e58f921f925ebcc2517ae169c61d51ab8c5a1b0488345a98dae429484a85a8a35308f414648c387e2230a8d3c1bf03ad469613681f0a3471b441db843a85c3170c37641d185c2074418551a18cba467e10685c08edb04743b1876ca33b194438d519b832a33c2196c20f0659466608681309073194441c519785de0dac80451958cba0f5c2dc519383aa1b1c2c6519186d21c5a8c7c2e72201462e1b4918aa31b0d54414518b8ca21c628c4c2e721dd461e36e85b8a30b0dac1c351838d961ba28c0c2f1042145fe1b1823d105545f61738312a2f71ca48b95179847e09ea8bbc6d50d7545d611f861aa2e70dcc8ad517182ba0d0a1bbc72906ed41f60ea830886ef0ddc177907ca2df189c31689e0a2031b54880513d8cba44f28b6c63922d71b548175169812a00b250fc651143d41861b69060a2cf1b3c374516583da16728b1c24f069945862e185baa0c30924830515f817e190411f82c504f5457615b86f8a2b7198439144c1892a13028acc61904f541f683e8722a2af1984392515580fe124272bc2e90629356672b81891ab1454e2b785691e19454631d85a2a29f18e41db514d882244ea8a5c23b05be0d0a8a4c63f0e1d451e1219008a28b18f4387514383c209da8a0c4110a0144fe2408572a27b0f5c23350ff86da43fa89dc641017e110289cc6c9106544de80c8716a26b420c88351338cbe16e2898c1c503dd426e0b4909aa25f027c235512d9e223c0c25c8e08a25718e41d8902ea2531bcc1b382df0e36449e418884e9ffb027406646298c523ff2880c1ed062543fe1249008a1df1b3c18a50db82561dac3a050d985960b2404550d785be0d12857c4170a01425e31e87068e43198429e8720a0ff33f40c58cd68a8b1514426507b844641b283bc22f03ed41ce11985eca09f0b44167808a8a6b14d4815c49d0a013ff61d4858a9e3308f41a246a98afe40bc2cf86a90daa08bc30d826703dd11a6306846891870e541ec484d8cc21c82421c6f321dd20f601888c290771bf486b47f78dee1fda41cc6f320f5027e024809e84f315fc13c479b85721e6a41bc65120e520d6027904e905f1bfc7fe482b8dee40aa327c6f30c9d16ae2bc85aa90531bdc78c45a98af216a2410c63521fd207e0269100903b0bbc40e48178dee436a40ac03521b1200e325907e8fff190483b44a78986129a2d6c5790b590d0637b83408b1715dc2c5411d806604720ecc03503b1076e01a81da83af00d40eb43ab806e0eaa057c031015d02ae01880aa815b00c405640b1806202c2095c0430255031e02080c683fb01140fe41ff808a07fa0fdc04503f5077601a81dc8403011410043c3808e0f0a1e2c04707890f0602383c08e2f1bcc38b47e39086200a3a8c84d0ea11e36410878c8f0720843c1475990421d623d3c8210f4d1f6e41087e28edf20dc3b74765906e1d923e7c8370fb51e663e787988fd31ffc3f447738ffe1dca402c82b103d1fe641588288f5b20e43d647d5907220123e6c7cd0fa91fc63e688168fcf1f343f847e18f9a) (ReplayFast.packedGroup 6 0x2d2a995c3fb24d91236301848ca0af00f482b50058af240148524d278312063469342ed85da4caa86ac0bf0afe104441d84430c36058c0b383af21a94da636a81ed0ffe491c1228241005a0bb40908318a6cf104428253658bde17c48e145e38bc61ce49b1c6cd0dcd4d8632f85bca6bf0ed401280c0a6bb08bc0f7535b87664bf41db53598972040c09553578cca3ff29aac04302761d328b5c1ef22d607c29a9c1bf03b14d4633e826f05b54d3e026820d0059136627284d8a69b199423551bd87fa46f29a5c59703e54d260a3874ca68f415c92586d522554d160748ffca687183c30c8470a68343b497f533f83e200ac8f3533d8bfe183c13b533b8f4e1de299cc15301ea42ea99bc4330b220eea982c0f1260940f6119903ca66b0294051861aa667111c30d533181ee08cc34382daa65f03d4248532d9c720644663532b85d600b2994c02b03e14c9e32b840d0c66186a471c14b11c54c960b2816121254c8e319840d0bfa4c8695e80e9013d440e35686e88567136488184d2855f0acc30782aea63f175c8f0524f8c6e493a98ec8570e31451e177836b228d4c660a5931902621294280514fa29e110221ec43d088218e45a5531b85de0dac19352198c3e48623fdd0b70ff6157298cc14b254e46642834541893a150428053178ee6215298ac6af064d4c4e3109216a623194c2dc530f8d5a1baa986d2a70d754c2e26881308fdf1d3c3f784e2a61311a446192e5081a19742365307872a3aba982c43501814c0e21a83b2822b026c1ec4113822a044a980c42925ff023c06880aca5fb18e42ce52fb84d6186a97cc1bf03f54bde01b83e50e9d4bd600d801502a20ffc04552f387ea022a978c75b25df1f8423d52058dbe4812976c3f502a6131c2b184eea5d70c1419b427f88064baa13ac2750c0e09fa975c15301d94ba617986baa5cf0ff41db517785ce45da972c39507e20eca971c3fb09dd4b8606e842701594b7e21480aca5bb024405652db87be0f0296cc5e30c5e1a3296bd20502611c9e18f86ba8cab1c9c32a52d5820a04c2969c231208547ae02391eaa5a3005400d808a8027004c00c808aa59f0f7c23d51dfa1da477a933c301066a47f43d9800924cd4b361cb83b48917122c440409b8cba16ea04cc0990136186a965c4c925854b261ff814d099213ba963c5970769479e1fe91e6a49708a492552c58722169c1e142d58c6a0b52961c14d233103b601c80ed011546ee21b91baa583112c22b861aa57f0ffc2b48490a50b11a4206846723da43e63329284a1eb4afc87a851921f14afe28990f488b7116c231861aa57b0a54150861aa57703c4217809b01814ae607e830502394ade10c832ea56b165418d52b3829a132409852b1808a0f8c2d3874b0f1e07fa957c08501124ab61db802902494aae0158027076e021c09252a9805607ca953c4cd022204c281cc08320714a960db83730a8e4a8e20b8506a543084401180cca53f08540df81daa07b03dc81e529d813a424a94dc3a9183d4a5e3099296a4f7012c02691c4978b49ec5e28bf3060e2d5a94cc0d316854a5e13e927f04f54a5631f92938d561c3a948c301027e0472947c77f251b1ecc197528b86fa48d2944c307234d4a1e0729285812a0332941c03d007209f293ec6130d6e15fc2c286ab04f609dc92a927ca5030244055527f8afe16148df527d862a07ca93dd27b16b20bfc5a9527b86020c145e3527981b2038459651df8ec6477a15fc669057d49a61fa9268a4ef0a145a45275a0661eaa939c589176549c635a84d7089a1352932d27124ca2ee2938c5590aae30ba937c57f0b0a08c40f942d585aa1a42936c57f0b060eda13cc077010203c407b8278a4d71f243a552698b02160c26383d8857f0a1415f5267a1da02aa932c555176d495601d9254a4c71714930cbcd16ca0c145fd525f87f20eda92ec3f901e210d4248525b86ca1c14414525986360ac2613cc27186e12e45be52578456084292ac107012e424a929c57f0b02494604380850bd9493e368870ea2cb059c0b1802ca2371b548b24a7f8a5a148c53f4a7d94fa149c542432180860c8466b48c18636492c31d902e86430c8436780451a1634ac19080471a9e493465d911b1ab6400436686e11a960c6c4608d60a237493465d84ad1a960c8402390011a9d2d2e1ca83b69183341c182858911810c860228d0b008e353c5a68b4b09960fd402583210dce16d488d4b4b808a342c0238d4f169a2d2c92784cf23ad493e0228d0b008e353c37280451a16011c6a78b4d1696493c19190690261493e04383d9073a475a372c5b50dc949360a4906ea49707040f7500985de0c9a17ac2f5049a4022924c5a3046240ba923c639075e168a922c64104f9461e8c386ba9e7b323479e82591ee9490e0738ffca4831a0433c861aa47f126427c468b85a61a322edc6530bb61a2a91ed1350e251a5686e86938d2a17fc349523b8d9618c291cc1a119dd48de0a581309ff71ae427e8ffb06a11ef636c87bca1ef1d3487b50498b02412291ac21106491e8e06d82bd015643b43d146a7900a1a9a919c4e50dd148c611881f6a45f0ff41dd4f4389563d0a916c5d70dd548ae17386baa4531924311922788ea19aa912c23b0679488e2e182b70cd942f624090bca44307b431d82768fc71f8c412521f85da048418a521d8c72))) (q (q (ReplayFast.packedGroup 6 0x6dc1c6480d820e4e822eec2d30bb9194e32985bc8bbb18d440643cf8bba194c1e785b8a90f02dc2098440a90318e484c9481005952160b493f2a9070e9c87b5481875e10ea9b2d365226951fe11c82b904c14c8e32b9322a8fb406c56a5471803651c2a3dc125010a07caa3cc63f0e1951de28e8aa2a89b513486a547584824d2aa39c9b1202a28ba9cfd39f0b8151c60388124a8df01fc16d546d87a20e82a35c03f0072110aa34c411228a1ab4280420b848e082aa33c23b06ae510c865833c8f7b19243de5465859a0d22a31c3631051518682b8328a10b4214886480783aa464c403830aa8bf2d2c21d545d85be08ec0ea834324eb49d4185545b86ce489285ac2cd216917e62fc884f0e35470e1b28651047a470a353c6f30af219343535459a0662002a2bc1911a59515616682aea8a7183c13d545184120c92a27c3af074114260b3841d0a11513630790ac8b5f19342d7544b8326431288bc357047618b488b5449858a0e0aa23c1690ff915062088540a88b49340ba544386ae46aa900c23f058a4802a20d03322e150fe0bc817f012e05aa9cbd3972832022aa1ec36326d550ee079943984560b6aa1bc6ab0afe415c189465586e619529f1c2f127c550d60758ffca867432c40b4319807a00ec18c50058c9a401275bceb71c3a06246884ac98a662b222fcc6f7202e17e29f8d0c327e2141aa18cd3903223b829b8cfd11f8612b46e346598cb24dc2a17c0bf02f54c8e9918348a85b356c0c48e58a857150c42654299faa34e40d18e3c8bf317e44185427882240b486193f1894612949f8861aa84b18cc2419052a847120ca10c40d087d507e1fc83ba9f1715647c54d0d83123432a0ed3d70885506e17381230629506601f803d0b45505e53a850b14e5505620884408fdf0fbc3f754138afe421aa08c65d0b71503e17686baa81b12549ee45f98bf21a8c19e4505882e14129c7c6691fc1082e105938ea8171b3c3755409807200ec0bb5307a60e119a924c6cd2491501e1f6874ca80b199423649e993ca17144f454038d5e1baaa00c04d009e17029ffc1c104214ff631d859ea7f718e481753f981fa04729fbc6390b3d4fd62e186eaa7bb15e49ee538b85e24e2a9f9c4170a6e14129f8c24b048e00b29f7d05723d14fb620e841b05da00b40f08312a7d71b3c8be53e9817e47d485653e7893a1aea9f2c02b075e49229f1c2f300594dee33284170a6e4e1c123937a8b7f07e42df50c18cca43029f0c3b708894f7e1078324a7bb1b6c41951618f3e1fe4145866d03f245829bec2eb26f94f6e0838124a7770fec1d94db3a77636ca8abc53d22ad4f667898cfb0346381a9bec24126f94f5e302861904f94f56123820b03994f4e22283f108794f4601e803904e94f3e0b5810702fd0de633183790e494f3605e80b701991086210866ea7970e641fe83b2a793188c30f8abea78f120482953c5805205aa9e1c11302d54f0607780c0a77f3afc73081991be937f667981a31bf9380e70181a319ed4ef66778df903463b729ddc4ab095e3e9a996d32d031a062469a53b99a4e4ee26d9cdb3095236da9dcced11bee068c6764d279a4e38b40c88cc4a76f02fc0bf53b59aca363c0d18caaa76731b462281a318b14ec60c88cc2a04707e4401434d84920d3236ac6d520454ebe2578dc8886310c421c861aa75b1fe433747518ea220029d5c3fb076d4ea6325866c8b77175c2dd53a782fe03bc88850238c7240bc811859ca74b0e5c1d952efa5de01aa9d1c59d0b420fc41ca863907654e860a88124a73f013c1ea802ca73b1714589512f8c1e184c30c912ea73705340985201841e48029bdd37b0a014e6632f820b039a48c42dd4841908218642825397a49202241fe9396a1434284108539783de1672811c1e5204549262d1924903dd4e5616993938c6a1a42649cf4104ba324a8a1c24122854e463ce87f90b1a095c336538f8cbe0ac491185baa71b170c336538b848e08240e653898c4e1afc2c65387a70645942818505094a10740165385841a07329c1c4a3083614029c0c411017e4dfe3208442a6fb07840e6537b8d6a186a9bcd3790d7214029bcc5050a021ab4251831303c245929bbc6570a6e11b29bac2392219432632f91e1041e170c86453738486402a9b8c23f0c6a186a3fbc53102ba1c6438b85f50be61a743fb51b9890246e29b7d0152106462a8dfc641248a46fc13d536d86b208e415c9015221a1e663cc8848a26b44d4844536ba42e432c8c6522585be0d4c91251ef81e247ba907c5e9241d4876366921c88df08b423748438af2210a802c6f320094c1e1f89306a563086c95851878b02461a93ec60124f947f609f91fca34718f48d151198dfe4462974c147066929fe84f92e894fb29fc53e4205807608123cdc64b0f354d6609d9358a6a308cc9a85347807a4d1a471c04b11c54ae609f92b8a58b0fa496251778afe45da944c215251107f610d81fca39f0ff48e751838e66460a89fc537227d454e2b29152a69708c49a5533788024cda8f1c23123c546ee07291baa5ab052496a52c98abe4b22963c3fd258d469e10a91a684f3180413c52978c024a5a8e5c0d12395469611791a49d77035c75d51af81c646ba8b7c62122dd16ae36b85aa903f08ac40f44a78732129a87cc0e521f11cc63989090864301041904b4b87e2) (ReplayFast.packedGroup 6 0x1adc2bf86010b0216149268327238a2c441b8881f063608440408085024a008408380cd04ee2c2c2e289e914d24db45114b0b97022e740ca8b488c8f1aac35b8313039e048c304857f0c8e1b9c37490e9161608c4969840323fd191e3099197100e1cec28c864693db16142c189eca383184430091c08c8f1884309858115fe2a4c32385c50a3a4e2455e87d5104e21143369443056e42b44ef505194ca17145344bf381be5372588c6b7064e47141b88b1097bf1aac9fa4b11845a427a585c57f0b0229b604180810bd928c6082802c93db459486149e98afe16044f449858d6e0a7414c832492ff08bc0f848078c2641448cb8a9d100e28c42bf8b0b12fe260c2c08b11130a2fcc5d58bdf180a089c0a180df0b8e41b24c2c98514da0d4c1aa89ed252a2c524c2c38d130a260430986010d561ccc58a835713da09eca99d21f016a424a518c8070d5628c4a99953586fa1b9a518c613232e2a742bf8b0b0d6e161435582c9058a07c44f6831314da0d4c51855338b021adc2c28ac5a4ae0c92403c613232e2a7482886b7100e2b141928383045a54c6162909e958b4144a97873b1606184c8cb8a9d100e4a5458a837d0a3642b4562552f8b0215fc355838d253b1ba42019072a4ef043494e50e98afe1604355822d0dd2437e20185eca0a315fc30986b70c0216043559197153a414440390df23120c4c0f385ed08061ba41c090e8a1bf49bc536929702e62f12403c5c30afe2c2c2c289ed1ad618ac9f58a6d0d8e2f1416f83530232201a828c613232e2a742bf8b0b0d6e1aac373873306fe0e0458a832520a227b482b943706ae2f1c0ea8a6ca0a3184c2bf86010b0a09dc13d905103e605cc8c44bdba4ee2f6a84ac3ff21bd16be86290950b5d3fd62ac85571fe954b62f485eb0115547ea8f86b9009a012c194552b809e012c24e84daaa07105ca8146618cc21034238552980ea01c4277511da23a3c5aa93c65d280154961fa83ff08cd548e78985a71dfd4b4e01e92d2aa431ce4373551f8096013c26d551da5aa4622a8dc4810889546617886baaa2f4af404f551586ce464480c8f18aa2712d425c8e5ca667113c99952f3809e4bcaa35c6190c0e51aaa88c40d086a0e54235550f90a21eb442987970f3a18ac11d82df06a61b1c0ea919304be0c24a71830b0b1e0fa41129114aa1b0d5419f550b86de455aa84c35704760d94a83c651101545f636781e122f9458e0668ffd22c554160c18d3eaa0719842385501845e0b6a2fac3a3088517ce29684990be617ec1a2884f0bea1c6aa02c40d280953fe85290950b5553f61f983d88d331a64883540f8d9e1bf4308841d281d53ee36b871aa8cf0b7ca335139892e44e28e0c0b708851bbe3778342a11346640bc480b9016422434c91c0a113422434b880aa9f318848834e338db214cc38d4d6b846207c2657cd6b031232ba696cd2d1dae06247194e1b9c36062468754f79c7a062469c4d1d9a3a062471353e7875e110a3e3c09700591a9637e93e68d3b1a9434e83650f8e3c6218cc6cf06313efe1b9905e9b87370c2578fbea9eb34ac71881891da953ce10e82bd0f4a1e043a6800703ad474e0df91d3234d53c623993d7087d53be320941ca9db11341d054eb83860942a74c4110c6610ea345c6350d15539e30c843aa9cb0d9c1ab9134a8bf517c9a654e384ca036c12f54e18ad215ac78a54d986ca5362a6fc3d108cd53760a190b9836242e419754db83063b829bbc41726ed536611e8838a9af0d9c34f54d58a56462a841d0830e31534e1b287188683055c11d836706814f36a4983d7227a468409790a88d3f1c6438b85f50d3d17f6241840d0cae17f423393cd1696508a3b6c0fb026a1db2a68c7830f6d533e0db8572a99b213ca65c6490e311c8e1b98722a9431714a5054c98d5e4f7aa19d4332885531e33e861aa98b011c02285aea987147c8a0526b87a2136a54cc72f06e92a360db8382950f49ac2e84a7994f2530c5464a79950e2a6436591450a2e29e2a61ca87224a2a62543ca870a322a32543c73b0a3a29e42898a87036e44fa866c6492199530623394bf87ea0f629e1d335278552f604e816aa977357c0c48e5ca973149c36c90b6a96f091c86054b58a8e119aa59c49d203952c67c88daf095a3e0a85fc4830875092612490bea95f1024402433f86ce0cfa3afc2150ebd50de35b9436a7cb18e49f2537789124dda974c22725d148061b892008b5f1b5c2d754238c66508a314c6c50c514f2631093c8a70b0bc49c251938c56464aa52c169069e1abca52882ea95b0e341699110a95708c418854a986a627ba8d4c183235118de31b9418a89b4f4437e944ca94f0eec1d054a58c0a1c3aa51c517158d1c3639b870ca943191c335549f817e09d22a2c72f0a8952768198342a9370e541da45fba02e42742fd54998cae11aaa4bc6490cd5525631189c0a44f145c56152238c92489a910c40d0885430637e90c0a237446c911922090571bf420b90c10a0e058c84945dd8e7a17723e2c73d036e1f12369c60d08851a86369870a89ef1a8427b86f70476189440245fb89f217ec41547f78476266a3e2c48929210cfe19f90190fed17ce86888570f8a1fd424c852d0e3617cc27c475f837e1d7c0ed549387ae136aa48c5370ae5523e03c8123274d52360db8386a917099c137861aa913)) (q (ReplayFast.packedGroup 6 0x2f2495c8b93130a4d123c1c0e301c22f8c8748bb28aa309e460c87830aa2038c06b8bfb17c62d045e988bb84560a6484f455184f230645118bf5027e00cc355874f008e305c2a883f507ee1baa2a8c03304f230645118bf5027e1d3c0208b41008e305c5858461183630742a8804517a600145fa813f0afe304c18d8bc9060a49fc45d81b1036e2eca609c2f923f9288e1ed83eb07be304c60d427984f22e4c5118bb324c7061c0c19262944743a45f18279172603f45fa813f0f4e04743b487b917ea04fc82348678122036c05547a798162fd213ccbf51816046430886b70c0216142c186ab04f22ca43d38bc9062e2ffc94b825d10ce218c8b28443134214444cf47a784f20464309857f0c0216146038a2304f607d213cc27902de2eca13cc27901b2034c5948b410072012422a9277183a06345ba427997ea1e9c13c8c0b86022ffa3d3c57f0b02084c1138223183e2f8c34384010bd909e65fa813f0f4e49cc60581b125161f2c3d2827925260df4610529397922f8c5ff82570a320d7a13cc1190afe16146038be3144607d418d825304f22f4c15e8281050a3ff45a04a238232288a945d28b17e91e9e5fa87770ef21e9c93f8bc9252a0be4949529597ea04646038be3044604fc019857f0b0a49bc0fa831b183e094c5e991eb057a305c142845116814a4e5fa811924fe2f246038be304461ddc945c7b5027e0cba93fc7770f6a49f609f821f25d549ce0c9818f24c7307422a8b40a4c3023c055525384ba2ffa907c29d1ff92fee60c857f0b0a038c06b80dd17c62d0459491a517f62ffc5e48253251147162af84eea24303ec09a812a86670ccca6881d6a1d30e046105021801602aa609cb0b182d301e35b86ab062a49fa602c0fb22412fee3088601087602ba5f6c21903f52f7e06980df167d2f6e39d86e697472e8c0c0818316711a460a1847720d917ae30486010bd61a425e3c57f0b021aac94e86e697472db40ca8b3c96d700ec2c28583013a041c01649b993722a7ca548a6e86331adc18c86ab2a652d965da8ba30b4e2efa534c807177d0ed630986b714d102ce1da80b30d5618c259dd19328b24892559cb290852306254bcba504ae2eaa4dcc9b906b20d5c51b49ab8eaa2c124bacb6b167606245c24685845a084216acba1174e0bfc5d540b3876a02cc34286b705aa0dec1924685816649ec1da81b30e72182430086910d1a17ae07a920e85ab16042c282d7059a0842059c0b3076a1adc35583130bd628c416982d512ea26aa16ac6b7076a17ac16682d7213e0c941be836105a6184c8cb80b305aa1aac05986b7062629bc51b8357180d17ae1da85098e720e3216ac57f05aa2a7c2848ab285ab15fc80a8359107e2f1c81981d5244a2a5a059c6ab05aa1bac93780b30d56506a059c3b50d560b5437486eb0d0a15fc2c28d6b0bd249bc01e927b0d6e0c5409080b285ab2d941da86ab2a4200f493d86090afe18042c286ab0bd217ac6b586e305aa1a44045874714612d9601e927b076a1aac5e68b6501ea054ca969520979b1aac37586830dd12d961da86ab2a422c4639c868707192c2e2c0858309960f62059d0930c02160c90d80b3204129a6992834e94631adc2c08585064e207c8e24807a4e62e82323c50d15e10ed62bf85810d56201c1da86470b861b9c399939d1619191e2bf85850c8e0be45348bfb14624a540fa8b0a946329a45fd864705f21adc2bf8a31064a0c6c585cbcd05fe3012518c3b506d62a7c1da898914d22fec32382f924f61adc2bf85850b06301418082ff06a62d945e689ef06364a5c19480b5146129a6534864695670d4c5e34a6985f249bc5888975a49a2f12323c6b70afe1604355864712ea29a4119907308061ba41be83252a6250da534d27b0d6e0c64309857f0c0216143558313243e35ac84980b504f525d61da86010d561c3c5374647876a1adc2c085850d56191c5378315062625d40f38a69058a0844a9a832494d30ed43099197153e2624602927b0d6e18042c0858517da09ec93e8b9d0676304c1b8821114520ca45ed8a45820a025484949758d561adc18983b5100e15fc2c289ef286e07c4192822f06e22fb415c8a288c8f18049494509961a07544f743b5900e16142c1927b0c8e288c284897514d22fec5b2813f076a49845e6821f065e47f43d980f901fa43b48498b9d22ca025c04e8a5516622d2428892fe876b184c2bf85850b0649fc0f981f5011230148568301076a291494d8a6494d3201c3238a230a1225d493d86090c22184c35b857f0c0216042c285830d562f7c3738ab314d249fc0f981f506360224040827b064a0ca485680b506e24afc01680cd025e0f642354ab38afe16048284a698c8e2f124bac57f0b0200f4467896b24c625d2284c57f0b02142403e807b0bd9142658892530d562acc374840314d2142427781b72a5d142693d86b509ca132409790930a121d52534c5830afe191c55992e70d561ba42018a2324de494c58584e514d12c2e30090bd09dd2ace39d8647144649bc534cbc50a32297a511c6b70d560c52323d27b0c261adc2bf86010b021614355803b0c8e2c44082924d21260c4c6b58231016a17b413d8403058a4a2c37446478c8e15fc511873b0a322be2511c6ab0dcd27a601a821f21ed1d564f4850f0ea927a6573851b1565191e32388070c26) (ReplayFast.packedGroup 6 0x2edc2a8812109522ee430486010d561c3c309827717422a5c90685691781182618d8328822f0afc0fe808d022e05bc2b6c4af16a1045e35a86b7022e0afc2b680d5146206545c6456d811a15442578b368aa300e42c2858317910afe3f080db057e28c44c28be6857f1f8406e82bf186603740fe8bb701b60e045f243198c121804a9687390d190afe51887e101b6034459f84510632054c1ff82bf0d6a115426d84ee86331f8406d80d103fa2cf45d2845508a207f425a88bb16ca2efc5da804916da02341d186b50afe16045dd84db09762b5c48f8807045e301c0a89094857f1f8406d80d101ba07f404683a30c2218042c083190ada15442b582bf0abe2db459e8ba5176a2eec25a88bb097610ac5b284431549154606e81fd0aa115b62a886b50ad6157c59e845109b515465db856d18650c6635a83190a72135218cc7e101b603440fe808d0aa22c2c58c84a9011a16045dc8b4517ce159c25a88bb06322f5c2158aa4963302341d18b178c2218042214b0b8fc203746178985895202322a8c7e101a2037404682bf16f22d0c6178461186206645cb8551095a2d7a4b0d01f21e91f863f08b4916311f864b08b2d01c62c940fe87e1163d25860fe8b1f12c22c5c06a8b2502da261458e49619636154458e8199164107f606c80d303fa49e458b896116162c6a590c455165d2c2e22a818d165d258606c81fd165249e425a8b3101a62c5c45d8b2308a22cac2d38961009249dc5904961811a15fc2c0803d16162582590c1fd01b2034c58b9279163a11540c38b2e9617162459043518fbe4b120fecb2901c2033c0fe8b270092025445d8c0117aa0d445858b97053a06146064b0b8b0a15fc8d28bcb011a0e8c308860124aa2d7c9448253087603023bec09505390d4607081fd0b0a2ca42bf91a517962c9c45d8bd5037e025403180cf23ee1df20fec1fd06a21824308847116164b2459484b514892c2e5188b2886a3034c0fe83f3089a02341a88b0b09522d121a8cb47031a2ce20fec451165207f4046804924aa1ad422a8279117612d42c2857f234a034c2c084db06a22d245a78b6116a62d545ae85890b4e12ec56b4b49895e02321a8cb81031a2d220fec095165212d422a8b7103fa061c5ce41fd8b0a2ca42bf91a5012a11542288b71019e061c45d808d0c12184c35b858117162e245ca92c5037e0a742d387dd0e4a0d445c78a790f1e02cc1b281fc853b0a740664b719652033c5b88b98896b100425a4b71830a033414e8c0e9653037c5948bdf01c22f945b8818d08aa2fa25b8cb7104f211545c6818717d12d265a48455187d2dee06f81b096ef0f7c3a74b7587c61d3a5b5c0e9241d2d6e2bf8581179a17b23e3c04b0f8d2d060d8933b05792cce1f090f69653037c06c8b24964f038494c4a458d561baa046c08d0afe160c9738a4495670be49264a458d564cac375498583360dec59347e187022cca3adc6090c2211aa25ac57f0b0212d22b0c3e1269112d634390728633309c18c84b5096e2dda18ccc2509762dea18ac14b233109e6025810d062902364c2831904f2261418c8b41011a11b6308860908d909e62b08c20811b02345ba804904f22d6c5b58a44811b2e4c60c804904f22d6c4c283190a9200ec0829093011a02545948ab301ba02b43ad87e1259e305c1fa8b0a9727261418c8b418ad23082522cb93148a06045d94985948a2ecc5a08b9324c626125a0c985148a2ecc18c827916b615445a08191183a15946104985983629145d983190a9209e45ad8c1907d603844c28b930aa205c45a08b2915664bc497f4985948a2ecc5e9827916b600ec4c24bd382ae05ec522c1b7063126164c2818316ea2d040258a44863309e45ad8bd3020a05245f6831917c600ec4f68bfa97c71ad4025804f09ad0c665f6831909922f4e5ba8be304f22d6c30886b502da141c30886010d562f4a5fdc03b0c02424c09291c1239a43d25fad1b515fa142c5754bed84f22d6c96a8b7517da430c0b68be297db09e45ad86110c021aac5f68bb317a705cc5e94bed84f22d6c96a898516e92f8e4c28bb297a7110c38790f4979301248b44a238d1247c24c2c27916b606040c48b930aa22d023e3c10521251e9e3088601217d1e3609c8bed0f070cd43b5c78d0f6d1d8608292b286331804355870f0c22180418c84430d6a140487a4319983a1d845c984f30c221ad4280827916b6184c35b86010d5605cc5d98bff069e1c3c2a7892d150a2b941aa8357149e0c644e7476184f22d6c2a88b41183a05b40c88bb28aa301245b542bf8b02160ca7e427984f22fd408c8223043e2f8c6038bc884f309e460c8bf5027e0afc5ba80fb0f4e04742a880e314622f8a2a8c0fb008630645fa813f006616042c187610ece1dac3a783db07be305c1ec84b302550afe13c8c1917ea04fc019804b144615443b38783130a2d0402087490efe0afc5e48305257204745c980f9001a075c18a925316510c562c2858300721f1a15fc27918321e0c51189851682046435b86ab062a04646038be300822fd409f80330afe161418d926f03ea2f4c60f8253057d26162a8876700962fd409f8985179200f493b8b9301fa302c08e49858aa21d9c4c28be304f230643c18a2300962fd409f8033060a4ae408e8b93000a003493b874900721dfc594825903ad26165fa8119180e)))) (q (q (q (ReplayFast.packedGroup 6 0x232c1b8807b00f201dc03e805110be118c017838b0b231b34a64896712e2543c36b864d06ce1c6a1c5c45b111a08ec87d88cb0d920dc403d807900ee01f402884630dce1ba42e1890b12f2225432484e5036e248c1c586d9092a0adc2c889670bae25c42bc91289217116c44684630cce229c1b38b3a912b01f403c86e909de254c37385c300f601dc028846312f2189444a85d711ae25c448790c508ea240e42987f9292d225637486e721f6232c03d807900ee01f4028803d12ce17b40ea8ff9098e3d2a2dbc8950cce1ccc365842700f201ec03e85b723061b9c27790ab0bd9225602b86cb120618c444290fb007a00fc36587330e0e18c431e88c9112a2422481c8a7084e1b2c318896291d31b3c37348d7807a00fc31c85a2918b192433648bb807a00fc35a48a7807e259c2cd897890df144c4374895875207541a98f388c7f00ec01c863e910f00ec01e803f1e863662441d015220e0d5c457487b8086436a436c57721e1206612d8f26900f22e422d835910e91f860ce81951c091ea667c8199197d1dee74d83071d891c96732919b1bf5118e891902521f6233c4c484630e4a25ac289893d118a1dec3bec1b728111dee0ea835902ae05a447882df04765274885472588c6094c00b803f249218e4382c51d12251ad636691508cfb050c6db467b91c2109c476463f836e05fa31bc73b0ae118362bb88190f2644322dbc7370e150fc631c83f08b23464c1a9908487e31b34a0c43798d9e0b9c352405180a2022c1f88379082e14d41f892d10262147c20b85010d720dc419344d9807200fca8d437986f214cc295901f12350de628f837912b214a480f892688c7224c22dc2c527a10fc6028808b06e20fc422d85310a3e0de4289898888b7147c1bc805101160dc41f8845b0a6214941fb895888b714c42978926884f1b4431b43f18a3e0de449e8533122e0fc4213870911ad109e1b3805721f622d443790ab12621c1491243f789ca460a1f8c93706f224f485589310c9a1b5c87d88b50d920ad480688d6856b0d9c16f835526c9015e11f863f2505014628f8379009601240278051206a105c49f852f0a4a24a426c895c80a7013402486190c1a0ad2028c04f0092147c81a841700a2147c027804b0a6214ac26c892c80a314cc29889188007011402091f31c2a334c22d800300a6317402b80510c6618e482b80551c22396c02c8e2104b2221c43d85b70b1239442198e4880b303a4a1c405188b647cc028862f0d6a016472880451c2a015c22d80510c5e415c708805318ba109c436890304b21624710867d1cb501660228e1500ae116c028862f20ae38440298c5d23e60fcc340867b2936388472d8e4904b2162443d40518082334c8f9846300a631748f980591cb616dc485805107e1016602c805700a63174001845b0082334c0228e15045a16442c98e491c22109c43682591c4203a416d43f180a631748f9890b084e4754724405980ae014c62e80451c2a47cc82b80551c22396c2db896512161624028949b1c91015e0298c5d08b6011470a91f30c8218d431d80551cb6015c1f980511ca216dc485405788b618ec320804119a647cca4d8e4908c647cc0228e1508b618d431d80551cb619040298c5d0b6e109c4854055845a0fdc2da85ec80a701046698003250d01461f983f11ca2109c7244003808a38540208cd305323884140800300ae38e43bd80510f463172028c7251c0a011470a804119a60a64710877b0502116c028805300aa01643be80af04e605cc7088d75060e53ca3bec0451c2a083c1bc845b008e190444a85af11051c960228e150082334c14c8e210e4a1dee22d804119a6011470a825304ae096c7088c5d20ae18e405747258082334c0228e150532388414091f300a6015402b82bd0f521dec0d884510ab2394235ace490d1f0fc4a4d446388a2394222dc04119a6118c064804119a647cc5bf8b7d08b60104669846301d2011470a86b501d6394404091f30c1e071c10885b51cb61a3c2db88a706d60dcc474898307ae20dc36c89208d6b1ad40208cd323e62dfc5be845a8d6b0104669846301d2388472180eb1ca2039462e8081008a38548f98b7d0c1e18640e38725042216d472d868f0b6e229c4c1836520be23a482588872496096470844638082334c8f98b7f16fa1ad4231809e8b6f16dc3348e208d6b010466980451c2a47cc5bf8b7d054a116a2dbc6670082334c0228e1523e62dfc5be80e904560a6416d86b508b641540228e150082334c074829916fa2dfc8f986b50b6e027a35ac667008a38540208cd3053208ac07482db1c5a09c462e804119a6094c001805300ae471c8f9800716fe2df4129877d08b6099c35a477d84a609bc35ace391c220bfc0eb455181ae4bda1a7c62d29c90b56115837b06550afe1118bf2822f07f404682bf022e2db40b984af169d045e15f81fd019e02341d186110d6a184c35b857f0c021614355811702e605c45c2870f0a0e2eac1a787e1234a201c5db843b01ae109459e855102420b5453d833b0efa2eba16ac2d50a2628ea403c1fd057e045c0b987e102e22e145d185850afe469404683a302e612d453486b702e2184c1a78bab0c021aac3878581117615442288b65024229e45308355160d1f8615f811702e207f40b986b70d6a1844283808d0afe2e9406a80e3167a) (ReplayFast.packedGroup 6 0x1b2c01f870700f63f0a01cc03d002e1ccc050824321f600e4211803a807b005c03b87330d96028412190fb00ae00f401f8f450e0e01ee31e83a910d501de050824321f600e401d801700ae075439984628077232415c88628073090c00b90fb00ee005403d82db007200f401d88630e6601e6795850d190d00ee03b8243002a01ec16d8017007600f43998f2b1b5e0c1c7bb405780ee005403d82db084e00f44b18879117e0ae43998f2b1eee00ec01c825d060e314a00bd0fb002e232c03c80570486005403b803b007200f403d843f05b6116c1f893d700fa368222dc0a100ee090c00a807b087e0b6c22d801712f222ec4b3861f00f219448a388ed047a0e9441486d70f8625c432e916088b7005c26c43f180ee090c00a807b087e0b6c03c8039007a0c049eb807d07e110fe03c8057007600f46ca8f2107170c0478f4079802e090c4bc80790141015e00b824312f2028402b8079856e116a02bc017007600f481d801701420e2c4468057047a10fa02bc017048625e41c5888d1176259c30f8079007600fc2c88823118a162402b459180f202843288017228e23b41b2871508470bfc1f8438b80f2005c121897901421944379801500ee00e401f807b04a608e431281d505b6259c7c18c8717de1b341c588d7104a243c21190028a1b09747bb40798486005403b8039007a01ec03c82b705b64f5c03e44d986ca10fe8a388ec80fb005c12189790142194401c803f0e7622ec4a9896700fa187c411866f08e611d44878641087d01e600b824312f2028403c845b85724f444464079802e090c4bc80a10ca21cec4a9807d104601e44b386cd071700f401f94190b4218749c6407d81423ffca6a40798c3e254c03c803f00fa19b42e185c50b1225c48ca892309de137c7bf424388b6005c1c590fb1196090c333803d114e1ce4425438b802e116c1c582430142095c12d8c35002e00e401e835311da0dac1b48c7288b70e2c12180390e6a116c26c8259191d1366121838b0e6a118e22d803d1e7d116e01c803d0e7d101e17f83011b410fc601d803d1e6a0c1c6dd438ba476005c61a80170716090c01c803f06a623b41f881b712a6508c487850d288e24da1f8c03b007205fa1c5c667002e48ec1c588a6874b0b7c8e1438b802e48ec87d88cb0142090c11c86510de618ac0ea910d0c1a1e543ea9011080e00e401e803f1e7e3c8463886890cfe108c21f890e8487005c01c803d2476208444640a1a1f6005444b8015002e22a4050886103a31b2c8a440a1802a005c4548427114200f401f81d50e663d141d49091113500be01e803f27ed005e017801728d6465a00bc6c1002e18840e8824321f60e2c0508868871700bc3208039007a00fca0e42e386aa024a121c015048643ec44b4243802a005c44c9313108e1fe401781d110c219043108649007200f401f93d1056e53c433741d1802e1884324801503a222641ab823b06ce202a0e8c02f0d82005c3108649007a00fc88b82b921f622bc441936d108e23843fc8639271a167a0bbc039007a090c922402f82ee0da400b851d005e213ca65908b0db223cc298901f11ed00be80b8743005d05de00a817681270d9404941778a3a226a050d0e1221d024e11e950680a30d5c40540178e0200f401f80170b361ce4036863321f61474480805111620d6442540579ba60c147d4402fa1f6005444d88b107164054469914710d5005e02b883f206621143d688470f2e1e7400a88a50ca2217436086f3005e005c03d90fb11920e2c4739147110a18b411c835902ee15dc0ea919320224434402826529c608941d383a50126207410885a50ba220443f8806b02360c2c0e882e3014105de28e817687170d948c64057a1f6232428e9015121222142898933007e4e02028c6330c6a21aa00ad0fb002a015c028845b10dd014602884630dae1b641f8838b123642ac4a4438b89b219ea028c0570cf60e2c00a859100ae18b43be83590d82118c03c807700f601f4324805124791df600a80570a2622d233dc67b0a26015a33dc01511ee147402b45918a2624ca1c5c0570e021ce41c543f18a32015a00ad0c708b643ec23180570a3a0054889886b0cf622c200ac015095e015c28c845b21f601e401c803f00fa104422284430c72407c24084ef117221d44a181d5110d05de4b183f1121100562c8805721f6116c863801510d222bc0ea88e10d9a235c88940158efa06dc01d803902ee055c39d854900ae118c03c803b0072005401f8c571ba6364c28e84a901b2376c27281311af204dc0d8877521da02c41b394328efb431c22d90fb00ae14643be481ba63e29e2403d0331ffe14aca6b477d80ae118c46e8875117219ee1b394668b2316443be85912166015c28c845b21f6015c3608463100e237443a88b906ce0b7c93a92248b23164401f803b007a366403c807d09fa12a46ce901d0b6f407c2774591807a00ec03d807900ee01f40288d9e871718cc03640578e120e2c33d88ed21f622bc02b886903aa1ccc01e803f2122206c469438b8b6e43ec465885f08c600bc01e803f08b622341c5873b0e72254c4bc86250b222254429950f0ff2259c2d088d70b86488c48748958e7225e403d807900ee01f4028846306ce532a2c8c45b111a43ec465837100f601e403b807d00a2217c231802f0b210e2e22d888d21f6)) (q (ReplayFast.packedGroup 6 0x3ac1c4808a89a74654851822d041a0f5c32e940111aa134ca49812f029a21dc4738470920b230c235490185724ea237ac6f5295d23de05f93d7227523ce20783a091e322dc1aa88da916306d40d988e0914703bc16d410982124e82124c249204a25ba43fc035006e1b1c2c747af86161ebc132485b8c4e4424882885a84930924451485b806a00dc35f858e84931bf4124896d10b6147428c8905128e18cca12937711624a1a124c2490a3a2412124c621049229e447888f310fd23c6018803506ae23da124c249228e21fa124c249108e1b04a7c88f11147144c49742498d821fe43cb879d081a188401b808d006a163c4af86390492228c325890110fe4574310866f08e6144c8a6892e920300c401a947e91ef08ec1328797108e46aa479d1b90a32251a478c85b06ae227c53c48ed842e0c6618091fc802b005418c47c7802a1f1a473c01521290ed600a83b491c700544f648e1802a54b246ec015281d235e00a92f291ab00549e64695802a1a52469c015295920ae00a882a919f00549cf48cb802a5202464c01527c522fe00a93f09177005488c48b9802a509a45ac01527d91b5600a86d4916700549d348b1802a4dea457c015270d22b600a93789153005447148a7802a4da2452c015269d0bb600a82ec9143005486a448b802a122a44fc0152135226e00a91649133005481e4897802a3fea44ac0152435224e00a921c89430054250488d802a4362443c0152221221600a904e910300544404883802a43aa17bc01505ed20ee00a883a90f3005486e4877802a42a243ac015213121be00a909290d70054821402d802a00b2045c015011521a612d8257188d219e12d825718ed218e64782591e7d198e84194f88cb7198c32d821090c300541ff90d290bf41fc0d0818f1c11174602385d090bb1bd489c4561808e15823c6c2190f1917ce36c85f28da3185c36842498dfe09222a8c0410aa1212e2008b5a905f1614a8c469d8ca21a72412c21523a519161a986448c5304d4314482181fa4a4203dc41900f50a76074829c80b30a6402c4811842a4be224fc49f28d9150e2a1950290171b3ca0d47f18d9e395a3d3c6cf255d1df6367921e8007010c00147418d9e478a39ac1510dd91c3e31c944c8d4f1b5c3534705848e4e62368c607225d193e9368eae8c8b1b1ca2e463f802a100c11990ea8c5303ec08e460da54e475a2f8c6cf256917460708b76869f1d0c80b82df242e17c419e42618092013c234859b0c7e151c20b846b0cae09844a785190b4225f2130c5d10c7e013c02484690a8e105c235865d0c8a183c9a6859b00e201bc039807504c2183448e889f12961b643278853109e1e743fc87430c52255c3109107069e438c2e2858d118a4e440e782b7267a21da1a7c6210e1e237c1a7943d10ee446c45e4629923a193c429879d0c52493c4a246298b8a48641d1843b0c5223fa306c04f009211a431f85470e6a4534027804908d218fc2a384170b361cd421d85d1269a11ac322860d0a3e4314429851910a21fac3fc879f0dae007c03a83b70da22494455889106d240dc31282b90e0a200a368c6d122891cd6024804f0b361744234863f0a8e105c235860f0c8a0984306851f0a321b5c2bc851711ea2444a5291cd092a235489488b28e1f05a4417460d8c7e013c02484690a8e105c235865d0c1a14644b9460d809e0124234863f0a8e105c235865d0b36007c03a85170c1a241a130c63f009e01242348547082e11ac32e859b0d7a09844a585190e1e25ca130c04f0092166c13087350d82255a39ac6bd0e1d1c5628c892484c3013c024859b04c2146435e870f0a2e2442130c697009e0124234851f0ba242dc42987f90f2e1af431f8547082e11ac322934d0b3611040549145229a146445588910c4a08e415c82610cda073c2e185c50b3a25a231fc7150c7e1cd480f88f9204a146c49d47358a161c52399c04d10391c5631f88ff203e144449647058b4e19b231fc04f0092166c80f863f125a144c2d089568c7f407c31f867f8a1619ee28c893a8c7f0124027859b003e01d4206860da3461c3a2e8c95d0ba214644c645d18092013c2cd85a18d961c3a2cdc5ff0c0a11aa2c8c18f03423802286c6ad09ad13660c7818b19a5118e2aa8f0688b742444c6443f811a0e8c3d343178d9e0c5a213c6cf2499108e12d886687e303a47fe840d25790f063408642871f00c40688740862700c43a687410eae1f5c97f83c1083e09f61c783b284870cac8c0832683a30ffc51141778c4a08e415c825e814f005435982f721610286367831280fb043418a9243013a1c2480f816a80f7092c06580a680ef09d413d81c303e500f600a903d0dcd00ee0128413290e497c2214015a1f60052017c5ff0c1e09f200bc2b926e9005601e803b204a005c8bd8989130200bc4789313002e00548bd88ad005e23c401e9025131220fc8198363231900be00b803b22f626048128989007a01dc31f8959005e224c0bb851b122500be81280171312188400a88ad0c9640549b6884712d61fe4337866d08ea170c017891280ef005c00a88ad056e0ae49e8889280db1884a1e4057831e06846fa403f8e52456a01ec017119e1ca400b9173119d00ee812873900da18cc81280170caa1c144c440398d8e41f200bc01703a243ec00b82430142015c03b87330072) (ReplayFast.packedGroup 6 0x6040c38e509833064465e4c17839200b22c8cccf0b2238fa5f7ce8b031a37b25cbc03701c22fba583c0df172d1c963928b0719b206846f14bed97da362a609c07311912e065c08b96981f37940c38e20981b06040c5818d1d092d0606f8b40975704f45d54c0b999e19a466a4b8181c62e02603c225043a088c4608f329803023c018874d071e1d5c15c80aa97ff2ffc7c083dd1f0d2ffe1f483e31ef92fee5f988c18426230410d4bf3843e089c7944bef87ca43da5f6cd810cd236425dfceb30cd23b4a1c7cbbf071d2fa68fb87b0936726cc55a4bd380862f4a5f3c04d0456022a5f2cbe51c160c1c713477b8ef60c041828e9c97cb0c041828e0c97c7347c0c58cc497bf11847c44bd597aa39d40d08de497af346c73c81951c492f560cd81951c39217e42f8d431dde06247234bbb8c0e091c11f916a97132eec5c44bd3808232fa59fc0dd01a2355a33ec227167d05060a0867c97973c247798efd258a3aaa5cec0e117392f2609f813d026a37da4ebc04913ad2f06026808a977f1d748e54bbb9776060c0c08ca6977735940ca8caa96172c1c585818f031632f2338c67119d603446324bb5976a33d25dcce6d19fa06547044bb79c02068c7834bb58b223b9a5d9c189031a345a5d7cd57031239525d5c143026e35a25d2c04901ca022a5cec0d31aad2e5e75d91af1a252e566d585591b012d3e2ab8f8a96732d3c59c8ca68ce733ac6fa81a31d7d19c606c80d3189117be33985ef0ce12246310862511212e4e9108490971f442435f91b0971b362c6b8818919692e2e7468f0b03023952597c38d02a62cba5c4cca91af606246b14b8587be3f125c0c0d519e92de60de81fa96ef190c46a4b7584b602c25b8c5590aae3fca5adc04d16b52d960208ccc96c3035406d8c4496bf397c0c48d6096bb06440c48e5a96b70bb401681c1062d2d560c881891ae92d4e0c48c5c96a304dc0a28d72969f06240c78d6c9693062c66a4b478312063c7224b458ea630ea5a1c04716e92cfe1f7906a967b48140984b39831632c259bc0f10921261631d86cd205d260e4c289829663054c9714b2f836a022a37dc6fb0dfa151a596c37d1e292cae305861508cd2b5e92686cf15ad2ca6367830d0d7509262d38248964f09b49e0421b964e086c11282171ead086e5938f4d04363dba593c219044e088c7a84b259eb2085c7b84b2386020c1c7964b21a392030258fc61b09fe4f0a4f4c14313d12c760a688d69637089ca0348bb85de22ea58ccd3d03123902585cde91cca062466f4b07960e066c0c28197197d2c1e39281830302332257bc1c10b452b5e26287268fc31ea43f08181030e334a3d4cad70fc21ea256bccd91bc6068c7344ad590d2343c624825d19fd2b365668429084a325a566cfe708563272564c3a105d9218e10f82231e551cfe2578e4a80f301e439f8862954b0fe424846998bca179c045433d86ae08ec3168699067929a636785812455298611f857f0c76186a053c6b7014d014611d8050948f409457b4a2d8c5a5422511c3f923e109ae1358a1f838607ba4fcc227006604fc8f54141828205140a38d8293e3008406649ed8b2e4ca496349e5838216cc02683fd0b2e415ca4588752599278e0a984ee8fc3060c3f049e1810a51ba4e6ccdb1cc206246f247518aee0b7c37b86db0ea2251a4e1c66529691c1e300870693231c442908991139d148629085230a4e270a290c9d50a4227324ebc0e9011525e601f85468a5f25ac4bc8ad50a5e2b9a4e8c5972461271e206865d08d526ce2e28ab6934b0134116808a934308cc16d4997a4621bb24c8c52d1389262630285ff0092013c2384985930a148c2938a46930b293c2968a489307297c52a85211499260636286c914c925e62988ac890333cf440c825704ba321240cc81918f525c611394dc8b1b1b142c6496f84ba16242f4496d8106022416d486990d2340412c8c4a92d714ac2948525159925a601b8035006231d2468c5311559231e46394c511a1259e6f7818919c92596044808509dd254e153844b0c3525261b4899090fb0da44f8469586c627e22f4c9530bd20dac4d9443f887e4c8a2f4c69512a60d842f489a510fa278c1a7884f12920dc44cb4949a2f627944a4918a90fb48ec4b245e992ca1cf4367887d2a42459c2f484ed10f252224b2c95306c227844b2884f224a278c1a789a50d9e45bc8bd89e510a61fe4324873b29120adc33685c317b525968bd89e50c92254c1b08e33138e2594298901f13a125964a9836122f6532c4f249638a56532a4afcf371f2e0c146de49598e760e1a4a9c6950f7f1ceca464695a04a278c28c89d689d70d9c3df41bb85d607c20dcc1bb0372254c47084eb0ad61a524a9c1bb03722384376494f844643da46ec41b11b92526298852b0a6627444eb94b3138d251e2e2919292870f4c1d0493fa75a214a49ec537115d24de0439154926726841ab8a2c92630b7c436492f8c9a192450f492787fa0e661cc83b69247141c0858124924303ec948480582760f8425c84e28843188c3fc842110090d3e1aa834e923f01340e088ae923715fc36686ba922f18ec8ec491382a24b8a487c3652339242e2eb936292131934a7d490786520284473c22927fd235604c80c08833100424843898cba500485183d7232a083411684d30942106489e84710802))) (q (q (ReplayFast.packedGroup 6 0xd945124a27953a0d8c5134ccd9606306628c8b1497ab142c57744418b121d7a207c40d257a501214fc441081e4f82149c293053e186a5d8c4550e492e6e0ce8cf0938f271c5cd81970336335a5cdcce9034237ca4e3cd431c8e0654744496797aa2e6a1ebc3d7138d1f863f08ce1031237aa3f0c183030233323d4c7e10f52259c0c68c1897232e7c0c08b8284430884113821b06363c7a5c3cb91177a2e1c0cf8bb0985f2c145488a5d24b62bf2383c7071c31309e67f8da72975301e464832697df2fbc6038c2f1c2238543348c269c33238c87a46638c92198a01dc0b70075304e99693bc971f0b9c6094141827a05023f0c1570fc124063138b8e83731ce40dc475b8c4a2402236c75b08d9314e1f68c5297e7088c5f94b51827a2d424f6c23113d937b61fc93029a2308549a94cdb881e513a0e8c56903a1330e2f38dec8cb708a432d449f882a127a189c0d10625228631d88a0856b1b0c15a4333843e0cca45fc6fd117d22e637e88b8916b1b3c45a4b9b9a22330c0cb8cda97232e6c0c3819317212e6e6088185173534366868e189d2f29e42e28a9499d73ac470b81891a15015e75b80571986062c6754e91a41a0ae46a44e8d960a309628e8abc8407080c1944b49984a2d1c5a44e8b8f6a0cd2383c6ab0e0d39ae36685e70dcd2fee11881cc89b72fec37385e7124e136a733c67f12ae144c4964e6197862e0c0c48b4c89b72d2c26d4bfb8d5a400426d48c191822fea72bd207038e04526a4cd490a1614645084d49941e144c50b4d459a920f8c6a24e53817e43d26c8c9df057228624c8c3ed0b9d14864c8852113bd33ee7518cfb1b2201048354c13982644c2728d2cd0d1e40d271fc3a3011a0ab415384309c5f422c713d08f1189388e7ee938f1ef1326e7118c95084a326a711c42908563f9270ec5ff0c0e0ac270dd24b22620c9270acf131d7e19a47834e119cc239ac3348e669c1b383407080df1f19383675f80e31e0d382e5df8ecc9aa703840698d529c0f05a42a34c6384ae096c6314e0186b20d4c53d4cbda49632f40fa4905938e2412520c22f1b7928fe51f85c5148137b60f489169bcb00cc88a4c17809e026c1e98c169ba303d495f4dcba42a19ba6e0c61f0c4a17a26dec1bb03ed241620691ed120a11126dbc1cf02ed366e6cd8e6d1c12066478a4d9b9b3606040c38e5c9b6b00a41db4c6580f24a024b7cc651d323ae475a896f1d81369e0c8818d19ad364676983051b21168e0f185a29b4b035c0718d1a96bb2d749ec4cff9c123c540d18cfc985f30bc67f4d9f81b603747c74bb3843e086478e4b61a756479c9b14673976619ca338cb610ce12ece5d993b11c41367609e81431b75366e6f9818d1d25301e60393be9b2b0ffc2224d8b9c363ad268ccec11c46062468c4d878bd217144f3499994f2269c4cc936b13cd36164ca89a313ba50f44d84d319a62062471a4c67a9ee3b82183c30718cd360e17683169a5334a40c48e2e96bf2d7c78b4d7f8312394a66ace970ef633526bdc0d301b2313a503ca17141e14545034baf975e3c2a5d1c6390b3e45b40f7802727412e065c08f94860f0c1c6d282ff1b2925d65d1897496c3037c5b04d738c8209ea6b6c137028638c26b4ce5f1c4a19a472a4b819ea6169c7c446d38bfe1b4a583cb07170134ee13693fc99c734ec6f68ce303423a0a69dcd691a76333a6b4c19b032a38fa2e0ccfb1cd60654703431d863a1702652cc87194a19a464e4d639ac636ba6b2c45d2a2d358e6f086691bad1e36142878c9a7b36bc2578f82977334f45dc4d5d87fe124269ecd3d19d206246f94d3d8306060466b49cd939a34f40c18181198534f667581951be934ee0cb8d3a9a3f17840454cc78316063c6634cd59de201ac3a587df0f720cdc7538ed31d964b1476448ed81f623b265ec02b0229167631c859d27f609ac2184b5d96ba32f466a4d17812e0302209c445004a104c8a74d1382e21112564c8e309fe2b22687c6010c2210ea0ddc1bb21dd31d663a8ede837706ec1884d0985da43ba67fce071e260664735438b945611d4517430798ce0c1c1c54ac982ce13f456486ba986b30d47f04b6580862d92669cbed095e3be475c86691de532f60c68d5c981f011c0218dfe97df30bc5f78c0694374e0c618465b8382196a2e4c5cb0b92286a603cc0f031a060473b4bfb97f6301c78f82211edd32d611989d68eb749a43ad4cb1881a4dfa654c14320d507168c481c50c1131ee13482710c3531de300861304f531d675a86691db118163029158979317fca294bab97562f22638c6410881004e968801302d521de43b846a98cf3c847b583051b4d28ee5218a3b0a1e28f262ec27325f5314e1f483e31fc51dee3bd8d7f1b060bfc6c24c4b98a6312c6e083051e75314e625830105fe366a628c6210c4a5252625cf2f1b6a0c1c7cc4c49808e01140208d089843008c6104c478316062469d4b65808e2d925e4cbc91aca04e46c14c45832606347224c3f9d923b147698e9b12de319a5fdcc0717f530ee01980350062314261ac18b1cb530ce0c58dca986300949e24c2f985e06040c38e5a985f37c40c68e90984f06647004bef8cd22fba612ccfb1c0e06847764b0b9aca361c0d08caa8e4b2c2c3924c21804e05aa60fc1911ca12ede5db8cf4983b00cc01b8dd09837181ca734bef97de) (ReplayFast.packedGroup 6 0x107c37e889b0d3a336c2198069070e1bb4149889904664cc48b3813303e6094c5b294f5095a3c447818cfd1d4a31bc1f080d1043e20f2256c557285901a6796889f03c207240e6844d09fa226c66d869d0746409423f851f02fe4b5415b847306fa12b42e18899046641cc099812303e63fe403485bd144e17bc416874512d23d322deca01145618842f786c1104e208c3ea8fff06ce162ca5c8a8080d32c645b280691bf631a47728e9f1dd23b1c67884b9043e0c4a256c1c906fa227c0f081cd02ce113427e869d0866104422986fd0c3605fc96a9403230e12b4128859f85220caa256c37d02fe4b541679055065511be2ab8f44874b4c548a241cd8392059c0b181e1113e3cb437e925d017e05c421b869d005634240e69141261e52dc99841cd886e02fc92e847308a611348e482470386071c99889e10b3e16f4098851f017e0adc0ab81cd21220e1c1b08eb7137224bc38988530ff20e946e0866e874b26e46418712839b0df419541c9895a05fc96a81e11c8e104444f8f2d0dfa07249c194691d7622bc8a086ad0d721bac1c18361039a110c369860708e211bc63c41cd8b864b9c8f391cf0bae02849a19035137207340fc852b10321c4c429880f0b56279c8148621133107260f084ad02fe391c0b18157082211cc44f8f2d0a3e13f4229844d17fe110c34e861d0c7a18e496a86fd071a31e40e081c9230e0284092813324a20e0c1b08b650ce20dc437586bd074a32ac43489698a323cf2434c969299624bc42987f9292e19bc1f787f3057621a48368c01187e062462d4caba41633348628c83909e1e8680b851914d61fdc54d43a5874a1e844dc8eda8f43532c42988550ff21d14a4b87f30f4238da3f9c5e90b8a26621d2d20b199a1fcc36b864d0f4244d41d24c7985e20ca25ffc45303c212b472384110dfa10cc30d817f25aa059c44f838314470a8c0e547f38a3227aa0e5c37104a2072c19447a18f42320c12e8f248f43096c12b8c78895b07847238f2d24ba05c425694691d76227c8a086b921de26e429585c9944637642578fe8895b078421b8f2d02e249747238167113e1bf427e8453089a1a748e4824729d6071c0e5838d1ea204cc0de919f0d761b742cf85c90f4212b40d784ab1b0112b606f80d519e612b465547a1989246b42ab8cd48b9346b4160c2c106a30d4406f80d31a290d4675e80d519ed0b0610d8c4906a22ffc7ab87f303f61d4c3d887a1066a0b042e48fb086a341b40358fa71f623eac1a88f549eaf3d7c1f48f609ea3058c09883289e9b15747a2c18b031e3342723c163215a4e0405f870f04820fe40bf8275090a51ec0918e4683c33cb420b81e102f62cdc200930f0a0d3d0e35c83269447155c6c784ad1ded07860f08f2d126e058c09881671e86288c34e802b180d3d0e0f083828d3b105c457889b09fa53b22a5c54b0a9e3ba20f0cf2d03c21a7279ec4df15b9351628c94a28cfb051c33e469d82c61a7449b813105ce4fac6a2891f923e0ca26a2c2e70d9e1bf427e86ba8fe72ffc1428d448d3b24dc77e8125166e05fa0f0c37103c2146434e4713925e1c620f0c417231e4fac45681e109fa113444d8835294d1a7644f8f2d126e058c0988157082e04940bf925d166e0fcc2009411204a1bac4c2930f28060ca435e850103f2147ca5190a7125e41d4389869d10a6203c75587f30a2e2b02778c96d23e138de71b855c9db73bc476d4e5785be545241ac3f907e60e8221dd3270cae18cc21d928704a21b44a888835209a2d2c2ea8e56943b1ce450e4f3b81421ae446e85069e73186c04c94ea9e5f3f6c2ac8ee88c6b195c20b863510753cb639c8ecb143b2c443764949943a3b0243eca2b06ce21f41ac894894570d9c5154f2b87be41aa515c3691405287628d8a1d14560d644d64a1d86aa0d5c4cf47f785be3c643fb83448d3b2a5450e869d14c53ca61ae90d706bd3c9e6a690f492631bdc4984f219dd6155c7ef4f1faa3a3c1278dd2d520bd3c16173946127d53bf604180871df304944434743a5aa422219ed0170e860cf2764cad315222c1450b86d92a2a0b7435d454da8060282231c54d08c53aee7648eba9de7070c117916a9d833b042ab85591f953bc62ab8e379c6e06246994eef848200b258cc55716313b7e17f83328c13500ca0586089d973fd478885551e15118e76f84631e193ae675c8eca8a9b152c2a7854d1e093b7e2ab85591fe13b6607888d49d973c542ab8ff69d93152c2a78eda9d833b6c2aa8ed89d773b742ab8fce9d73152c2a78f109d6f3f442ab8ee094fb29f45494eb399f23abe0d08e049d5714649134e158cae120c70a834894030d9c5004e63844a087410b8f1a9a9b02341d180bf162d35166a283e907ba35326f3c0f1164133766f38cdd0312398a753c15d15c93a8e38b884f202e1d0c7518ea7069e0cf44d14ea794ba48944ee4ea3a8e62a4274eca9112022a2a74dcb0512022be2528ca6b0a1e2942619cc331ae9321606f80d919093a6620183ff0d2536561fd8d94985702341f483dd18550e9654d8a6b074a28924a2cb0113b62a3c5168a1491ff25141d488fe9c8f079c0454e15a64211aa708d0d1263937ce024804f08d137ae106802c9b4f1bcc36b91272189217616f885c99ff40644874c2f985e285a500c36914011a7634e912899c30d9c54d4a9d9536)) (q (ReplayFast.packedGroup 6 0x118c242837d0bde1a641b68ffd0cd51a6608394bd0bde19ae906825b0ce5190e61c8557177917262cf859b00d205c4231843512d6172231ed4ab281515360918899011608bc2a645ef98da155c64f45ad80d2166c05f915f02fe16b42cf8eb906fa25ac9a292d508df10142378eb28b5b02fc0bf81070c821be48568605048a0904221802d0a8e52f41ca93428b3f01a42a3459b80d243d22a5c3651e3112b61fc92cc880b152c790431d87f2110a165c649127e532a0e6c66514c1055648194ca80d340940348f2d02aa4a8c25184a50d72105c0bc92d502f6118c28f8ec1113e4c3c0e6914d017a02dc01682cb0cca22e431c831d06e2417a18ec9230e0a4942165c2cb13420e0a165c5c309461ae435692d506c207244938597239e0ca48d08f3b03f226e43898853101e1fe42d5902914f20b2c1ab875b14410b2e28c89e6839b4c3c25184a50d721ab40bc817b2796072420b86fd0cca22fc0e685e50bae29841ec80af0b35073645f86fd0c8602d462e802d1e764f54928892283934b549438329039217942eb83d90d0a166c57b41c9882e0154235865d0d0a49440e08f3b12450556034846309fa059c0b186fd02aa0b2c0e6815500d2118c27f889f1e5a1bf418e81c90c7a0fc4a2f41c9839a3cb444f806902aa0c741648ecb06fa07248a68ec11e3e386c4dc835d0a321bcc1d28367146a2a0c54a86d92972125426f81d510a221b417d8f30874b0d9c4db435d99c20d9c4da835914650c76765837d0392453476089e123320e941ae41cd82aa01a423184fd02ce058c37e81cd0597232c0f0c2f1123507361c1837107060d840348155229a118c27e81570a3e3b2c760889f1e5a1bf48128f1f13720734a658853109e1fe480b851903c20b2c32e831d079a10149188cbc863b0c748c3440596960f4c60d938511350b2e165835314063a5c3ad42cb93ee298c53385c50eb507864d487f7136d07363d0884f0e2e1c6436c865114190556034846309fe147c7658ec1113e3cb40aa837d039a493c3668405058a0b2c45992d503c226e498f84ad1d550786a4781e0895b0b146288649058a0adc375832b0b8607e402c88c5269a209c41183bd21023ffc2d690b72972272453c835720e91016765837d039210149278d44880b493c28c8a2a839b01a4765815506fa118c27e81671e5a40940e682c51166190c96a859f1055073681280691d9605541be81c91d82227c0e688b325aa0d761ae905f13710d7682f887c839b3cb444f80691d9605541be9025059e073415ed0251a8907369a2846309fe059c37e81cd0cba522c1ae846a839b072415e82430e8649440e692d514563b040bf8b270622146c51f835506d227ea1e3c20f06550af65008a2683933cbc2aa85571dcd05560348f2d070607241b8815483c31a642a681e503d6226c04583ad078e10120aad24f0d9a0e0c1b0846309fa13fc0b181570a3e3b0444f86fd22ee1bac48d85c30bca175c2f382dd063e3aac0f0815502fe2f24092807f1ffa0af20f0c9b92996214c3fc922903c21d6c70089f283c3264c4cf89c100da26b20aac1710176055404541c987060dc481281c925aa05c41c1836100d2118c27e84ff02c6147c7658ec1113e3cb437e85bd0bde4f2409280870776086c13a86431372532c42987f90cd607842568b4f118a170c4b7466b88c6147c1b094cb10a61fe49e4866b0b8648a44a489c08cd70d84a0183290546186c32e87f30399086e2de821b0c1117be8128f2d1d5516f6367922a83c316f412d81e08b7b32642ac8c6a895b219c2ad8c6283c32d3c75e41cd96e23c242aa8f0e839301a423184ff02ce227c79686fd0392221c8128081037601fc8cc8dbd0c860e0c0e6865d1446186a0e6c083077640945368eab19a607845b841c9a312094c034846309fa40940bf84ff02ae3b2c79686fd039a3174232865d0cca117c10d8d4508c6147c1c18361204a3aac0e4871284371b7411891e4839321543b9902527920e0c583831b18920d84231851f1d82182410d81270e86021c09983bb039212b45b881a8895b19a45a781a88393213c80b88530ff2525c28c8c53039107361c18371267a05fc05d9025070601a423184fd09fe227c79686fd1ffa11ac0e6835d87a6226c1209384839b3ff423592e506c20734099815524a20c8c10d8eab1a8a4f248d68b0708c6147c497871310a61fe40f08b710cd62efc82d8cfa83c3078423a8669060e28fa0f0cc4b0a2e28fa0e6c46308d64b941de81570a3e3b2c8cc81cd0b861b7435d82dd03c20af66a287131086214c4278a790ff2405c78c92291411078660c884324150736231851f28060ca40fc81cd19a62dc45a78669189641442d7851914cd073660c85af2415072660e806b0e9a1f7c3d287cb17963ca41ae8b4f047a0af2034c1e100d24d9c0bd902d094a02dc251802d0d7205e437e845325aa47240e3832880d3078479686fd00d211540758451115e45047fe847f08ae1ab435c915f048e1bac960863903920164154838283932fec8ff4069839207840e6817f25aa01a475c914106fa3d0a034c1cd02fe072407b816303c23cb4229847f00d216f425684110dfa18e4450861b024a091c4f045bd85d6048c050822f011512b623f802b02fe058c1db81252702278483b938a80d3078422684fd039a05fc96a81c90822) (ReplayFast.packedGroup 6 0x86c53e89830a420b7c11d834321a221241a8901516090d4680a90f2843701a40518439017a3b747e7808304360b062558dc48437041c96a94bd2659078632080bf20a611fc24288850116079ca4f40a38106308461890f5017e19040bf810702d621d4051803b08861ffc36691e70dd5020e05e8083082e140435c90ef25aa105c28086b9123e0282041c06903c202f410d8439270622bc23d80830c7252dc1a8817105821a621a8c069017a078410d88af08f610e40418639296e05fca0a92d5090a3ff460942c19bda4a1c9844083915e105c280938301061a642528417024a05c40438085088607dc9878607270a3c02041cb4b076e020c23f9284843710e49c18fcf1dba0d4425581451b8a058c0b892d5024a323471c808701b20ecc0d891410eee4c3c3f691cf100a3f1a0f0c0bd03c2058c45a88ac83c301a405e821b082e140435688af04820784160847b9d1a14cca3b8ad2843702f420b85010d5a01a44578241043607860f181e1122e1ffc9e5421b8582086a1a8cfc109523f3a160c0bf27024aac0bf421b82ae086c1a882c088771ce48b340bda04a02f21f8c36314310b2e39c85da817b02f444f854683c318ec2d141c99ca605ea05ec0bd0a3e151c95186fb09f64a8c35c817925aa01a40f082cb064e4a8c25184a50d721ab40bc92d502f60d841b881c9016e00b437583290b8607e40e0820d1e7610e461783f11606277c3cd8a1887e310e44a28ea30d2e198a0e4c17b06e24a8c25186b90d5a05e437593cb0392100459b42cb8d5a1ce437441e1a546128c25286b902f24b540bd8635285e02ec05a802d04820c9c1b892a309461ae435686eb279619d40e440bd817a151a0e1ca850a262a4205ec6fd09fa16f405e817f25aa059c0838e070386147c03481250596509403f8085010e13fc37e81e107060cac19389e10522083ca018f012181078628f8157284a10e41f886c906c20dc41608ffd144610ec229861b0c3a07843318d8528662a4a21dc43d12090b2e21c815705960d442cf8ad315222c1458086c9092a1b6416f864906ce17e2165c2cb07771ce41c342cb820e049403f843925aa0dc439c8ffd18cd070e0e1854684370b140f6c3710705070e27e86fd017a05fc0e18123233207b482f837d22cd07b613a838d03da086a0e1c547017a05fc0838e0702ae147c03486fd09fa4b54092808507760adc16282d3268a0b041a8914d270211cc229844d074622840e182cb070e10ec2e19403230e090a21dce9b12023a748188a1285970df463341c38e06070c165836906ce27fa165c2cb03c10eee0bf92d502ae01a413a8383071a0dc437e82c104361c3c1a8c4eb0b92167a160cad3152229745828a170db2395a0e1ca9306aa297a05ec0bd0a8d050652e8a4f0a2a28ea05ec17123120d440e182c102c613f427f86fd02e2381c0ab851f00d20eec20f84390d3202f422f84390d32147c1f8814113a2492ca01891b065236f404291988283312c3bd80e1028206c43bc87db08f60fac5c243f194ba28bc52f8a5b0d820d9c33140bd817a1bf421883f10aa21b4221cc66b08760d6487e43f18dfa10e4a5b889b2a220fc471f83828cd729745178357134515468e7843916963ce48ec43bb815e3bf42a884eb0d324b941dd934d0d9a3b222a8c59f0b9210ee4ee835315210d460b8918900d202fc05d81c309fe1bf40b88e0702ae147c21d859f0d3215441a886650cba19ac275cc250a3a13ac53a43518d3231ec1a846999b8612a42558dbe86a3167c12992e508d63ff40e68350887701a405f8e0702ae147c2cf843b0cca19742e4866b9522285c58290751cad172628e835514e9154605f91bd077211be36686ea87730eec1dc8089255110ee03480bf0b3e070c05d84ff0dfa05c463d8c5d087611849728db318961dec183814306020bfc5bd82231b3232b42a88778887701a42cf825309fe1bf42358ffd039a3ff427e84ff06a20e849c5889a86a30eec917808723320a041c18bab0ef60c1c1548e6316810b0627f86fd1c0e025c32b82c106a202f421d873928c90d4632b846f0a110b0639c939483c32a3c52d936b1429070e0e1854683971b0c16f86ee838703c422a8171012e01a437e84ff09fa114c2268a1d24ba1a741d083511642070c0e38d831892072c25484ab196636646e78d891b66034c1f089e88397370c0e191ad048e071c0de844d08a6115470389b90cd621f40a085c903c2467c0e5919913c2494416045c9a75e3f621a8c44d09fe01a450e925d08a61bf4078845502e202fc63d8c5d126e2cdc20c919907b62d941a884a9095632cc6c481891add0d461a885c90cd736342578ef48b9346b45a890f717e636ca2cfca5d0a3a28f20d4d317035101a6812806888df03bc63d8d1688c709b45204405844e47aa034c06908de4b540bc406988de01a42cf8eb908c60df4202896b0b91118e23183828b931724321ce69032e38122e4c1850aae3a3a231c59f08de05ec2e4806908c517be78684a91ded118e2318457012a03c44b580cd054e118c32191c921e91726237859f0f5116b635983268b371a041698ed888df17240bf92d50b92167c2cd85ad00d219ac4b5817f08c6121423f83830a9a17bc2378ebb05ea4d74906825d1d42155c7a3446f820e52f4237466b8b9205fc2cf8ebb0b3616b4034896b1d72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c25a8117011a0e8c6878706822f007435586e70102100c5e384ed10f1007635b801d022e43bc050808d074615fc2c28d4d238204840f8807310dd045e00e857f0b0a07f404683a3003a2c5c09e8171218602041c68d0f0ad218042d0861304ee4834449813d003a02341d18d0f162e03c4040860123821f1c4168117071a1b8c0b890c30d5623042b485a1006e16049d08bf525ea08d40fc83830e520d8405990a529fe214c1f4880f0b36531487b413d803a15fc2c2813d03fb35340fa413d811a15b41c6801d0c02168404683a30d56020437188c10e5202cc1c18361178a343c2b48b1701e200dc2c081fd027a05e413c854f03f201344718bf5214a53fc42983e9101e231c65484af16ad153e0fe808d07461aac460823510ce221c2a785830a3223322c1c1fd011a00dc2c0858311c61b4c2a394bf17ee30ac6544887811a00dc2bf948314ad00761c6873b003a18042d080810e724afc4b09038803b18042d08081071a1cec371808d07461adc2c2801d110e028445a916b00e6386245acc7702e2430c87a4887803a0e3430085a10e7651c470c401d8c020e342d0873b0d6e15fc8778887003a3862443c0810c02221a449ca971741221e0bf861304ee02bc2364869811a12bc5b3413d827a050c5ab4081811a0e8c2bf86010b0a160c4348a4511260204443884b0b42343c93288ff113643d2443c6b7010a08c405093da8103224c52286ab0dd221a404683a30c0222d4932884b179a10040398081172609e444348b591261aac5228869011a1adc2bf85850b0643bc9378bc5117a295c44d83a9149e28f48a2851314b9224e52286ab0dd221a435b88b5109601cc11880a1112605e245ac869011a0e8c68790c3113f18042d090f4912f4ae48fc927c91274934443c72924e201a22cdc9750a5611542cd48698d561cec3744867808a010c5b7484980ea01bc248484387de4d52418c53f25a920b64168ba702722db2416c13702862dca33bc677298d20ae09c81431c11209e317897e90472d143d8454d8a9a2c9240ccd79031232ea402ccdd100a33b40ca8df6900b060c0c08cc48fef34a476947f59a3a3b123f9cd41168e3bb23f8cfd10aaa3f323d2c14b0f491f9601583b28fb709d4a3a827a83ef287c84381f68f4b04c4013810f24691e8e01980371ba51e866bd852118dd0a36328828c8e87440c26b46858aaa156476745b58b6a1a12389c02d094249aa382c6ad09a91c0e9f2802d03bf077c97e46f981f621ea377ce350cd238ea36ec6691a6d1b4e27484e70115177e2ef8d1e8d7b2c8c6cb82ff1b611a7612084a080ef190403b46998806088234bc879070919c636685e5225519ae36685e5130a0fec37543d3a822026c1e98dea8cc74cc437642638c4a0ae411c82628cb7377c2578fea8c8715e46d343cd8cba0f342ef85b8840f178410346358e7a42d22fcc6f705be1b248d9457b8f2e36da24dc49512610c5e32d8316883715ec24d883280a7107420d8053005917de16f85f28bb71ce496c45d38d9a48b22e4c0d725dd11f61f685d30fca11f22d1c36519fe20a21c7d0190a950bde020838e840f081c04d42218d5a1b9a10ecbf304423ccc10e8f6e81470bdc0518eea8b3f050473281a51bc5166e5cc818116f910660478285083115467718c068a9b08641118f528a4335ec0688cfc8443089411044fb8a322f5227cc8970a0d13ae11182251f3911fe7718327180e1ae4479434d869a458a23dc7f11862342221eca61047e496220cc2230f450d461188dbc85fb0fe49d242c384b60b0c21142f78146190a174cd3f1d0a065472142c188ce4d5c234420385e20c9a0f0c6b9040507260e481852a090726742818f19c9028e0518c0d1bde064c6f441c381ee1a1c20c41418332067c6fd40bd964e09b4011935c814f19e42cd40a3830a0604721408381de31ec46a407f96aa32da034c07f00d202342978547095230da03fc8e300d340940418069113e14ba034c0830ffa020c44f80a300fe05c409190f500d202f40f0920d20c20ba496a81650dfe1034053844523da47d498340a782460be423f8485019a022c609854d01424ee433886730462096c5ae897118d901fe04180a325aa05c40b28161113e02f403481c902820b0403f836d21fe0bd435786b905ee00b409293e5010e500c928865f014e070c21e89c283874cdc4a1407f858201a405e8083113e028c96a81c902ca0584092920d00fe2784066867318263a440e18b0085f731b45a98c4c858301a405e8083113e028c0b892d5039250940a0c1571356050416082fb06b23b7471c818b1f760db49b78a0685f72b4c55d8ae50db2126420484f90fea21548c88709140d0b064ee89cf0a2a26f210dcd3f1c86062477541c9a28e020a051c0bd0392028c1608fce83931fc404140a38106227c051870900d248340e18a5d0d922c1456986d9092a2b940ab90e5017a35248c8884f213a13e42fb883105f60bf46dc41c386b2144c52740a382fe020c44f8e52810702f404180a30a0a14ba051c0bd01463b740418e7f02f24b540c08e38814702f4041817b014601a42828179241a070c1ab8b0525aa3a9c3d48367250e0dc474240a3817a020c28281c88107086c05183510efa020c6188c21287e21d40918f1f27d6502c8f3889286a3020c87a421b8146020c0ab80690872) (ReplayFast.packedGroup 6 0x1d644a980ad01563e5420f825313da01e2059c9311d8606cc4a2896b1f2205b469e83fb12b212cc0da816f190e1da47128daf026a25a47c48bf11f1e0f7c1b68d1b0166084c5e0854c86db40fc921853f070a43d4327836d186125ae4988ec302da12ac6d7496992623b0c0b68daf09563e44263895992623b0c4a28b311a7924fe18091fb1241248e96a924d123f13142de49178116100c7ca4769927e3e3c07a89171b5e052c3b4810d02de01f46438d1b01a2247c7bb8c870096022c1098f71070a04fc491830106461ec43d991fd1ea61d4c8ef800d095601e40ff8f91046247745c04769922e36bc3b4813f1ee11da63b48f70923f0ffc1fc94b08ed339e449f8f8f12b21da43dc891f07fe10047c892e91f290ace37490010565247e0a5804b127e3e3c07a808b042639e44ac87690f72245c6d7891f066d256648b8daf10423dda49fc9171b5e3dc47bb893f1cf220843b487b9124524fe0b78c87122e36bc03e8d1b1eee4c043ab87b51ee2248e09f8301070a248c197443d84ea2f24302843c922f3dc45f8816d020a0e1491b817310de0c8c6438f911ea6153402289171a3624fc4ac8d9f08a21154159493f87d60f8449f8f8e922f051c73c80d111fa3e3c4ac8917033a3e4a4acc14700622acc83548fd81a200c447e930092a7089c5a14945836e25124a4c19902da39e24a2c9311d85250e6cf92de927f11447c4493780564d2a499c3df17bd24c60d6838c925f16f492649238646153248fc3011eed245e1f0844d1f11240e066802d05022de247fc5110a3a2ba247ac82d0c5e4d7a32cd2870896196405748d581b2034467c4743825a1d0a452c93b0a222442327c44523da47d432747c586aa0d5c4c746638cc615d23ccceb11ece061c0c88e7311aa342a3a3c4590ff5005622c80148e5722c437347238e8e1482390c72112660d641aa89ae8e432a244e9835314a518b631688ff0f32097a34bc6cf1176465a2fdc387071a0d84611443f8096433a165c4830c66104439c82cb087e2294a74853f1185125e0ae84970a6217ea1e9d411009e0f4a18bc6970bba2aac39089030e5e3efc1b9872323d20b9c96a83168e431c8455386210f8a29c451c85dd1556240ca1e8a9914091c862ee8aab12061cac39047c58bba2aaca8589028bbb17745538621120606dc3e288f514e2024c502837112b123d648186f5836e1bd23e2c903036e1f1437a8a708f8b1774553864912060d9c0288355137628e49f581e70e761b3c48188f529120b4444086e88bbb240c48b8a710f8a0d5c2ee89ba8f8b245c53887c5067e2a823e2c7c51205245e481873d036e4612481d0251205201e295836706aa201c1a7883f109e403a481caa90a322a8a480d18906e23c6a34bd025155113a639c84e709d21a5a47fc62d220d10ee367873908761b9c27488e091e70914777442d886610b42c248e3841e387246ac38716d60e3233bc6771b35231e3578324846b1b3c0a0c52120bd028e051823502811bd61b589588cc7198c1c646a3847a45fc35186f48cef3ff46134015802a19da0fbc01503ed020e00a80828e4f005439348b5802a2ca2459c015296d029e00a80a6914b005470a48a1802a31ea2dec0150b79103e00a840e85270054149489f802a379a2cec0150b39224e00a8d64910f005462e4879802a2dda437c01515ad21a600a8b1e90cf005459e484b802a254a420c01513c920b600a88d482130054084460d802a1832218c01508611fee00a948a86f300541bc47c7802a4cca352c0150d491d4600a93348e0f00548ba4659802a196235dc015264d026600a80988d6f005495e4113802a044a355c015258119d600a930c8c3700549204613802a475a308c01523dd180600a92088bd7005433a430f802a0c3a2d0c0152391027e00a809e8b3f0054834459b802a42322c2c0150c35160e00a86ba8b031884a4b457f847a435a2b6c6490c9a2c3a2a7c1a51bed148600a92d689f3534493e44ed831e38a225ad44b214911b61738328876b2d6c9be43139c4e431203fc07f27690b0e1618e030322063466842c39ab23c3213cc3d51149050605181410b3e30346f442779866363a11ac1930b3d072611a81c9033e064c0d38cd8839308d40e48e69033633e211ac23504ee2e6c7324277830e064466f423583923baa0fec6af0dd1072e1aa81ca83eb13e442041f18dfa22820a0c187028107460548520827b04e495b4117885a0bf2059c0410625023637e8ac881031b1c3a840518c5a014200ec0db0585005693d801d027a0e0408b813d003a020407a83ff0ad6180404683a3002a05cc39c8b92802b045c09e88e3076a020400e856b02a6137430085a101ea11cc0d686130d6e15fc2c0858521de00543948dd1016642b40fa8bc517ea1b5c0e884390a561fec52841d1811a12bc5ac413d803a045c0a9808101ea0ffc2b586010b4202341d186ab007a1b9c2f58b9302e621a208bc01d01021adc35586e9148a212c116837f0649020604088e3011a0e8c687889e810306dc00ed27b003a02341d186110d6e15fc3008585027a168404080a1234a110c70c408181024934518801c8103020408b801d011a0e8c0f881d1162e05e413c8a3083e3007409e808d074618042d08d0f11c63c9c459413d8e76045e00e86ab0dce12d408b8081009211b208bc01d0d56)) (q (ReplayFast.packedGroup 6 0x124026826108e6007c037804f0db201d4310801b056e01ca03ac01f009e1b64037826108e604f400d82b700e904f600c80710c4622448af891080eb0064026804900e70dc4157401b8c92372a00cc0730a2601cc03a862104c211cc00f864900de013c36c90b710a61fe433780130032521444e82b9228e21c200cc07500e6007c13084730c4201bc02786d9216e214c3fc94970b86004c0db801b00320124025813d02d61ea42b28bb8827b004c80e86ad17b501d6039801304c21204244851d121901ce038801f11561944037804f0db20da438d884f00e623bc80b885300260984244897d09022444311804d00961a8c49d901d0d720ca2039c01304c2120403894851149013e038801304c201cc2b2804e80e7004c0db80490096309c1618071124a004c13084810a6e0c5c28a891880e3004c0db873712e901be00f85330a3e004c4c4870d009d004e161801f06060dbc09e845b0092012c1618303003e1c442a3843f06ce01cc19c807100ea01bc00982e90f520dec1b79025009a143c0ae892519ca17cc7388def1cee39ec172878c88b70dbc18190250cf510fe18190250e66236428988ee86df0b0c48e801f060624b429684992a4e252c32685790db240944ab804b263625ac46f88bd0d8644a2181d0250606255c36082c3123a125400f85332a4e252c32685790db2511c4b588df225222f2181c519003e0dbc293902504c2549c161847312e615e432690c510a221543f587452a52137c2ae801f0a4e1b6426084df092a40940248189288e25ac4778d25119a34cc18191288767187ca50436f8586409438a42c3aa3e0b0c0db901f1cce0984037807506dd0b0e1618019203e006c399816a85870984024804b07660b0c5dc43b38a7e0ecc3808e66876714fc812867e86df1b2c318914509210b0e2b48565087d04f629385231231013e1308481009e144c28e801f11f254ac2ee404f924a244480f8968803f007c09e848104c1007e130804f027a15a42b78565003e0124025807505860ecc25489330f7104f609e895d0a3240944c6413d809e1cbc39686610e3e3b8a027c45b027a06dc027801b00320124025853d22ae150c1b7816b0f5104f609e8975131a217c130848108b504f622d82610ad6159c21f8929009e012c09e95131c9e12dc7f7413d809204f422d82610096159c2b58e5903463fda22dd17b08b51d6609c875888b72574130845b0906145c48a485f8a3a245222dc26100de01d4248895308b509864b78261009601244a281b7184e14dc0248945009606dc42f807300e201d45dc806f06d6004a4bac07100de006c350909128f23be24b7c94522e525ae026804b08d925a6288893a92b34a7c8e8881092a714644ae4949809a0124a2a49458e521cec130467f8cfe255a48dc49d0dfa246a406c17b101a05fa4a1d4311fa9184e2628612926737f40c8818d199524c607880c085db1b3c1768582922f19041208584909302fc65846618092013c6f9866110911a763208585048a1a72467ca9b14d60d4c4f548c98d925032437c6511c651ee616184a90ee33bdc6a381891c911db643792d48ed3050c06f894e8b232ed4623859089773b5473e81871f690f5611182270cd9026672281951a8101ee04c807a865b098443b42cb8e463c1210ac739091a0b2c2a3420ba192083c7fc865f0416092c1ea88cf119204bc19641d18b2e249c45a413d9a56012c66b813d0eda07443b48cba83a3012c66b81d102e605c467e818119d107466278031027a013c6a7801f097607443b883e307ba35846a591e725ce341c2c382148ee31db4026804b1a16086466b8139064241aa25dc76d027a012c66b813902da33a4081812b0ee21ee482384ba90b305cc1c6476d8eda32ec1808d388edb0be4a3844bb832e02cc1bd8d42827b12ec09e82f90096013400f832928e21abc65d86e7060a1db468391e71a9504f625d8d57009e353c1ef804b009a0cac66b8d0b043204e4190813d06521edc1738859122e1d3a3b6cd57009601341958cd7009e353c685821902720c8401b876d027a1edc97b89178ba236941bd8cfc8edb00dc0278d4f1aae0f7c0258cd7009a0ca468582190272006400f83211a720bfc683906d171e2cfc6d2826d189d12ee0278d4f0096335c25c8d5b00ea01c425984bb238a357a10ac04d1a1608540258cd702721db465d947105f24a3c94f476d860a1da63b691208eb3086443d464f8cae49721b6c42702e902ce4988ec30ed238940598e7917ae06647c9845506da1d5c3b7864e86db02cc73c89311d860db40b98c870122250c7c7464f816639e44988ec306da05cc643809100621da45eb80e7029e38947b8813903323e4c024804308aa11847c78d9f1f1224cc2149359015a3e443ab874d1636084c48b436d92623b0c3b480b317ae389473c81971ef63dc40818daf06da321c9438f7705520c042a691fc86db36bc4988ec30ed202cc7128e791ee2040c7bb8301036647f46d789311d861da40598bd71c4a39e40cb8f7b1ee23ddc49087670eb2039c02482130a9a218c113906301160aa47ca8253254217641a840b392623b0c3b48e2501663e4c0d18d1b129236bc02484ab1a7a3e441fd895909b62cba059c9311d8605bc6438f770ed238940b68daf026a00cc4b48f891a7a02cc22a8d1b011e03447b889210ece) (ReplayFast.packedGroup 6 0x1c9c2d386cb14f22b84576880715d50bde1f1906c850b323c1ce817d073a371c08784cb1f9213140568fd5181201f469c81a71f7a0c8c393837b1f3e3d6c059854d027e0a1417b83e30dc23f5a1cecc091245043e087923686eb08c4809410f862a3a040568fd50222043c07389f106ea0616857852e821f067469c40ad821e052c9538185015a158c26492a50e0102b6056839d10e2323a1cec10f02e616c215fc4551f9902b67e8810f015a323c0b987ae815b3f440568fc909a20e7496a80311f3e3f440a3937110fe118430692e51a721d2420f9340815b0614740809100623e7c7e88147021e052c9538c09008e0f8415f85610e9e1d2c3ab87670f924a040568253083e24bc6e3937125724fe479f82f9237a0ee49258fd70b0e3d6c2d385ce857f3e7c20c860d26e1061608792cb02da16c2087cee1021e06142ab8fd0830b3b8443a8c09029a4b2c74082bf0ec211846e392b3254e3f240138021008e3e7c0c288971f7a3cfc1918727053a1d042a68fd707c6379215fd2cb11223a02087c10f1f9211840878fc9057e3f441ce8ee108b221d419092d511110afe0878fc925963a04770818308c234e2087cee11812011c446814d25963a043b08dc700663e7c0c1818525664a9c69c8fbd004e00840878583053a02cc3b482bf07c6404c3a08fd69123536c69c488d88b24b547e883e11dc2011c43a88899b8e00cc7708fd1028a4dc487b860d9f3e087c30647af8956371a306c7af1e7d116622c84c90b63371c2558fd08b273cfc45a924c88b31334604892e883305246048219044e087c7ad8fd71e7e17c4306439d87d611347e641159a723b847cf80b3181202a40c18c6712863a0408692b31fa222247ad841904a601e44468fc92616134404281491b7a0e74043845923120f6408a8a1f0b62164c2c2439d80560e742de81ee911b0a14111814307c20bda444cee1031e0c8c7de481f852e207c473802727d64e82442c1991fa9220e0578c0904d209c4355488188aa3f523b5d2b70ed620423d7cf9f1812086411182271eb63ddc3d78fd690ff011c190873388c23f22081c1390086087c01a81cf02da05cc7408c8f020621c43ac87491eb643b43998c6490e30374068887090ef32d4633487581c2034c438cfcd10cf115469c48619faa217e0b681991d01210613785931ad520ee07083df25dd205e20084850091204e87688128f7308c42cb933e809f08bc027456b87fe15ac4f140f1886a0fe4078864f11ea49723d7d1e7005221023d5c09505391ea6119808a8f1b07449f547338456013a380d2a312f118d614c93448c67175c380448f98be313c0c48c6e8237161c3c6811b0c661ccc247840d278e42f45a594990c6a4a1a399c11b0a26142c91d8b048237409408d85130a162a7c37a8b048e631464537415fa04a29ba08dc11b204a144c537411b823640943d4411b8e661e343d587310f1a0ce42c389811372057c16f841f0476510408d47aba04a142c2898b0482bf144c4f7411b8476075430f82df10021e4c3d5910b10fe464ca71830b1316172c2e6811b02bd1cce399878c8f53144c58a4733a04a144c8dc87a88c8b40944c5430985be0d548854265844e37920afc23b06a60b7c0ea862b0d8e1d343ab815f0c8a09943ca87ad1bca0c22322c7330159057e11d835305be075431586c70c8a1ebc0af80ac8e670d4c04887328f53142c582478d8a2240942898ac68e6f4094563473384760b7c32283430f861e742579010803f007c6a8855919ed1cbea2d83671c211cb6a1f811302f10e3e24080ae827b04f439d9025140614744fd8513036e44fc4fe413d93fe409428c8a02817302e409e42ed871e0bb2395c51f071214ba38ad3cf02f51c1603a85bc8a1b1c14226850c8e2708a419547118d9e1482387c1e727d51c3636b82b48e070d9c02847018d9a2f6a36ac3cd09dd03b60d980ec8da70d5c11d862c8c7f179c0f591d882831b3c37f836b0c7e202c0a046a38a720e22274cc851d7e036c63640eb8c1e181c075809e86970d2c98d9185029620741b59147036a1c241c2896d17cd0d2e8c2931b06d60bbc1a5831509d21594376469d829a150a34bc14d10cd0bb632894d28027004c176467f80261a72105c013041519ee00989028cc3004c395463f80261a5a274c01309d110ee009843a8c63004c4794623802621da2f9c0130e05177e00985de8bbb004c369456f80261c4a0fac01303e911ee009847a80d3004c034456980263422046c0130119159e0098b2e8373004c0dc4565802622c22aac0131279150e00988608a7b004c31f403d802600f2296c01311c1148e00988dc8a2b004c38744b78026232a250c013272d124600988be8917004c45d4489802622e222dc0130da910fe00988ae86df004c456430380264ce2174c013114d07c600981f081db004c07642e58026122a13fc01304fd0b0e009889a84c3004c44c413d80262252045c013217501d600984a080e7004c446407180262212037c0131101013e0098882809b004c41d404b802621d2016c01300590126009808a803f155c2aa8cf480330634678401384c2004c03880730e660064244897c803301cc00c8013036e007c0268049009601bc4a482af0e4a23ac162815706ce222440b90d110ae013a037c3710031013e00f804f0db201bc38b40738032))) (q (q (ReplayFast.packedGroup 6 0xe04812811500fa0dec16282d3038e286454981a906c61b3c3be82e7182a48dc19286130dd1071e0a58071036e04540cf810502e64b54926837922fa061c87a419f858a0dec1c0817d04da044c087407d836e052c812811500fa067c03841a994322c1452f8b0300da2a4a0cfc10d062a067c80f8c20833f05bc4b081878c82012c18e913a82770d8c1aa8a2881cf1a5451b407d87020dec03e80e7064901f61c08013204a045407981b7029605b48c48439137214ac0b7807d021a055c093837b035a0adc0fc8be724960f6c09b82cd2716083c14d813b19260d741b38625030d04ee21c89b90a5604ec056835d074a0d9c310818794f21b5c2d7801b077a11cc196413b8a56269c4ce90c506ce06a209bcc3b064221f46e68fa5015a3d046498d43027e087c4c780c520d504560a580f306f60bd43fe870926e60bbc18a832504562f9ca1d83cf0421044e1b383690279043e6e68fa51e82225c74441039d26377c7da88971e9503d614c89c681cf07f4357853d0dcd02b635e895e813717943764091817e09d447b94ef07f201c2039c403134901ae0e385b4808f08640df82ff251e2052009c0471fa2004c3d74047807a01cc77082850a92011c71e80131b8e04d4019804318ce06040c58e811f7a2dac059839d21ee01cc77080471c7a01ac7e6818d1faa319c1ef873280e706dc01e404f822605aa01ec03d1f9a011c71e804f1dc2319c0c0818b1d023ef45b580b300e640e41ce80471c7a3b840c68fd5098e3f241ef84b31dc203840238e3d0026371c09a80330df101ce0238e3d1dc2062c7de8c6703023a045b580b3031a3f540098dc7026a00cc7fe846105523f247ad82170ba21de42ac8b7a809f054c01e8fcd0026371c2578fc307f6278c048804f01ba038c06b8c8f1eee34e4039928681230fec0a980472852039c26d8048809f004c6e384af1f860fec4f184b3007a3f340238e3d01f604d401992ed1f920f7c306887a807b00f40278e80807b01ac04d8fc302de323c048803d12c2107c21983ff01ea054c0248213008e38f40098dc7026a00cc0568d392852034497f84c70eae3f243b291eb0c520dd47eb40ad808e38f460484552486115c7ea884b034a3ef204dc013095e371a048c3ff0d9648ec84b932f00d73b840238e3d18ce0634440403d807a15ac22a804718cd00f67ea80471c7a15ac0c68ee0802700f409b80131f9a013e0238e3d033206544338fd4802700f400980e71a72061c7408047032a38f2009c04f030e3a042398013007a01ac2b181731226323c7e18445159a024406e83e525c20c5c876803d02e6323c018814f008e38f40218129032e1d247de821306f60124059840309d501ae023819e809f04547e883eb191e037421484730fe2061c74092dd0eae1fb40238e3d1fa204ec27184a901363f0a009c04f002602b2027c0131f86013c1fa8fc907220ffc7e683db007a05b474084b302e6323c048920325c1013e01e816d1d02004c7e180370966011c71e804302e6323c21581991faa043c4388f9f02064b7409c8f3f0eae1d3402782230165004e01e80471c7a01ac0b68e810026158c4424013981200f4035816d008e38f481f886102e6130c0098029072e4e8428386cf116a1b9c29e8275056701e4906401382e60fec9d593bb16c21b34735935b02120c0c209801280d7011c035819f9faa00f442f8e3c830f05b401e413782da3a02035c0471c7a00f40b68e8100d61fc40ca886680d700f40b68e81022a323c0238e3d1fa212cc0ca81971a723ef401e81370062011c71e813b0086138c1bd87e708aa367c306806a826f0fac15f411582e600f2087c3e707ba3f442638fc8807b3b8401e8e81008e060471e409b9fa2011c71e84b30972026c7e4403d807a3f4408780471c7a3b84021855702e2323c018818b18ce3ef422a8b6b1f9a02cc1f58114807b3b840238e3d030e00f47e1810f181205c425385bd101900f677080471c7a067c087803d0abe3f341f280371dc215240238e3d008605ec0c58c671f7a2dac05981158ed23e7a01ecf9f007a3f3408a8151008e38f4770813700860acc277891307ea100c7e18fc91fae00dc212822710750ace770803d1f9a038408a8151021e011c71e81370086131c27381811f923a041ef8171191e203401886cf129e1b9c43b8f76807b04540a8810f008e38f4770813718120ffc27784c31f3e00f49d08107030d00f60a882f90d9e22d401e80b310c6037c85c411582a23b842ac8fcd021e0acc647880d08aa1b3c01e81148567011c71e8ee1033f05c40c3c1811d01043e0238e3d1dc206347ea40ad9fa212a47e14047833e3f44023810f1dc202b47ea818725863a02142c0e1050a3f320cfc4dd033e1eba04dc8c32002473c372809a808f011c159819f26e10ace05682b3008f011c0878ee102863e7a023c4c50772132c7e48047021e3b840568fd5181250c40c981871f7a3a043008b6b1fae02cc7cf83e301be41ea1dccc09006600d42c98dc6873b088c7cf428581be03640698f77191e34e42408882821f043c2d8819fa2ce4932087c1b7021e132c0568fd5050a05bc740839d08d24a1c1b8819f1f790e76056810f098a3f54142884d02de41942698e8109e60e746e380fd0ffa132c7e48c0907fe22a41098f9f112e47f479f822f045208c41c28f5b1fae) (ReplayFast.packedGroup 6 0xaac152889e84d72e941b08bbd01e23bdc1358123095e363a135d24b04d6071a037c047057e01bc75f84e901aa0e3c67c422d845a08c47568ed11d4208543b542a7812a0ab4153889e842b0854750406f819e08cc03742af9d421d7c10ac2af1db9011e15f80cf177a011c46a8cf918da035475f8687059618dc134827104da1a1c2008b3724ba412410a42cba9c202fc6ae4047859613a494382cb09d23afc12982bf019e2ef411f8ed10e0e115c22588870bd63a8476e804700df01bc31b404780c208b40238eac85970afc5de82cb0c821aac16a82be85970b2c15f42d5847e03aa165c1c304660b9431b42bf857e0b2c166c2c51c190b2e06b8f0701ba31b40578f1501ae383415f82a11e0e03746368bbd052a10c477b86e309523c3215fcf0701ba31b494380d685670b6c158c6bb015d0abe17f8ed081af354c78380d719f109ee0048ea8849317a408d89d4841b0de438841879d0e3a0c3348e7481e71074016407b8cca01ea02dc13500b5017e118804880bb048c024405b808600cc6024037806600d4018805f00b600dc3d18c571b42017445b81870b0e165c6f080f3083e10d46eb904112a21b24289847d125619a405f8873288e1b4c46d40f3806600d401b8da10f46061c2cb859900ba00c462b80bd01e61a4c327868c830f01740198035006e36840188c570f46250418d8da3030e02f410680f30d1e378432982491ba9061e02e909112a20afc42d40f3806600d401b8da10062315c3d18b69129a49746b183fd0b2e08c44f692cd0bda1974443405d80ba23ec350851d12a1017602e8033006a00dc6d0803118ae1e8c05f84350f72358c13d405d806200cc01b8c570f4600d46d0826d0f7223a201bc031055e0acc36782f9191200dc64b81870246017415880f318dd0ace15988b7006a00c41578c7d030e41dc439801306b241044a842b3a04a2544009914711e10abe15982ae857f23c4a23851312550ace36782f9030e03bc01b817302460ac47d48efb00bb016c02e805f21710ac63d486e6830f061c157c8b7002640944a888f106b2451c43942858312341a0c3c8590d9e00c401b8c97071a061c374427b8d26253210bc7c109ea0d0a10ac6b520e5083649b92c684130bc4a2841c7855e43e415841b9847e09ec301843c8353088c10c8f4e833f0274a1a94df005901fe9da8b55194e063403f419993561d543238ac6830f06dc1fd89e3203e0fec0b68187207e006c62f8c6121ea06640ca85671946313c735845d08aa1e9c63886e70f720aca0c3cb351245038e07180db1939052e2e28e2e813f195c04f413b8e720054812838d037215943768e99071a278c80f834921e904de25183a0802b195400a412f81f60c6208ac6af0dcd044605f8186821f1e348c4410b86ce125a073c46501cd01ee3a8807a82071ac433f40eb8c2e03aa029c053070903f60a387ee811b1b3c04640f588b617ca073c0e9112501f636f810880d737142578fc0802b1ce424682d7059a0b6403e81c70bba1ab435786ed0a5a1d0c822812d00d6005426a407d81ea01f439c82d705b2040c08595210d5e0ca40738735103e235c98840e780360b4c16c80e70206043c406801b05b20b4c16682d701fa178c68b82150bf9043e07a82cd003605d494387391771042e081801b05b20b4c16682d70e7203f42f1834b091a14b434386e102a2234c39682152282249ca74410380360b6416982cd05ae01a407ec73901f903d639c82d7059a0b4c16c801b01ea03f6037866281eb006c03482d905a6039c926801b258605e2073c5e30e721234367843b059501f639c8053870e006e1c0917301ce01f400d82d501e606cc024837b20120cac98a8381002606dc07a870b01fa0b14104843900a6142c390405382c60b0c02984a311ca1ba207ec38100360dec98a82d501e606cc024807d01ce03d4385816f07b640241958013248603f49258137137103f61c0837b00360b5407981b3009201f407380f524864c54385816f065606dc07e81c10636239c13785d9205e44ac1d682c321e903f698a870b005e4f5c04890f502ce058c121832b041a0c9c2a886b9106a0f2431140f58656271c14c928702f9039e03e81b306f6006c16a832b0b5a4c541c0816d024a042c07a8a7e80fb0dec82f801b829603cc1bd80e700361df49f59237045e47a4024807d05b60f3c473407d829603cc00d93eb045e01240db877d246e0de41bd91e901ce409403e934721e901f61bd801b23d20a6c14c93eb0382052c079822f036e1df4130886b0659006e07381a900fa03cc0db814b0702004c812811506f60adc4dc852b01fa21f41b382c9059a0d740878027020a04449ae8103025e006c2a385c310d640b47fc8c51062629e200dc111137214ac09791e10a8e29e481686d718a2006c23a838b1c0226b2087c14b01e60adc70d938b024a040c959930b1ff229e48628853101e1fe417085ab118a07e430e8dc1118e128207ed24d1d123e946e6810f01fa0c048fe924b04323d72073c14b00e206dc81280e70efa4fac8be923704da061c1bc90f481cf0b140d4807d0702004c812811506f6039c08a924d033d039e10b873101ce3e94180924d1b99039e09d80e6842f146454f41a9836e0e040099025022a085c0d48438842f03cc1c086cf0efa4fac91b822f038f177437441a9836e)) (q (ReplayFast.packedGroup 6 0x92e6908d0505fe34ba119c39b005908b60a68520842f105c33284908403080459d414b8dae052a10ac2390f2e108413142058dee15e436b86a70c8620cc10b417783aa1e743cb919302ee170c8f0813c8403075431586c704760d4c16f87c30f821e743cb87ad20224434a71803906160fa41118de483cf059c27e882f04a1011e0238df719da068476341d99f6612ac6dd41cd982e16e20cfc709232e1ff483c82f50c32093c0b0819f005a0f4423840f18d9244a2075c36701bb05742fb40d785ce0dc49ef4095979e45c2037c26d1145018e32080bf02f605f40d9801b036a02449f4860508860fe402481e703d24ab2030ce291d8e06347d1404797c606242764025804a035c0378e0d008e09b404a8b2700c2018c0678bbd1da2037417c92870532103c756863912fe4adc3be802b0f621d4c33d40dd80de009406b80951c1a011c593822f04da033c5de9077143e07bc31c82b3004e1adc8338ef709523c3425793a11b1d011e01280d700de025406780cd008e009416640bda50e0a5416382b0808f009406b8e0d05323ab414a82a105023a8403780471e262ef40578431045a3bda041c15100e1009603780cf01e2020c05a80251d7e03540668cf8804b2ef4078806f017e09a413887c71dfe09b475080251d5a08ac812808304a6011c789806501ba228405e82fd1dee34ec1c8841701d623fc1d540eb80ca018c3e987d10f0a1f5c0ec83c3037a169410840dd804a3ab411580f100de02fc04180dd1dee0fe432e87e5042103765de80f100de09a413887c71dfe020c0128ead04563b741368ea104a6011c789806500c616241c8865d042206f40ec87870f021f343e583ab0a3a08541af408381e201bc05f80251d5a2ef407581711b1e073475f82710536020c25780dc839b01bc07581711b1e03c405f8bbd01aa33e422581cd095e507c77b40eb9cd23b7403780f1204a02fc11f80eb004a3ab40238f13177a080475f80d519f20aa4355844b040a3bac80381cd04e6497419d8ea11dee16245458a950a3629da102c179004a3ab406782a9090e08140514201858a03c60788cf901aa3afc0128ead00de03ac11588a3052e2ef414d8291113e025c0e440f1804a3ab403780cf177a025415280cc81d701bc0758ebf01aa33e404a80f1090624c2078c06f01d63afc06a8cf9177a02fc32c40bd8b0e16242568ef6804b03c467c80d51d7e00941448b2d1dd5029e136822f2576228c053861b0d0210d47794025804a03c467c80d51d7e01bc06780bd040209b4a804201808e3c4c75088110f161dfc1008ef70b12085494f42019d4220443c887df0f161dfc0788cf901aa3afc03780cf086a0fe4119827126be161c1004233819e01bc1fc84351d4203c467c80d51d7e011c0328bbd0466113c77f952304fa0f0a119c82d0106094c96685871a2102f60788cf901aa03ac75f40258cca009414080f119f2035475f806f017a0fcc1fc8ef7049609b495d8470817b03c467c80d51d7e2ef403780250502011c06782331dee092c1178bbb0092168405e826d291d092e0238f131d420854220423381e233e406a8ebf177a01bc0128281019e10d47288587046620b42cc82ae84670a0413682ae804b011ca91844f0b4a011ca91844707e60a040788cf901aa3afc03780cf177a228411980250046092c05b83d90c3618441358201045e4d74a47804884030804750426b8b0e0fdc43c423381e233e406a8ebf008e548c223806f177a22841408f1312624c1444f84371dee091c35491a51d4208b62c48201842a2562078c0f1008e1144a9140f180de03c494341c3a04a2fd2078c45700de02545de80f11d7e0a5444f825304da3a8410a882481e30a04768806100c603c208bc437085e02fc35b82da81e3208c19a406f81e201ba06ec1171ded01be2748c6d11aa070c02c80dd1e0e01bc2a4806100ca018c78a915306fa3b4419a87bb0fce138c25984ab1b1e4b5419541c398da235427480cf058a3ff40bd406f80de13a463688d501ba3c1c0e18ead04a601845de8edd04023a84133826f0d5508060df8edf1da1070e2748c6d11aa0a64037822b01ba3c1c2288253008e01845de8ed11dba112c22b87fb0b723a8410882ff037a0cca037cc6d11aa01bc06e844b1e0d01be63680dd1e0e23542748047019e01bc0e1848305b60164228822f1d5a3b447509523037e0184031878303fd070e0378c6d01ba3c1c2748ef101e313a463680dd1e0e03ae3448f1480df31b406e8f0711aa13a40238f1300ca018c0678bbd05020a6415082950d6e3ab430d84511dfe548c0378aa5204a3bdc1e092c50b0e1f743e485ce80df31b406e8f07177a10b477b8c6d11aa037478384511dfe011ca918f1300c64b143ee878f0401011e5de82bf0802011c03780eb18da13a446a93310d0e08cc0e1829905420a54228844b282647fa075c06f008e0afc5de80eb1dd603c475f80d519f20a9c94340f1a5764cc40e18437052503ae0238bbd057e01bc95d80eb266208cc0e184370d6e33e4078869d1d5d03c615f804700de2ef407885ee81d70afc0238bbd1d7e035467c91bb0d5603ac15f822d0d063c52116c2bf08023afc06a8cf900c2011c140822d177a0a94756806f23761aac30780af083e03c477b806508a23bfc8ff83910b0e0eac3e9878f102209ac75042a5812a) (ReplayFast.packedGroup 6 0x3a92054c37d0152322400d8ed501c602cc3d58d2b030639f4965837d015232240b881d881530df400d80a901b6038c059811500360df409a41159daa4b2c08a817481673b547da84bb032202ca09aced50aae3eca08ac31f17fa05243b68fb30aa63ed4213867481b70df400d80db01c738c476a94f503022dac73e40db86fa004c00d8ed501b2038c0d8877521da036c12980a917fa0dac08a817f026a459c1f9413586fa004c00d8ed501b2036c12e8f35045e4b545fe814904e2133449741158eda05fa071cbfd028a36746b6876d1f65036e94080ab1cfa023c059cb6b1a5501be117806e816320646c94099884633f203cc6311ae501ae05793450705016e1ce82d503aa057a01eced51e2219f478b4003836e054c00184ee8053036c5ba401d85da0a82001c03d003a06d404c81b700360f6c20183ff07f60fd4014816f062a365402986df000625e427f8167026e1542001c05b19360f040b393830ad2230403c806b00063db4710812f1b5901e662a84af1929000e00180db04b620f405884310eae35d472d8e2d13f2393202dc52f082e0b02014c153036e06d41ff83f50806007402986df00b644cc01480791e861c0204dca490a320ac203cc3f507fe141494283c080e7185437d9524805308b430586fb0051016e00e8089079a1e94121403d807e00761b9809900b60dfc0db801d12ca278c13f83fb04424a8c2a3852f0cb500760db837f007a006c059805b013215ac4f183db08060fec3d180731f5a3edc73e8c89044a19a400e40738166038c1118073060204fc19b87b30f6e1d8c3a78005252101ce0598d7d1ac6007462b405b836e0dfc02d8315022a0ca202dc371036a054c03981b702de490c02d841d13c5016e04c9189062a06dc0a9816f06fe06d400d86e702761b3404d896513c6071410e88d707b60fec6ca8c3b01662d9403c8ca51ad2358c06d813500b61d3462584af0eae4c041254115822a278a0d4cf6d1b5a38847ba81a9025d10c609c81351b7110be245900a885b1b3c00a86610a1110ae0b6806883fb06cc0da804881370ffc2db405f8dda265c04d805e822b07f420181148853146451e442580761c52106c6fd101608320e8c6cf03a21baa211cd5b0ab6355a210c35313ea28bc52f8a2d13450d361cc85bc860f125436c853301e10a5e173951d065102e63209143017200b2143c57b0f85098e27281b70a7615c2128c34f109e0d5434f90cb201d08e674f8e0f0312340a10ac6c1039e1b4a0e9c6f30472192c15c8625202a1b0c9b68847226a18b43cb879f0ff21a6c36b81d304c60a343ad866f042a094213ac539033d094697f88131321084e18382870159068e366825083370a5c28c819b14e9068600a85da83370684272819b062d068639d81a1036e14dc2b841a18a2629ca0cdc51314e614dc37e873b096640740db8555299e1ab42b8872303c20b920a7d487096d02660da81b7029e00fc0a7805302e6244c0cd86e30e724b540b9816d0036053c4898d5d1e8602620ccc2bd157a14741a140998e02140c2978c9b03320684711809906ce0d34a0b41a195722abc28782a4829f0dcc0a7419b8ad611120a7c16d02e60dfc00d814f034609d429792d512261074024821303360684059419b991a39fc7cd8f751f8238e406d842b25ba04e40cd441d9b2a0f020d1c37f03464a9213ac50303471a644f141a18a5e151c7da8e931cba328c11181390846066e745875680f309d45668079137d00660d1801880534e6c29080290c2a53020cbc91300d1061e0a88542808301042e4409999c6259c3348099030e339c0cb8c0a830f06840cd8df08133259c67186690132061a20cc9330ee10ed601180270769104e81288ce881f40942b64401a04a13ea1fed0251d550fde8128a2a87e7409421c43e7a04a2a721eed0251d2d0f668128d48833340940cc43cfa04a361a1e5d02518a10f2681289b8878740949e443c1a04a43d21dcd02524190eb681290e68757409483a43a5a04a24e21d0d02512690e7e8128976873b4094586439ba04a261a1cbd02514210e4681289f6871f4094580438ba04a2b921c3d02512a90e168128a828703409451a437ba04a2a221bad02515950d7e8128aea86bb40945354353a04a29721a4d02515f90d0e8128b04867740945484333a04a2b4a196d02515750c768128a16863740945144319a04a2b62189d02515b90c0e8128a9e85fb409458942f1a04a2b6a170d02516110b668128a2485af409458a42d5a04a27ba166d025111d0b2e812888a8593409454d42c7a04a2bc215fd02515dd0ace812897a8563409452542afa04a294a156d02513510aae8128a66854b409456142a1a04a282a14dd02515610a668128a42852f409453d4295a04a2b02149d02513810a46812899a851340944e94281a04a272a13ed02513b908ae81289b6839340944f54105a04a2ba2072d025157d02f68128a62815f072405180af02ea04140a492d507120e0c07480bd288a47a411592a0817b0a648f48124815f2e1c0e480a3250e0394a2480af02f2052496a8383017a0b244eb811707964a12139d06f02e903ce1cf84a501e509c62b885430ae509ae812826b160a14a456e426ba04a14ac2998ad284af09ac1388c8104ae31ca138c25d04b63c8a135cf371ee60964645426982362992128c5d32141)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1368c5f01b22e0c13782d1058a094c054882b0cee039c66b808f01561d5c3da80230382385c10c833480470df400980a900360004003826f17060b44162867701ce2ee41368c5f04a6382406c8cd7011e02ac3ab8765007a008c01a802d082a1fea01ec0f9020e4a446bc403580360df4054882b1c120004003826d18be0364129826f17060b44162867701ce335c04780ab0eae1ed401a402380360df4054882b1c120004003826d18be0364129826f17060b44162867701ce335c04780ab0eae1ed45dc80230ea200d619a82270432397c2d98e16800f0004117837d06e2001c5c1806501520df400380591c2e0864022801b1c1200d462f80d900622e0c1b8882b0002335c6138bb9007a1d2487b90ed0a924bfc20f8067014e3822033cef10d0219e422487510c360d1ca75403d800e0dc4000837d0036019c72a93311cbe00f41f78e58807b019c72a822f030e00f48c48a1e80cf2e0c1f683e51cbe392c08789d0807b03dc6138b83045e0b6c01e8e550892186a032c0e905b6033404f8023104d0166000905706fa0dc448588e6800f0dc400080a906fa006c0038065044e019c473905706d606040378b6b00b2175474a406fa4961b3c0e08b5f184e2ee473088410b660a8c43440678152019410c837d003633ac1be80a900ca08641b882271ed20004117801b01d20b6c9a8806680cb0df4054800100de41dc17c800706e208bc032801b019e03a407b94dd014f15645d7406f800e010c1b8803500360df4054882b000208bc00a89e112da0b6c4eb80cf01ee06242478baf006201bc2ac81b080df20ac3bb877916364bdc5af85971a95019e5ee809f19d5001e1b8803500360df4054882b000208bc5e1806701d20b6c003806f0c5e027a037c0e9003641dc82b897f05f23ac401181bd17d20cba003c219000e415c758406780360df45e180010152019c037822704323c5c75881c1249616d42d99189061e188a037c01b06fa31bc3d080671e1633f40478043000202a40378f17014e0f7c1f28f031df60e548f340a780621d2483590ed05f24b844e88efa80df006c1be8f0b18de1e8401880a907da41b2033c001045e03dc032c01505b501561f7906c807b0f6c1f583ed07ca012472c8b5f1c9605442cb8350806b0dc4000801500dd00be99880a6800f089c10c8f171d621754473400181520df4009801b000e3a9417f803d1b2600bc01a806500ce000463780ef07b6087c1b5832f016647f43d98d1701f2003407d877f287e076c70484ab095e161c7888efb25660e648a0403d8036001c1be80a9006a0194033800118de4fac0b887ab249a2ee2000cea5043e004c17f8001251900d69f580a900360df40038ea5043e004c17f8035005e0dcc1b8836b079200f412e8c6f0f560c8467e805520d603141c887c50279015609f882b249a364a01ec36b00260dc475282ff10ca263c4ce823d007a19441b8821f00260bfc01a81f9064617ec415879f20d6214c067918b0a3e19da01ecea5043e004c17f8eb1234e1dfc3d98330800f02a402a821f06fa004c17f8143005e0dcc00d837106d64fac19783c90f661d8c06d80cf00ca038406c80d3000e19dc01e8bb9091e335c0b88629016100f65b584551715001e0a1821f05fe0cbc3d8875306c20adc191800704aa00f40df881103fe0a3483884b481b702a40a1821f06fa004c17f832f0f661dfc3d887530f6e00d41b0801b29ba14ac00080db06460454190874f07b604dc09c911f037e4a7c0ff85870b4a171c88e801520e504e6077836b021a025c68b816b082204e496592c3098a140209cc54906e6006c80f8068826f313c6518c7f030606fc94f8c6103fe4b2c2e385a907c2328208ac31f16d61eac1b6817519462cd40a4867481b702a41be801301b62dac3d58c5f0302318206dc143065e1ecc3b1801b1772123c04b8171016224842ac873f260a2eba000c77f21da0bfc12e8001015501561be80db06fa004c9f5801b00aa02a41918bb31e3a011408a8d07026b2dac3d59444822b06440c18f4b1cde4b2c7a48103249a3682081c14301c700cc180906b09c2537202ac0d300aa1eac68340db9c2606240c08d0716d639ba02acea501b231f2003c143006a0bfc19787b30efe075c8d3800720d6034c06c803d9a161eac63f402f84a602a41be80130036038c5b580db005e38247528139006a0bfc10f832f0f661d8c3bf81dd234e161c758803d124202c201ecb6b06fa006c67e8321007a03440b88c6e807b0b4c054837d003641ac1ed807102a23c4401e83e100aa3c0a017c0db01c62dac169825301520df400983730036050c08a810727d605c409293a127ae00bc6bd8087020606c43ba877721da1ed409a82ff043e0cba09acd0724c231f2081c5491d723b2c03491f1089a040c26b411581b6038c5b5825301520df4009801b0286045417f821f065e1ecc3bf81d7001a47f40584115850a384a06dc37d01c62dac19082530152004c00d93eb064649345d981150286036c6838da101a600cc180906b29ba0f6c2708071029a3d2206dc2ff065e1ecc3b1877f01b504567528eb11b261dec27c91a681c74fac162825301520df4009801b01c62ee4943817a81c7493419180b30286101c5d9832f0f661d8c3bf80db1b42208473740db83ae469c00692911b4502ce6c98e6d112e) (ReplayFast.packedGroup 6 0x15454780110126189c57a81f10a2a115c00d8453005d019601f8b0280ab05a40fa40458d9a175c8ec93a30bfe16e2009c6d909350046008838f0026142c15f40118e76004201ec36b04e9004601e8013057e0044272826322ce0b5c1ae8045204e15e436b8055121221441a5885d05910156008826305ae0d2c1b382c8808b1a8c008403d80260afc00885310a4a0b5c2a2838e806f0dc4162803d0371004e80f801180260e3c00880010e765222008c013071e0bc48bd82d70a6600dc16c86d9002207e402a87fd008a0b2202ac03705b245ec16b865105e214cc36c83690e36213c84e88530f3e004c1c7801103f2055c02282c9228e465ca23814102c205940e4924b046e183c12682bf10720a3c016923f056e030c2048257054a54442408c1a808b536415b8a8c80270bc48bd82d70db200440fc803705b2149c00982bf288e0b241f3890f047a20dc428884f0fd6405c022835d21ae0b5c17885270db206542604045a2f60b5c01b82d905e21b642938013057e511c164890f10a21fac00881f9106e030c37e918927d6048c47381c1045240dc53483bd01e6504432e846b102e0ff2009c4f108010046008917b05ad00461788533052e0d74008803705b20bc4009881d0591004e36c86f3121e0b7c464885080230a5c1ae8011000200dc16c836905e2409c40e82c901ba0afc36c85a308260b7c8c888510de6125443682e10a2a0a9428b8633071d004640e82c905e21b6401b82d905be54540ad815906d2464442886510de60e7c15984950d9203c420d857d17a200443c791b700262f8400d8bac806f0bc41b8890106ba448c16b85330db200dc1648367008a01548139201039244dca2d405586ce14cc1ae8909109e405ca2d81c9047e0b140e381b8808b448c16b803705920bc4480835d041e409c2078579060d00f60b78382806f431c178912305ae24041ae82bf01d61c2416440358dee126404a4031a91200043df402f806200bc69a818f1f7500c676b8cef034e3b72017c19328ad008e2a5834504760a42010cd231c560624766401f84d22952009d19110a61e7c32882df23525452007c34310de0cca003c007182500363bd87f5195e0c145f281891a01001e9dc830100fd000600d837d000208bc003800d16d61eac14e800f22ce006c00381350019003e01080e90d3a053458e92b327362cac48f8272801b00040038323045e02a41be801300360c84007801f001a1a7418f876d21de008c08692cb23ba11a2011c007000208bc34e802f26ba008c01392b308d100be000801b04da05d2006c0a900360df40068f11000e0c8c758821900260c84007801f005e3c540ce8e6d006212ac6c940319e22051c19092d5029205c425987a118de3ae401888fd01fa3c2c1308f16805f001c00d837d1e2212ac0178d92801b006c1be80130152001c00083230642003c00f814301a6064401a803302320c0400680e30cfa086488f87991ed204341b5943f09fa05fc393859508c5003606980a90002001c191837d1ec608647fb8013060204640198143045e006c8c491fd20d65374197800d07b6152476587b1089a03dc3a98fed009207fc09683bf013500d600781910152006c1be8013000e0c8c190801f006e00d46ed802f1fed00de00d837d002602a400383230642003c00f82191b4600bc3cc4035801e034c0548143006a155c0d840359d161dda017c149254e24ba00fc6ff0dfa2f0c5ee814301a6060c0c88219173e3104086816b2596025c61e8b3501c600c45b492d509a230b42ab8b32801f0dc400d837d000233f45a6800f007a02a400383231a1608640a18321045e004c00f876d0d3a008c65d8d571a9e00cc1808f2a803f006c67e8b4d007a08640a18321045e356c0818cbb0292007c6278031005e03dc99882db009200d46b0866707b6353c2d38a86805f356c67e83211aae02641f590f6803f006c67e8b4d007a0c8411780ef005e012400f857507b600dc87b403d8f4200bc5ce402389964774a8e802726b9003e054837d003633f40a180070002004c129826d0f42313c1918d0b0432003c6a78023006b2d3496a84cf125d003e054837d0002001c1918d0b043209b4627801b0f42094c67e81430026003c011d2671975003e1be800104da313c018801b0f42094c0548cfd02862d3419080070eda05241918d5b1a160f8410c804521ee35841308098800f000411780a906fa004c00d882b000e094c16282d104da09bc1338023008619dc0078189007a039c01a87a11772123c5af8031044e01540e088e7025e02c4083806505ee353a032d059014a08ca02ac2270062010c4158ceb025e02c40228d4f00b201546ad405982a2235a022c031080a4ac43ab9020807b2d345b58b90806b008c007818906fa006c00382d1058a19dc000826704de09b412980a91056004c07387a11772123c01a8ceb043204bc058803d008a356c6a782190062010c1f084b90eb21d3413d4035838217c42d9836b10d1003e1be801b000e0b44162867700460004137826d04a602a4415822f00262f0c63780e700621e8467e808f01561d5c3e787650ede24846c980351e2e00f478880590256003c0228f0307c215841e282190b4a239c7584059978644b4022c45f0e8d00f62018082806b010c1138b1b10863c2c0c38f1080470df400d8e090002)) (q (ReplayFast.packedGroup 6 0x417c03e86df0b3e080c19586e301b240e44b2817902ce18d41e98047012a04540789257101a0c041628665017a167406040938efa059c22d80930622118c0bf40939226061c68940238062000c01180a500a9008e09b80c301260dc48bd826b06c21bf400180550dc61a5c03e94cb10a62144427879f0ff21fac80b80c5002602cc0bc80b7017e055c0b183d30756008c19d838514f204f411590370eb6169c401402380460b7416f8329055a408c1c840c5826e45ec13583612996213c80b8371000605e40ab851706760c742bf8352818704dc37e812b10161b540704093826e25941b8917b00020d8437e809f06260c0c18d80c3009a024c16a87c3244a057c9f5812b0efa46244058f0500de244c40b8ba281871254307865d05fa15e436d80990606057c2fc90ad0791024e3cf879722f60c0c18d823d0c961bdc189809f009a039c16a80c305161f040fc829702be0f2416f801711920e742dd82fc809b45ec09b80bf009a212405980932311030e18d823d0c96039c16a828b244a07e414b815e816736544f1880c815b3c6c8c440ab818604ea054c6b90a46141a04fd17b057a45ec03283428027004c04f917b0e6d027e032917b0026146455e4099841a038200ec0a5003900de04f80ce802700c4032819b06ce00dc18b809906f2004c28c851315590266009819b0132094451e8519002502662958037062e066c00980a9156e4294427834f013228f2054c51f071102661bc88d0806f14cc00986d90e2e214c3ce819b04a200dc214801305ce034c880851910164fac55a81cf2712170c4d980ab281500de009819b0db21c5c427833d0a3226f200ec015013e02cc06680a90189004e0698065065a026414c80d70a56007418b86d92972137c0568851052a1fac25e84c1077a004a00ec32d01ae0a6c29594470336026414c86490e5e0a4c80d829905be055c01b801c81af13c41e04013865a52e4428829b0db2149ca238ff903360a8416f801305da03940ca85d70b7e20da056c6c9065a149c28584950536190c16f94470335026636780990b861bac405806501560194070820d078102ae1e6919509dd026603280ab231e03941e1832d02824fac0cd81cf01321634150880106ca3ffca6590a52972147c14a8389062d02ae14983cb0282066c04c82a105720d94717879b0db21b5c0fc831721460a5204cc14103360b9c06b8371052a0c940fc836729fd0186030818b1c59025e65082591e91020e01583b480eb185c12282410e0901362088641009900f61ec82b9077100c63fe931b228e050440e924b06961bd41b582ef003e1bfc87f82f5232e41e4127924d015a00c400d816f04ae268c28c82ac803f1bfc1b08709003e451c17782f50ffa465c83c824f06964c6c40e8031821a00c401e812d00ea020c8c340318156036200fc01f03661ff41b080ef2635007e1b082f5232e093c3fe8161005a06d4a23814102da181c8a3816f0e12490c00d803106ee151c1e8849f085e1b4498a88c707f24acc4548229012e068c1b4824915aa084c00f403d958a0e0a018c03d06c21ff40188099228e06dc38480ab06c24022055d19901560e0a076c3ad01d904ee20693d3120904e69a28018826f06dc29b8637026e407417293f3082e14d496181e10aa904de0db873b292103de9d982fb031a06446214019803203da09ac8a102fd04be6aa8d7f1e1104ae0a686cf123e148208bc51f030903be0cf9198803303bc00c411596722c2a00cc019199206446fd410f8dbe160a081c52f0a8e03de07b821a81fb147c03081930a9d03ee3fb86691a1903e60f184b680af164402b8669012903de26c8eb281c3417c1b880e081e7407c1e040bd8556171405e40f19a5a331c91c8df881df00640c981a7197d03b61a18525058d03ae36b872b15c103a611c818f03163302073c2d505720c6a008c0a50021038e661863b0cd60b141c180ed22f10386173890681bb406c29f81670add00462168010802b005400840db8cce045a06cc3bb0021034e09d8010819f068400840cd8d160042062cb11002102ce9c980108163199c5c940ab8cce2782054c5650021029e33392be814b1ce4008409f8cae004204dc66705b5026639e8010812f511c1a5873b07b102565a487f2812705b40cb408f8c3e052a00cc1a50031020e13c813080df18e40f2814e805f14cc033401180221464017406786ce0942017c02f00cb06dc39d8055871a00fe0008052805f00442898ae3005e511c547402f80ca00fc57d8067160619342bc80110a262b8c28e8ab9005e0d8402a8ad1060e014452d89db22ce23a4174870f21bd019e1b9802e80cb00bc1b080110a262b8c28e8ab908221bf4032871d06ee1c7c5479367087e055c48b943313b501961b0805500222c0c1bf944706e22a3c50a8a2d13b602fc9c0819702fd00fe008851315c6147455c802f06c201541b8803e80ab104400885412056484c1bc8b030a3e2a3c1288a5a807f28541b0841100222b44a15865d040e0f345818533007e296c9b7825113b6166c547403fa2ce00042b3402f8022144c571851d1572104402a8a8f005e276c1ab9443107e3ffc819803f160601945688341242101961b385330d3d00be03280110a262b8c28e8ab92702104489d83f900aa2a3c37e802f06aa296c174834c805f457c50a84112276) (ReplayFast.packedGroup 6 0x1a941798029274200de2ee81b5017605fa014c023000e295c0108a4f001e034c3248031145e1c0c4d183670d9a188437585d30b86296436b80288067008c007800701a619240188a2f0e06268c1b38a570d9a008452786210006292437586d90b8600a671782b7004b147428a8012804745ec010880b0046463c56f86fd06f216f411a800322060dfc0344023804600261bc820d00123c12011c021000e034c00786490062273c3818a84801f45ec0078ae70043144c003400fa2f600c4549800f14be001c069802100da2862007d17b01a6003c0108d9113be00c45498007042a4faa010d17b15f24c7c010809914bd00868bd80d315f24c7c57f800700622a4c00789df0476188437882df2626072c4228157119251f2007d17b15f2003c50c801986e2038a007d17b00622a4c0038af9231e297c03680d2801b079417580a0800f291c003918927d6202c09081eb00120de41c58511002619c4024848500dd00268c481211016000c09885d301c1001e8bd800706e20d4c018833b068600dc324800901c61cbc13e4009a2f6001c1b882090a3e10fc0764007a2f60c741a9803106760b7c1a18007071603b40ae82ec800f45ec18e8007068600c419d836506a60b7c379800d00060ccc00785d300122142006c6fd0d9a127448d882f0e4e0bcc06e4007a2f60d0c00386d90dae0ccc1a485d72329001e8bd803106760d0c1a982df001a001c1c5400da2f600c419d834306ca0d4c16f80372116214442790170a96055c8bd803706a60d0c379901b009e0ccc2e9800991920d22003d17b01da0574a8a4005a0660c22001c00500060152002c6df0e7600140a6822d09de182c03940058e7640e4052872900061b8c00480a707fe13bc0998151000a008c003800d0042303c00c854708aa059c08a8095044e009465f8dff07c637940688c59086a11fa012c227022a24fc07840198042303c00c8277004a3bfc78983e304c900660068019286a457c04e84570a5e1bf421f8247113e05fa003c0230e521cec00186e30002016482e8041005201fc3398c13000e2f4c019893f066e32fc3db80d50e9e0fa40bf8435083100a60bc80010051008e0018ba9004601640bc93b9286a4edc02b4023808e03f422a8ed0800b1cec00483ff09de054481c80a5014e000c0028023008e03f422a806080471ca439d800300b205e4693943522be05fc15386b1022e2fe2002c73b00120ffc2778151026640e405280a70e52000c3718023000205e402c8041000a00a6a1a915f02fe0aa415386b1022e2fac5ec8b6316fe23b46014005844e107c03f8673265a001c01980df066e1ecc87687630052047407b8005086a32a41f4841880b3000c0bc87290e761b7c2a386fb08a6511c0b393b702fe227c1b881e6808305e40008b5d286a0aa48af80410a5e1bf402bc2a702fd01060d48e5b1bba3f4c4768f648047002400186e30046025462284551869008e001800900420034018873b07fe13bc0a89039014a029c20689650e521b8c03580230a8e1bec229845501264edc0fb85b901d203c48ed82ff07e6146405e40238042003400c81390c6a4d840bf80db0d621bf408b81c31852169c5ec402188a2113400c400d9762028a004c00d000600841c18009001a02ba010c00d016e1cec37d800302f2417c03e400d816e002439d87290a8e1bec001800d0042030c03e402182ea0dc4943400d80121cec81c80c080131cec39480b70a8e1bec28f80a500061b8c36f84dd00822d9402b8001160e00340978021044e030c0848b8d1bca0f8c0048f84801b000c02b8001160e02dc0208b65014a1b8c00689cd0cd217043f083df0006201400089cd04461cec37d87290a8e1b7c0618de502122e22006c0570e76000c39480b70a8e1bec36f841700824d340b480c3021213f4087800112ca01649f491310046146421083f30019016606180a50e521cec00981990a3a031202bc73b0e5202dc2a3841700824d3481c8965014a000c371805701364534009851d009d010639d8729016e151c20b86fb2072259405280030dc6016422f8bab018e015c39280470b22025408a84fd02c6059c1f68227006603c40bf8135021e24fc9e081cd009e12bc28c841f1186010466540c7814a000c3718001018e008407d8e0a818f000400186e3018e088c1138d18818f000c0008b071756117c1de873b0df61ca42a3851f014a1b8c26e80091b16273468c84fd02c6059c08781cd1186031c6b38e1f1bea0c042ac8970818f010c49f8da91b562fb45ca8b96801300045838bab0012031c49f8bed171a06243348cb8818f31d469881890db9002660580c700121bba063cd770cd235c2004c36106020cdc3d887b30eba1d8c3c492911042002407f8101018e0ae4141918906b60bb41a28a4d0f821fac25f40b78e7640e44b280a500061b8c05b801908d24ee45ae800100b2089c3398c13175601fc334893f176e307c66740b78e7640e405280030dc602dc0008bef01830dc47fe40b78006028c03580af8c6a0caa035c0030705013e03580030062030420680530dbe45ec011852f0a8e02bc332952509de053408180a30196013c5de8c1103162dfa057c00312ca40e405b406b800603048bd802322be151c03580af2586040a060c023078102de04d83828047000c0118383026e000c02986fd0d2e))) (q (q (ReplayFast.packedGroup 6 0x1f643ee840b0f1e002c0fd40158c92009c00f896310a61fe4030803d08e6016480f840d101e14ac026919506be16a42d583bd03f20054144804b0eb61b3c1cb86eb0cca119c264846c80c3009c01e847300b2407c02686490b8646541af85c5020a476c0308065802a0a22030c52b00961df4037403d809a016480f8027003e258c42a874510a61fe429585490c9219bc0aa82b70b8646541af83b3020a11bc26e855d035a00540f6803c80b3009c2a480f2803f007c1b3804d06f6016480f838480b7013480f837a80b30d8425980ad004e52e442887eb0db2007c1b383f706c214ac3798381098212543648127064e0f1c16e93dd14f10136032850b0001012e157872f06f5012600a803b8026145c013c0650001005601280bf228e00540448085059e02445e490ad03d208c41228027024a05fc0be816b00760dfc80f804d0dd900ee05f8015010a02240129147059e02440f48027024a01e40be8a1b215a09140b587130a7e4662013c641017e18146da8442802b02fc00a8027007601240bf810702f5012632080bf036a006c02486050762110a01dc1b30075009e00a8027017e009403b81f30036024401dc11f02fd005605f803b003605fc1688015237200948a38641101a49340928047010e012c058901f0a1a1bac21283af0b2e18c43ff404b8c8202fc14f88f7290e03e201dc641017e0094302807927ce01da012c065004a463c1e080bf0c8200ec025847b02f9012e8be877d0222463c32080bf0096110c1cc86cf02460244038830d215a185c2c14025826e105c80f805906de20c40018007004a459a02cc083087e016429f804721de18f40d981b5280602a4435808b01190166041843f0a7e000a02bd17b01cd014e8bd805a80a345ec215404fa2f6046a023d17b00d101068bd83c8806f45ec3224033a2f60e72017d17b073500a68bd8546804745ec18d4021a2f60c4a00ed17b060500668bd82fc802345ec16a400fa2f60b1a002d17b02bd000600080310676144c0024007a2f6001a002c001000a00c45424007800601a2000c0110a2645ec00c800701a6187c36280050b0e2b9c527864927d61df40e7851d0026003c5078365145a273c8be870f0c8202fc000804b04221cac38c88530f3a17d42c74019a2f6034c002851315ce192415a80eb00cd00468bd80d3000a0d0c1c5853106ce00441a982df02165332008d17b06860d9c002838b000e161c8c493eb10161444009800f063a00448be870f0c8202fc0008211079a01240388485215a508430b807512260742000c29723d201d400090ac802345ec9f5834301a6001c2c3827d1e3e415c15c90a3011e0d22007d3eb06e2457c9f7400581a6407c001917b203e01a4008800f22ce440c02983710009003e8bd80070c3e004480f800f06720dfc05683f30d8a0064a7c8847108a20fc3ce87970f5a3ffc819802305be007411d910d20220754a2d803929c60aec1d3830b12b6379200ed17b0022407c00789df005e2712008d01f0dfa001c00e86cf0022187c36280210efa45f42de93eb2312124c25181cf02320b0c016858f016a20243f484b109ba05ec37492d5004b0dfc82f40118022007600e801922f6001c80f85870a3a004c3209381017e02cc0318069062a06cc00d80910fb61822011d17b14be4334524402187460ea49c08012803345ec80f800f000e15dc1a1833306a619241834005a2f6003c19c83f308420084002922528c62652002c00f21a2008c00c80048047001c1c3820104f900868bd833902260fc200cc8570a3a532ca618012800b45ec0038a5f13be07540029224801f1bf4003858700620cec0078a2f27d61df41bc880b052e16f482b84a30a3a08d400980010171003e8bd800700620cec31386bf1526034c00789b1003214740099381229a0e8c239858b0fc6160200cc031000e034c2e185c514f200640b3816307a5006600380310676034c00789b10032018c00940198a3a0cea007c359202a211c3ce8177128e29e2003c0070062034c310800f00460be4361801907e6441c41f8fff0042009401489b100660dc4104931f14f2431428f843e8067034c018813d0226074a014c00701a6188401186c3001e0be4018801907e6441c41f903305c600a4a2d89948053009400380d30046003c00c8649263e00a438689d88053008c00380d30c421b0c00782f9006200641f99107107e40cca2d4025800e034c31080230d86003c17c803100320fcc883883f20662a2ca2d85e88043001c069862100461b0c00782f9006200641f99107107e40cc7ff88470ff219240108a8b0bd22b7c16f82e3047601448a587bd14260d8427b8acf041608145794021800e034c31080230d86003c17c803100320fcc883883f1ffe008454289b10a624dbc862881b02790086011800f05f200c400c83f3067e003c00380d30c42008c36182f9006200641f99107107e40cca2d89ce8033008c00380d3001e18840188025005200640108a8505c6283a014c0250046001c00780311516543456f40258046001c069800f0c4200c40128a8b05c6284c8af8036804b001c0118cc30cd60be401485d30066009201bc51d002500ce8bd8001003601c41628243025a01a2014c6cd0dfa042466180370005008e00380d3001e192401880210046295c5178a4f0d9a1c0c4d18cc30066) (ReplayFast.packedGroup 5 0x15e431c801104761bdc00080210db6232401a87c1001e452c332815709110006009800b004e0004285901f001d0036009800b0066027c31c80030d9a491c004877d001a028401686b300f5000e009800b013e002401986390ce2000c002863f03fa07b2001c0130016027c004915f00661b3417c801503de007c39d802700061ba2013c01300161cec01986cd2465007e00080130016027c01986390a1622cc00740158012004c00580330bce1b345ed800b002600cc04f85e70d9a077c8af82f927ca18e4000850b001e0b0c10b40098026002c0198031013e18e4338801d0d9a008c00481fd1986179c31f83630022010497e8005050e20a2004c013001600cc018809f001242b405f8515048a1c52004c01300160044312805700aa1cec000838306c2008c3258031003a00dc0178009000a01049128eb51ed61f0c0d787f90cde0f5434840098026002c004850b001d002e00580138a32009a005c0290016013400a83750006009c00f896310aa1d1429584df002500a6005804d00920a243128015004e15240148375074a0e84001801f12c621443f588530ff2009c23b84790db214ac32484df09823ebc09483d520d9004e2a4855d035a011a005c04900760054001800b0b864c3c3769403004e152420b86fd003e258c42a87730a56511c8a0902d02c601440b3803d21de114c22691870086476c00981f68087009c295864907ba02f439783ce80271b3407a400b802a009c2a48003082e1bf400f896310aa1dcc42987f90a5648a4009800b28064c3c8a0902d02c601440b390ef007a11cc22981550c3a37042c286cd01ea287c8ed403d82ae016c0d6816f015606aa005c027003e258c42987f92452004ca2380150006203c295804d0c9200f40aa866d00961d6c15d805b036606d42ef80430632002c1c24043804e007c00a800312c6214c3fc9229002614ac01e815500b6105c98c86490cda012c23b847909be010c720837f1cb1010e021805880b715240234059836606d402c91672206017c816816f012d016615d837f1f723e8412d8de5192205cc6e4404b804e11dc23c80150006007c4b188510fd614ac14082cd05961b6426f84c1025241ec7d98fa106fe1a1201ec0150006009c2a48dc10ce2179c0fe8046802b00c40268059203e00543128064802b016480f8027003e258c42987f9009a192401e847300c219b415b801500960a2405f8641215a508403a87da809700543248027003e258c42987f900c219b401e847300b2407c20f805b0966203c295804d04a6012c3ad82bb072e002c1af85d707ae0f342f081bb01920172005c23b0b5216ac802839325b6)) (q (ReplayFast.packedGroup 3 0x20400c800d0f2a1f0400b825f244a452c01182b706c2055c32f88e3091100360058013000a002400880030042000400e84950102006411d80410b0e014c16f86c70c3e00dc3ea87ad23260c2c01c85c30b9617346f291e129c6008c3c9903328c50026009800b000a007416f86f7000e003c04f80010d8e000c010861f0b0e4e048a6915f017e018c1d18b4b07f2008c0ab83b706c63c6401587c30f8246fc3ce88c90c1e162c00c85c30b71001e005804f0001000e0058013203e013400740018002002439d80030036001a004c03f0007002c0098031013e00cc001800d000a1b2400e82df0012457c02080450032) (ReplayFast.packedGroup 1 0x6980010b0e000c00280251e3d0016018801300160074004801104760104000858700a6027c003800f000a000c010861f092a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28927 : (runProg 6 (evenMask 217) (s28927,get4 s28927 0) p28927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h64 h78 h91 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u27 27),Z5231,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1863 68),(R Z6546 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z7196,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4170,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z5553,Z1129,Z1129⟩,⟨(R u103 Z2058 103),Z6820,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2901,(R (R Z7361 u64 64) u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z396 1),Z4490,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1300,Z5848,Z1300,Z1300⟩,⟨(R Z2342 u110 110),(R Z6949 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3158,Z7472,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z706 15),Z4718,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1652 96),Z6226,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7070,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z7665,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5305,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,(R Z6626 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2755 53),Z7235,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4230,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,Z5672,Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R Z6877 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z7408,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4607,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1381 91),Z5974,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2402,(R Z6984 u92 92),Z2402,Z2402⟩,⟨(R Z3258 u123 123),(R Z7502 u94 94),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u15 Z722 15),Z5080,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,⟨Z2610,(R Z7094 u64 64),Z2610,Z2610⟩,⟨Z3545,(R Z7700 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5358,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u110 110),(R Z6708 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2789 117),Z7260,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,Z4291,Z277,Z277⟩,⟨(R Z1207 u32 32),Z5700,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,Z6903,Z2212,Z2212⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7432,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4649,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,Z6070,Z1471,Z1471⟩,⟨Z2439,Z7007,Z2439,Z2439⟩,⟨Z3325,(R Z7538 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),Z5136,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u39 39),(R Z6346 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2665 u123 123),(R Z7131 u94 94),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3593,(R Z7745 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4122,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1099,Z5403,Z1099,Z1099⟩,⟨(R u103 Z2021 103),(R Z6778 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7295,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4398,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1244 57),Z5818,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2253 42),Z6925,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 Z3092 124),(R (R Z7452 u64 64) u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4674,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,Z6158,Z1553,Z1553⟩,⟨Z2486,(R Z7036 u64 64),Z2486,Z2486⟩,⟨Z3412,Z7625,Z3412,Z3412⟩⟩,⟨⟨Z895,Z5179,Z895,Z895⟩,⟨(R u4 Z1827 4),Z6457,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2701 124),(R Z7172 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3663,Z7794,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),Z5253,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1879 53),(R (R Z6568 u64 64) u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z7201 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4176,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5564,Z1146,Z1146⟩,⟨(R u103 Z2064 103),(R (R Z6838 u64 64) u92 92),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2905,(R Z7369 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z421 65),Z4498,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z5858,Z1310,Z1310⟩,⟨Z2347,Z6964,Z2347,Z2347⟩,⟨(R Z3206 u94 94),Z7477,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u15 Z710 15),Z4730,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6238,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2576,Z7074,Z2576,Z2576⟩,⟨Z3498,(R Z7672 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5312,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z1939 46),Z6644,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2759 53),(R Z7239 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z4246,Z228,Z228⟩,⟨Z1172,Z5678,Z1172,Z1172⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6885,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2931 121),Z7414,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4620,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5998,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u15 Z2408 15),(R Z6990 u92 92),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7510,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u15 Z728 15),Z5086,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u42 Z1729 42),(R Z6308 u92 92),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2634,Z7110,Z2634,Z2634⟩,⟨Z3550,(R (R Z7711 u64 64) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5383,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2005 103),Z6719,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2808 53),Z7269,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4298,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1213 96),Z5789,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2222,Z6908,Z2222,Z2222⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7436 u92 92),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4654,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u94 94),Z6094,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z7014,Z2454,Z2454⟩,⟨Z3351,(R Z7560 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),Z5160,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z6370,Z1794,Z1794⟩,⟨Z2672,Z7140,Z2672,Z2672⟩,⟨Z3599,(R (R Z7753 u64 64) u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4134,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,Z5411,Z1105,Z1105⟩,⟨(R u103 Z2025 103),Z6784,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2878,Z7304,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),Z4407,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5826,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2278 124),(R Z6931 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),Z7456,(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4688,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1573 15),(R Z6168 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2497,(R Z7042 u92 92),Z2497,Z2497⟩,⟨Z3418,(R Z7632 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z903,Z5186,Z903,Z903⟩,⟨(R u4 Z1834 4),Z6482,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2709 124),Z7179,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3713,Z7809,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,Z5290,Z966,Z966⟩,⟨(R u117 Z1905 117),Z6592,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z7212,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4184,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,Z5570,Z1156,Z1156⟩,⟨Z2082,Z6851,Z2082,Z2082⟩,⟨Z2909,Z7395,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z428 65),Z4508,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5865,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6973,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3211,(R Z7482 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z714 15),Z5059,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u1 Z1663 1),Z6260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z7080,Z2598,Z2598⟩,⟨Z3506,(R Z7681 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z5334,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1957,Z6662,Z1957,Z1957⟩,⟨(R u117 Z2781 117),(R (R Z7247 u64 64) u92 92),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4266,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1177,Z5685,Z1177,Z1177⟩,⟨(R u42 Z2160 42),Z6892,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2940 121),(R Z7422 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4630,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z6022,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨(R u15 Z2417 15),(R Z6995 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u124 Z3302 124),(R Z7517 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5108,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1750,Z6316,Z1750,Z1750⟩,⟨Z2645,(R Z7119 u92 92),Z2645,Z2645⟩,⟨Z3581,(R Z7725 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3883,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1070,Z5393,Z1070,Z1070⟩,⟨(R u103 Z2010 103),Z6734,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2821 53),Z7280,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4311,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),Z5798,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,Z6912,Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R Z7441 u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4665,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,Z6110,Z1499,Z1499⟩,⟨Z2459,Z7022,Z2459,Z2459⟩,⟨Z3357,Z7576,Z3357,Z3357⟩⟩,⟨⟨Z869,Z5166,Z869,Z869⟩,⟨(R u103 Z1802 103),Z6413,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2691 u60 60),Z7146,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3632,(R (R Z7762 u64 64) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4160,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,Z5523,Z1118,Z1118⟩,⟨(R u103 Z2029 103),(R Z6796 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2884 u64 64),Z7329,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4418,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5837,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2295,Z6937,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7461,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4702,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6186,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2503 u110 110),Z7047,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3428,(R (R Z7642 u64 64) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z913,Z5194,Z913,Z913⟩,⟨(R u68 Z1848 68),(R Z6492 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z7186,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,Z7834,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5297,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6606,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2751 117),(R Z7227 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4198,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5579,Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7399,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4592,Z440,Z440⟩,⟨(R Z1339 u94 94),Z5958,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6980,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R Z3235 u64 64),(R Z7491 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z5068,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1694 65),Z6282,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z7087,Z2605,Z2605⟩,⟨Z3534,(R (R Z7691 u92 92) u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z5354,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,⟨(R u117 Z2785 117),(R Z7254 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z264,Z4286,Z264,Z264⟩,⟨Z1186,Z5689,Z1186,Z1186⟩,⟨Z2198,Z6899,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7426,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4643,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨(R u103 Z2432 103),(R (R Z7000 u64 64) u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7523 u94 94),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u96 Z803 96),Z5114,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1763 u106 106),Z6330,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2660 u123 123),(R Z7125 u92 92),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3586,(R Z7736 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3910,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨(R u103 Z2014 103),Z6749,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2836 117),(R Z7286 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4392,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),Z5809,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2240 u123 123),Z6917,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3011 57),(R Z7447 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4670,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1518,(R Z6130 u94 94),Z1518,Z1518⟩,⟨(R u46 Z2469 46),Z7028,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3376,(R (R Z7587 u64 64) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z887,Z5173,Z887,Z887⟩,⟨Z1815,Z6440,Z1815,Z1815⟩,⟨Z2695,Z7164,Z2695,Z2695⟩,⟨Z3644,Z7771,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4166,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5527,Z1125,Z1125⟩,⟨Z2050,Z6801,Z2050,Z2050⟩,⟨Z2895,(R Z7342 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z387,Z4484,Z387,Z387⟩,⟨Z1288,Z5842,Z1288,Z1288⟩,⟨Z2321,Z6943,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7466,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4714,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u91 Z1597 91),Z6210,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,Z7657,Z3472,Z3472⟩⟩,⟨⟨Z917,Z5207,Z917,Z917⟩,⟨(R u68 Z1857 68),(R Z6524 u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),(R Z7192 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z945 91),Z5233,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1864 68),(R Z6560 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z7197,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4171,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1132,Z5557,Z1132,Z1132⟩,⟨(R u103 Z2059 103),Z6824,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2902,Z7364,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z398 1),Z4491,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1301,Z5849,Z1301,Z1301⟩,⟨(R Z2344 u110 110),Z6950,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u46 Z3178 46),(R Z7473 u64 64),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u15 Z707 15),Z4719,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z6232 u64 64),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7071 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,(R Z7666 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5306,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R Z6628 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z7236,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4233,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1166,Z5673,Z1166,Z1166⟩,⟨(R u121 Z2126 121),(R Z6882 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z7409,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4614,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1384 91),Z5978,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R Z6986 u92 92),Z2404,Z2404⟩,⟨(R Z3259 u123 123),Z7503,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u15 Z723 15),Z5081,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨Z2611,(R Z7106 u64 64),Z2611,Z2611⟩,⟨Z3546,(R Z7702 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5361,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u110 110),Z6714,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2805,Z7262,Z2805,Z2805⟩⟩,⟨⟨Z281,Z4292,Z281,Z281⟩,⟨(R Z1208 u32 32),Z5703,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,Z6905,Z2216,Z2216⟩,⟨(R u57 Z2953 57),(R Z7433 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4650,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,Z6078,Z1472,Z1472⟩,⟨(R u103 Z2441 103),(R Z7008 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3331,Z7541,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z5157,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u39 39),(R Z6348 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R Z7132 u94 94),Z2666,Z2666⟩,⟨Z3594,(R (R Z7747 u64 64) u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4126,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,Z5406,Z1100,Z1100⟩,⟨(R u103 Z2022 103),Z6779,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2847 117),(R Z7296 u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4400,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),Z5819,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2267 u60 60),Z6926,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3095 124),Z7453,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4678,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1567 15),Z6160,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2487,Z7037,Z2487,Z2487⟩,⟨Z3413,(R Z7626 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z897,Z5181,Z897,Z897⟩,⟨(R u4 Z1828 4),Z6462,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2703 124),Z7173,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3692,Z7797,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,Z5256,Z956,Z956⟩,⟨(R Z1893 u39 39),Z6570,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 Z2743 117),(R Z7204 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4181,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,Z5566,Z1151,Z1151⟩,⟨(R u103 Z2065 103),(R Z6839 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2906,Z7385,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z422 65),Z4499,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z5859,Z1313,Z1313⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z6970 u64 64),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7478 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z711 15),Z4731,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z6242,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,⟨Z3500,Z7673,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5328,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1942 46),Z6646,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),(R Z7242 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4248,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1174,Z5679,Z1174,Z1174⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6886,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2932 121),Z7417,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4621,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z6002,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u15 Z2411 15),(R (R Z6991 u64 64) u92 92),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3298,(R Z7511 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u15 Z729 15),Z5087,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1735,(R Z6310 u94 94),Z1735,Z1735⟩,⟨Z2635,Z7112,Z2635,Z2635⟩,⟨Z3563,(R Z7713 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5388,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2007 103),(R Z6721 u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2810 53),(R Z7271 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4306,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1216 96),Z5794,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2224,Z6909,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7437 u92 92),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4656,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u94 94),(R Z6098 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2455 46),(R Z7015 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3352,(R Z7565 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),Z5163,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1796 103),Z6378,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2678,Z7142,Z2678,Z2678⟩,⟨Z3601,(R Z7754 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4142,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,Z5413,Z1108,Z1108⟩,⟨(R u103 Z2026 103),Z6788,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2880 u64 64),Z7305,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4408,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5830,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2285 124),Z6934,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),Z7458,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R Z651 u79 79),Z4690,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6170,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2498,(R Z7043 u94 94),Z2498,Z2498⟩,⟨Z3422,(R (R Z7633 u92 92) u94 94),Z3422,Z3422⟩⟩,⟨⟨Z905,Z5188,Z905,Z905⟩,⟨(R u4 Z1836 4),Z6484,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2710 124),Z7181,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3719,(R Z7816 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5292,Z970,Z970⟩,⟨(R u117 Z1907 117),Z6594,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7214 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4186,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1157,Z5571,Z1157,Z1157⟩,⟨Z2083,(R Z6855 u64 64),Z2083,Z2083⟩,⟨Z2910,(R Z7396 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5868,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6976,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R Z3232 u64 64),Z7486,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z5061,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u1 Z1672 1),Z6262,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,(R Z7081 u64 64),Z2599,Z2599⟩,⟨Z3527,(R Z7686 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5336,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,(R Z6670 u64 64),Z1962,Z1962⟩,⟨(R u117 Z2782 117),(R Z7248 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z257,Z4268,Z257,Z257⟩,⟨Z1180,Z5686,Z1180,Z1180⟩,⟨Z2189,Z6893,Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R Z7423 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,Z4634,Z546,Z546⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6026 u64 64),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u15 Z2420 15),(R Z6996 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7520 u92 92),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5109,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1760 u106 106),Z6318,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,(R Z7120 u92 92),Z2646,Z2646⟩,⟨Z3582,(R (R Z7726 u64 64) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3884,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨(R u103 Z2011 103),Z6736,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2833 117),Z7281,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4374,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),Z5800,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2236 u123 123),Z6914,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2979 121),(R Z7442 u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4666,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,Z6114,Z1505,Z1505⟩,⟨Z2461,Z7024,Z2461,Z2461⟩,⟨Z3359,(R Z7577 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z875,Z5170,Z875,Z875⟩,⟨(R u103 Z1803 103),Z6418,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2692 u60 60),(R Z7151 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3639,(R Z7766 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4161,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,Z5524,Z1121,Z1121⟩,⟨Z2030,Z6797,Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R Z7331 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4478,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5838,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u46 Z2299 46),Z6938,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7462,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4704,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6190 u92 92),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2504 u110 110),Z7048,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3465,(R Z7643 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z914,Z5196,Z914,Z914⟩,⟨(R u68 Z1851 68),(R (R Z6494 u92 92) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z7187 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5298,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6610,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),(R Z7228 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4206,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,Z5582,Z1162,Z1162⟩,⟨(R u57 Z2097 57),Z6871,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2920 57),(R Z7400 u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4594,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5962,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u46 Z2362 46),(R Z6981 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3237,Z7499,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z719 15),Z5071,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),Z6284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z7089,Z2607,Z2607⟩,⟨Z3536,(R (R Z7694 u92 92) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z5355,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1971 u110 110),Z6682,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2786 117),(R Z7255 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4287,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1195,Z5691,Z1195,Z1195⟩,⟨Z2207,(R Z6900 u64 64),Z2207,Z2207⟩,⟨(R (R u121 Z2945 121) u123 123),Z7428,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z555 4),Z4644,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z6038,Z1450,Z1450⟩,⟨Z2433,Z7003,Z2433,Z2433⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7525 u94 94),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R u96 Z804 96),Z5129,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1764 u106 106),Z6338,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2661 u123 123),(R (R Z7127 u64 64) u92 92),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3587,(R Z7738 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3954,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1090,Z5399,Z1090,Z1090⟩,⟨(R u103 Z2016 103),(R Z6753 u92 92),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2843 117),Z7290,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4393,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,Z5812,Z1231,Z1231⟩,⟨(R Z2241 u123 123),Z6920,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3013 57),(R Z7448 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4671,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6138,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,(R Z7030 u64 64),Z2472,Z2472⟩,⟨Z3380,(R (R Z7596 u64 64) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z888,Z5174,Z888,Z888⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u124 Z2697 124),(R Z7166 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3645,Z7782,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4167,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),Z5530,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u39 39),Z6803,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2897,(R Z7350 u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4485,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1289,Z5843,Z1289,Z1289⟩,⟨Z2332,Z6944,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7467 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4715,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1640 96),Z6214,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7053,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3473,(R Z7659 u64 64),Z3473,Z3473⟩⟩,⟨⟨(R Z938 u27 27),Z5223,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1859 68),(R Z6526 u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z7193,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),Z5249,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1865,(R Z6562 u94 94),Z1865,Z1865⟩,⟨(R u117 Z2740 117),Z7199,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4174,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z5559,Z1135,Z1135⟩,⟨(R u103 Z2060 103),Z6826,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2903,Z7367,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z415 65),Z4493,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5852,Z1302,Z1302⟩,⟨(R Z2345 u110 110),Z6951,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3180 u64 64),Z7474,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4720,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6234,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7072 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5308,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1935 46),Z6634,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2757 53),(R Z7237 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4238,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,Z5675,Z1167,Z1167⟩,⟨(R u121 Z2128 121),(R Z6883 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z7410 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4616,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5982,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R u15 Z2405 15),(R Z6987 u92 92),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3263 u123 123),Z7507,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u15 Z724 15),Z5082,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u42 Z1720 42),Z6302,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2613,(R Z7107 u92 92),Z2613,Z2613⟩,⟨Z3547,(R (R Z7704 u64 64) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5362,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1976 u110 110),Z6716,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2806,Z7263,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z289 15),Z4294,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1210 96),Z5704,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2219,(R Z6906 u92 92),Z2219,Z2219⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7434 u92 92) u94 94),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4652,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,Z6082,Z1473,Z1473⟩,⟨(R u103 Z2444 103),Z7009,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3337,(R Z7545 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),Z5158,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z6358 u92 92),Z1789,Z1789⟩,⟨Z2667,(R Z7134 u94 94),Z2667,Z2667⟩,⟨Z3595,(R Z7749 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4127,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,Z5407,Z1101,Z1101⟩,⟨(R u103 Z2023 103),Z6781,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7298,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4402,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),Z5821,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u124 Z2274 124),Z6929,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7454,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4679,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1568,Z6162,Z1568,Z1568⟩,⟨Z2488,Z7038,Z2488,Z2488⟩,⟨Z3415,Z7630,Z3415,Z3415⟩⟩,⟨⟨Z899,Z5182,Z899,Z899⟩,⟨(R u4 Z1831 4),Z6470,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2706 124),Z7176,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3694,Z7805,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),Z5281,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6578,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2744 117),(R Z7205 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,Z4182,Z175,Z175⟩,⟨Z1153,Z5567,Z1153,Z1153⟩,⟨(R u103 Z2066 103),(R Z6845 u94 94),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2907,(R Z7387 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),Z4500,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5862,Z1322,Z1322⟩,⟨(R u46 Z2350 46),(R Z6971 u92 92),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7480,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z712 15),Z4732,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6246,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2582,Z7077,Z2582,Z2582⟩,⟨Z3503,Z7675,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5332,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1951,(R Z6652 u64 64),Z1951,Z1951⟩,⟨(R u53 Z2762 53),(R Z7245 u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4250,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1175,Z5680,Z1175,Z1175⟩,⟨(R u42 Z2151 42),Z6887,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2933 121),Z7420,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4624,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6006,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2413,(R Z6992 u94 94),Z2413,Z2413⟩,⟨(R u96 Z3299 96),(R Z7513 u92 92),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z758,Z5103,Z758,Z758⟩,⟨Z1741,Z6313,Z1741,Z1741⟩,⟨Z2636,Z7115,Z2636,Z2636⟩,⟨Z3566,(R (R Z7722 u64 64) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5389,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2008 103),Z6728,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2817 53),Z7275,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4308,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1217 96),Z5795,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2228,Z6910,Z2228,Z2228⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7438 u92 92),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4657,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u94 94),(R Z6100 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 Z2456 46),Z7020,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3353,(R Z7567 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z859,Z5164,Z859,Z859⟩,⟨(R u103 Z1797 103),Z6394,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2679,(R Z7144 u64 64),Z2679,Z2679⟩,⟨Z3613,(R (R Z7758 u64 64) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4143,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1114,Z5414,Z1114,Z1114⟩,⟨(R u103 Z2027 103),Z6790,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2881 u64 64),(R Z7306 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4414,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z5831,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2287 124),(R Z6935 u92 92),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),Z7459,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4693,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1581 96),Z6174,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2499,Z7044,Z2499,Z2499⟩,⟨Z3424,(R Z7640 u92 92),Z3424,Z3424⟩⟩,⟨⟨Z908,Z5189,Z908,Z908⟩,⟨(R u4 Z1837 4),Z6486,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z7182,Z2715,Z2715⟩,⟨Z3727,(R Z7826 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z5294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6600 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2749 117),Z7224,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4187,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,Z5575,Z1158,Z1158⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6860,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2911,(R Z7397 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),Z4512,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5871,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u46 Z2356 46),Z6977,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3233 u64 64),(R Z7487 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z5066,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),Z6266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,Z7083,Z2601,Z2601⟩,⟨Z3530,(R Z7687 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3839,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1018 u92 92),Z5338,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1963,(R Z6672 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2783 117),(R Z7251 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4282,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1181,Z5687,Z1181,Z1181⟩,⟨Z2194,Z6895,Z2194,Z2194⟩,⟨(R u121 Z2942 121),(R Z7424 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4641,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z6028 u64 64),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2428,(R Z6998 u94 94),Z2428,Z2428⟩,⟨(R u96 Z3305 96),(R (R Z7521 u64 64) u92 92),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5111,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1761,Z6322,Z1761,Z1761⟩,⟨Z2649,(R Z7122 u92 92),Z2649,Z2649⟩,⟨Z3583,(R (R Z7731 u64 64) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1081,Z5396,Z1081,Z1081⟩,⟨(R u103 Z2012 103),Z6745,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2834 117),(R Z7282 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4376,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,Z5801,Z1224,Z1224⟩,⟨(R Z2238 u123 123),Z6915,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2981 121),(R (R Z7443 u64 64) u92 92),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4667,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1507,Z6118,Z1507,Z1507⟩,⟨(R u46 Z2465 46),Z7025,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3373,(R Z7583 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z882,Z5171,Z882,Z882⟩,⟨Z1805,Z6426,Z1805,Z1805⟩,⟨Z2693,(R Z7157 u64 64),Z2693,Z2693⟩,⟨Z3641,(R (R Z7767 u64 64) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4162,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),Z5525,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z6798,Z2044,Z2044⟩,⟨Z2891,Z7334,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),Z4480,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z5839,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z6940,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7463,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4706,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1588 96),Z6202,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2506 u110 110),Z7050,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3470,(R Z7649 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z915,Z5201,Z915,Z915⟩,⟨(R u68 Z1853 68),(R Z6502 u92 92),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z7190,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,(R Z7836 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z5301,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6618,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,Z7229,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z4224,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,Z5583,Z1163,Z1163⟩,⟨(R u121 Z2121 121),(R Z6873 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7401 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4596,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1378 91),Z5966,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R (R Z6982 u92 92) u94 94),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3246,(R Z7500 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z720 15),Z5074,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),Z6286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z7090,Z2608,Z2608⟩,⟨Z3538,(R (R Z7695 u92 92) u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z5356,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),(R Z6688 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2787 117),(R (R Z7256 u64 64) u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4288,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),Z5692,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,Z6901,Z2210,Z2210⟩,⟨Z2946,Z7429,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),Z4646,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨(R u103 Z2435 103),Z7004,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u96 Z3310 96),(R Z7528 u94 94),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z811,Z5131,Z811,Z811⟩,⟨Z1765,Z6340,Z1765,Z1765⟩,⟨Z2662,(R Z7128 u94 94),Z2662,Z2662⟩,⟨Z3589,(R (R Z7740 u64 64) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3959,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1093,Z5401,Z1093,Z1093⟩,⟨(R u103 Z2018 103),Z6761,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7291 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4394,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5816,Z1235,Z1235⟩,⟨Z2242,(R Z6921 u92 92),Z2242,Z2242⟩,⟨(R u124 Z3089 124),(R Z7450 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u15 Z615 15),Z4672,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6142,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2479 u64 64),Z7034,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3382,(R Z7604 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z890,Z5176,Z890,Z890⟩,⟨(R u4 Z1822 4),(R Z6448 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z7170,Z2698,Z2698⟩,⟨Z3649,Z7784,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4168,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z5551,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2056,(R Z6805 u64 64),Z2056,Z2056⟩,⟨Z2898,(R (R Z7352 u64 64) u92 92),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4486,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1294,Z5845,Z1294,Z1294⟩,⟨Z2334,(R Z6945 u64 64),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7468,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4716,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 Z1641 96),Z6222,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3488,Z7660,Z3488,Z3488⟩⟩,⟨⟨Z940,Z5227,Z940,Z940⟩,⟨(R u68 Z1860 68),(R (R Z6532 u64 64) u92 92),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z7194,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z952 91),Z5251,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1871,(R (R Z6566 u64 64) u94 94),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z7200,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4175,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,Z5561,Z1137,Z1137⟩,⟨(R u103 Z2061 103),(R Z6828 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2904,Z7368,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),Z4496,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,Z5855,Z1305,Z1305⟩,⟨(R Z2346 u110 110),(R Z6958 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3205 u110 110),Z7476,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z709 15),Z4729,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6236,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2560,Z7073,Z2560,Z2560⟩,⟨Z3496,Z7671,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5309,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z6642,Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R (R Z7238 u92 92) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z4239,Z225,Z225⟩,⟨Z1169,Z5676,Z1169,Z1169⟩,⟨(R Z2131 u106 106),Z6884,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),(R Z7412 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,Z4618,Z493,Z493⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5994,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2407,(R Z6989 u92 92),Z2407,Z2407⟩,⟨(R u124 Z3295 124),Z7509,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u15 Z725 15),Z5083,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u42 Z1726 42),(R Z6306 u92 92),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2623,(R Z7108 u94 94),Z2623,Z2623⟩,⟨Z3548,(R Z7707 u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z5382,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2004 103),Z6717,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2807 53),(R Z7264 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4295,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1212,Z5707,Z1212,Z1212⟩,⟨Z2220,(R Z6907 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2955 57),(R Z7435 u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4653,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,Z6090,Z1487,Z1487⟩,⟨(R Z2450 u79 79),Z7013,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3341,Z7558,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),Z5159,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1792 103),(R Z6362 u94 94),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2669,(R (R Z7136 u64 64) u94 94),Z2669,Z2669⟩,⟨Z3596,(R Z7751 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4128,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5410,Z1103,Z1103⟩,⟨(R u103 Z2024 103),(R Z6782 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2859,Z7301,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),Z4406,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5822,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u124 Z2276 124),Z6930,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),Z7455,(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4686,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1569 15),(R Z6166 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2489,Z7041,Z2489,Z2489⟩,⟨Z3417,(R Z7631 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z901,Z5185,Z901,Z901⟩,⟨(R u4 Z1833 4),Z6474,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2707 124),(R Z7177 u92 92),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3696,(R Z7807 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z961 91),Z5285,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1903 117),Z6590,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7206,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4183,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,Z5568,Z1155,Z1155⟩,⟨Z2070,(R (R Z6847 u64 64) u94 94),Z2070,Z2070⟩,⟨Z2908,Z7389,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,Z5864,Z1334,Z1334⟩,⟨(R u46 Z2351 46),(R Z6972 u94 94),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7481,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z713 15),Z5057,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1659,Z6258,Z1659,Z1659⟩,⟨Z2585,Z7079,Z2585,Z2585⟩,⟨Z3505,(R Z7677 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R u68 Z1008 68),Z5333,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,Z6654,Z1954,Z1954⟩,⟨(R u117 Z2780 117),(R Z7246 u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z251,Z4258,Z251,Z251⟩,⟨Z1176,Z5683,Z1176,Z1176⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6891 u94 94),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2934 121),Z7421,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4629,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6018,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u15 Z2414 15),(R Z6993 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u96 Z3300 96),(R Z7516 u92 92),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u15 Z767 15),Z5107,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1744,Z6314,Z1744,Z1744⟩,⟨Z2639,(R Z7117 u64 64),Z2639,Z2639⟩,⟨Z3568,(R Z7724 u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5390,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2009 103),(R Z6730 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2819 53),(R Z7277 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨(R u96 Z1219 96),Z5796,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2230,Z6911,Z2230,Z2230⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7439 u92 92),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4660,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1498 u94 94),Z6102,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2458 46),(R Z7021 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3355,Z7575,Z3355,Z3355⟩⟩,⟨⟨Z864,Z5165,Z864,Z864⟩,⟨Z1799,(R Z6400 u64 64),Z1799,Z1799⟩,⟨(R Z2690 u60 60),Z7145,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3620,(R Z7760 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4158,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z5417,Z1115,Z1115⟩,⟨(R u103 Z2028 103),(R Z6792 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2883 u64 64),(R Z7319 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4416,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5833,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2290 u106 106),(R Z6936 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3105,(R Z7460 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z680 78),Z4701,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1583 96),Z6182,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2500,Z7045,Z2500,Z2500⟩,⟨Z3425,(R Z7641 u92 92),Z3425,Z3425⟩⟩,⟨⟨Z911,Z5192,Z911,Z911⟩,⟨(R u4 Z1838 4),(R Z6489 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z7185,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3729,(R Z7831 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z5296,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6602,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2750 117),(R Z7226 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4190,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5576,Z1160,Z1160⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6862 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2914 57),Z7398,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,Z4590,Z436,Z436⟩,⟨(R Z1338 u92 92),Z5954,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6979,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R Z3234 u64 64),(R Z7488 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z5067,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1692 65),Z6270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z7086,Z2602,Z2602⟩,⟨Z3531,(R (R Z7688 u92 92) u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z5339,Z1023,Z1023⟩,⟨Z1966,Z6678,Z1966,Z1966⟩,⟨(R u117 Z2784 117),(R Z7252 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4285,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1182,Z5688,Z1182,Z1182⟩,⟨Z2196,Z6898,Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z7425,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4642,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6030,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u103 Z2429 103),(R Z6999 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u96 Z3306 96),(R Z7522 u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5113,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1762 u106 106),Z6326,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,(R Z7123 u92 92),Z2658,Z2658⟩,⟨Z3585,(R (R Z7732 u64 64) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3886,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1087,Z5397,Z1087,Z1087⟩,⟨(R u103 Z2013 103),(R Z6747 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7284,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4390,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),Z5802,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2239 u123 123),(R Z6916 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3010 57),(R Z7444 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4668,Z599,Z599⟩,⟨Z1509,(R Z6126 u92 92),Z1509,Z1509⟩,⟨(R u46 Z2467 46),(R Z7026 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3375,(R Z7586 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z885,Z5172,Z885,Z885⟩,⟨(R u103 Z1808 103),Z6430,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2694 124),(R Z7162 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3642,(R (R Z7768 u64 64) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4164,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),Z5526,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,Z6800,Z2047,Z2047⟩,⟨Z2892,Z7340,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),Z4482,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z5841,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,Z6941,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7465,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4713,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 Z1592 91),Z6206,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7051,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R (R Z7651 u64 64) u94 94),Z3471,Z3471⟩⟩,⟨⟨Z916,Z5206,Z916,Z916⟩,⟨(R u68 Z1854 68),(R Z6522 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),(R Z7191 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3741,(R Z7847 u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5303,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z7232,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4228,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,Z5586,Z1164,Z1164⟩,⟨(R u121 Z2123 121),Z6875,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z7402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4602,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1379 91),Z5970,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,(R Z6983 u92 92),Z2401,Z2401⟩,⟨Z3247,(R Z7501 u92 92),Z3247,Z3247⟩⟩,⟨⟨(R u15 Z721 15),Z5076,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1703 65),(R Z6292 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,Z7092,Z2609,Z2609⟩,⟨Z3540,(R (R (R Z7696 u64 64) u92 92) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z5357,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,Z6702,Z1973,Z1973⟩,⟨(R u117 Z2788 117),Z7259,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4290,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1205,Z5696,Z1205,Z1205⟩,⟨Z2211,Z6902,Z2211,Z2211⟩,⟨(R u57 Z2951 57),Z7431,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4648,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,Z6054,Z1470,Z1470⟩,⟨(R u103 Z2438 103),Z7006,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3317,(R (R Z7530 u64 64) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z5134,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z6342,Z1773,Z1773⟩,⟨(R Z2663 u123 123),(R Z7129 u94 94),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3591,(R Z7743 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3967,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1098,Z5402,Z1098,Z1098⟩,⟨(R u103 Z2020 103),(R Z6763 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2845 117),(R Z7292 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4396,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5817,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2243 42),Z6923,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3090 124),(R Z7451 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z619,Z4673,Z619,Z619⟩,⟨(R (R Z1526 u14 14) u32 32),Z6146,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2485,(R Z7035 u64 64),Z2485,Z2485⟩,⟨Z3384,Z7607,Z3384,Z3384⟩⟩,⟨⟨Z894,Z5177,Z894,Z894⟩,⟨(R u4 Z1825 4),(R Z6454 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2700 124),(R Z7171 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3651,Z7788,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4169,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z5552,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2057 103),(R Z6817 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2900,(R Z7359 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z395 1),Z4488,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1299,Z5846,Z1299,Z1299⟩,⟨Z2336,Z6947,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7471,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4717,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 Z1642 96),Z6224,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7068,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,Z7662,Z3489,Z3489⟩⟩,⟨⟨(R Z941 u27 27),Z5228,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1862 68),(R Z6538 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z7195,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28927 ok28927)
