import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s26238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566926499884) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 94566456524844) (lf 11611234467) (lf 11611234467)) (node (lf 118211661586583) (lf 119855223963738) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 1153011674090078222) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1646745) (lf 9060335670) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593337364) (lf 5234966580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585318752055656480) (lf 140747018821646) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3293455) (lf 8191246163922941165590) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 131950321729614) (lf 14161207443) (lf 14161207443)) (node (lf 56630687899719) (lf 131948912164918) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133264657432618) (lf 1022425978070679588) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506491) (lf 846766896073637924) (lf 3506491) (lf 3506491))) (node (node (lf 1826959) (lf 136347898544135) (lf 1826959) (lf 1826959)) (node (lf 1062962225558880396) (lf 136347898544186) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818464107210014896) (lf 124808529150032) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3482023) (lf 999906875724759108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 119855693643822) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 138546787024942) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885015) (lf 138546921832548) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 1153040261392826382) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 119855827861562) (lf 11476787339) (lf 11476787339)) (node (lf 11511308765289616048152) (lf 112158642372660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 108203214782563847118798918) (lf 1130525562193559572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 1153035864151556122) (lf 3244315) (lf 3244315))) (node (node (lf 14429642899) (lf 1117010364392734806) (lf 14429642899) (lf 14429642899)) (node (lf 7047028807) (lf 1117019159478976566) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 1022418282294476848) (lf 7584194661) (lf 7584194661)) (node (lf 3375437) (lf 1153030367398641702) (lf 3375437) (lf 3375437))) (node (node (lf 88255274414891845003001860) (lf 94563234906156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7583965261) (lf 1117004865827799116) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 140753059471464) (lf 2023669) (lf 2023669)) (node (lf 3375485) (lf 1044949469739319376) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1613957) (lf 8925921332) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457934) (lf 8456192046) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1126021967331868874) (lf 1022407284762116108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1720444884832075870) (lf 1153011674492731412) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 9961448974183116652550) (lf 9060728890) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548461) (lf 126450683117620) (lf 1548461) (lf 1548461)) (node (lf 66527500755017) (lf 140754333909014) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309863) (lf 972880879511109664) (lf 3309863) (lf 3309863))) (node (node (lf 12416393365) (lf 131948912345095) (lf 12416393365) (lf 12416393365)) (node (lf 15638143177) (lf 119852807864378) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399170220) (lf 999900278990553144) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3440987) (lf 7969930285327948841008) (lf 3440987) (lf 3440987))) (node (node (lf 1035920284480454790) (lf 94566456148012) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1761491) (lf 119853479051342) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 6936714439023520940044) (lf 8121131109) (lf 8121131109)) (lf 8925921287))) (node (node (node (lf 598041) (lf 126450682724357) (lf 598041) (lf 598041)) (node (lf 16174686377) (lf 8456536110) (lf 16174686377) (lf 16174686377)) (node (lf 69825364451415) (lf 1022398488803180558) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 6936714444521079078934) (lf 3178761) (lf 3178761))) (node (node (lf 14026940559) (lf 1117004865827602439) (lf 14026940559) (lf 14026940559)) (node (lf 4765294659) (lf 119852807700534) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664621465800) (lf 124809065988128) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473717) (lf 122052099670048) (lf 3473717) (lf 3473717))) (node (node (lf 12684845197) (lf 1135033558995271782) (lf 12684845197) (lf 12684845197)) (node (lf 51132727140365) (lf 1117012562409111610) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992464) (lf 1022431477776384068) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408231) (lf 999900278654992440) (lf 3408231) (lf 3408231))) (node (node (lf 15637749927) (lf 981879282807193644) (lf 15637749927) (lf 15637749927)) (node (lf 1098997070428668052) (lf 8855419057754612645974) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986798679) (lf 972854491500707852) (lf 7986798679) (lf 7986798679)) (lf 94566926106668)))) (node (node (node (node (lf 548871) (lf 8925921326) (lf 548871) (lf 548871)) (node (lf 33538124898341) (lf 9298239971626505338924) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360888) (lf 1153018271159943182) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1006739467) (lf 9060515894) (lf 1006739467) (lf 1006739467)) (node (lf 11437512781245968695334) (lf 131948912001076) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 843875) (lf 124804502126612) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 1153035863883120662) (lf 3227925) (lf 3227925))) (node (node (lf 10182836929063844724740) (lf 138546787237893) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 98531217821732469624815622) (lf 1035945568885194806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 1044959919126413348) (lf 1941707) (lf 1941707)) (node (lf 3547567) (lf 1153030367264423972) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 138546921832455) (lf 2617548835) (lf 2617548835)) (node (lf 44535523106831) (lf 1035940071326990412) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818463007429755056) (lf 140752723771472) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3424627) (lf 8191327255104513048646) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 126452763508782) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 131948911968302) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711884953) (lf 9298276032309361573990) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 1153043559927758862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9887652990688889487364) (lf 126452763508794) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064422427) (lf 138546787237940) (lf 33539064422427) (lf 33539064422427)) (node (lf 128108608413863) (lf 124804636344342) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 140748494503968) (lf 3244321) (lf 3244321))) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 5973352521) (lf 131949851967542) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 1022431476434206768) (lf 8389501029) (lf 8389501029)) (node (lf 3440975) (lf 1153035864956862502) (lf 3440975) (lf 3440975))) (node (node (lf 92370051022980) (lf 1080958476085526572) (lf 92370051022980) (lf 92370051022980)) (node (lf 132505178579089) (lf 9150621000632472748108) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219)) (node (lf 3473789) (lf 1153049061915164752) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 3892740103) (lf 319495) (lf 319495)) (node (lf 26941189365777) (lf 117653516173358) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241869901) (lf 846753702403866636) (lf 6241869901) (lf 6241869901)) (node (lf 17249050865) (lf 1153022669609173012) (lf 17249050865) (lf 17249050865))) (node (node (lf 1140973581) (lf 981896877879017548) (lf 1140973581) (lf 1140973581)) (node (lf 1548473) (lf 8456536116) (lf 1548473) (lf 1548473)) (node (lf 66527500738633) (lf 1022431474957811738) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522861) (lf 972885277557686304) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707979) (lf 136348502524004) (lf 50031738707979) (lf 50031738707979)) (node (lf 6107553867) (lf 136347495546938) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 891816086956720188) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 999895880608481328) (lf 3375457) (lf 3375457))) (node (node (lf 3288670247) (lf 981879282807029804) (lf 3288670247) (lf 3288670247)) (node (lf 14698602707) (lf 119855223881806) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 1153012773467504652) (lf 7852564533) (lf 7852564533)) (lf 126452897726469))) (node (node (node (lf 1187975) (lf 136348368306228) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 131949851967534) (lf 3959857203) (lf 3959857203)) (node (lf 14967062742) (lf 1022408384407977998) (lf 14967062742) (lf 14967062742)) (node (lf 3293449) (lf 1153012774138593302) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1135019264605519879) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 136347495383094) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579047833768) (lf 127558583386144) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424567) (lf 140753058463776) (lf 3424567) (lf 3424567))) (node (node (lf 12617728148) (lf 1117024657037197319) (lf 12617728148) (lf 12617728148)) (node (lf 100344827885064449117683724) (lf 131948912345146) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192074417) (lf 1044959921273897028) (lf 132507192074417) (lf 132507192074417)) (node (lf 3228009) (lf 1153030368875036732) (lf 3228009) (lf 3228009))) (node (node (lf 12416589993) (lf 94566456344620) (lf 12416589993) (lf 12416589993)) (node (lf 48934106488855) (lf 1135024762163855446) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1153043559793541132) (lf 16712130775) (lf 16712130775)) (lf 94564711235591)))) (node (node (node (node (lf 286739) (lf 3892690951) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 1135001672554086444) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798001593970114710) (lf 1135026961321525338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854496202495295672) (lf 1153029266276384782) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1812062219) (lf 138546787041287) (lf 1812062219) (lf 1812062219)) (node (lf 31339772813353) (lf 112155421147188) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 1153043560464629782) (lf 3162391) (lf 3162391))) (node (node (lf 1220755) (lf 8926511182) (lf 1220755) (lf 1220755)) (node (lf 1035937878814244998) (lf 1080983764853276726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958091) (lf 846767996055027750) (lf 1958091) (lf 1958091)) (node (lf 3293509) (lf 140748494962724) (lf 3293509) (lf 3293509))) (node (node (lf 12013838499) (lf 981879282806931500) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644900102929465414) (lf 9150548943038434689100) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 140754334449752) (lf 958515) (lf 958515)) (node (lf 3252619) (lf 8560289158177139441734) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 136348368306222) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 5234966574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133398278171) (lf 1135039055949430896) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975724) (lf 1153003977911222292) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11610988683) (lf 136348502523962) (lf 11610988683) (lf 11610988683)) (node (lf 11585104749883086422042) (lf 1117010363385823284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394278) (lf 1022425977131155478) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 936845484885409824) (lf 3195173) (lf 3195173))) (node (node (lf 3825410069) (lf 1135026961187028997) (lf 3825410069) (lf 3825410069)) (node (lf 14027399367) (lf 963882476215304250) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 1044959919931719728) (lf 8389500973) (lf 8389500973)) (node (lf 3244369) (lf 1153043561538371622) (lf 3244369) (lf 3244369))) (node (node (lf 30239724199971) (lf 94561892745260) (lf 30239724199971) (lf 30239724199971)) (node (lf 131955422757008) (lf 9298239989218691383372) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023603) (lf 1153003977374351372) (lf 2023603) (lf 2023603)) (node (lf 3383707) (lf 1153043564893814872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 8926117940) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 138546787237934) (lf 62125695672337) (lf 62125695672337)) (node (lf 1826911) (lf 1022431474018287628) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 1153029266679037972) (lf 3260675) (lf 3260675))) (node (node (lf 2214731789) (lf 112159246549068) (lf 2214731789) (lf 2214731789)) (node (lf 2105529) (lf 1117024657037197364) (lf 2105529) (lf 2105529)) (node (lf 108807751456828358694338600) (lf 124806381305888) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178801) (lf 114355383959584) (lf 3178801) (lf 3178801))) (node (node (lf 1270064576834265098) (lf 8926511204) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13758980235) (lf 1035945568885194810) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 103360737542204) (lf 7449927727) (lf 7449927727)) (node (lf 3490145) (lf 1153029269094957112) (lf 3490145) (lf 3490145))) (node (node (lf 3825541157) (lf 1135001672419328044) (lf 3825541157) (lf 3825541157)) (node (lf 14161584277) (lf 1135033558256894030) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 1153022669072302092) (lf 2023543) (lf 2023543)) (lf 94561490010117))) (node (node (node (lf 1187973) (lf 138546787024903) (lf 1187973) (lf 1187973)) (node (lf 31339638579237) (lf 3892756532) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376071249) (lf 1022424877082640398) (lf 6376071249) (lf 6376071249)) (node (lf 3244301) (lf 828744800982728726) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 117656670355534) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 963882476215304246) (lf 55530505183301) (lf 55530505183301)) (node (lf 893003) (lf 1022408385884373028) (lf 893003) (lf 893003)) (node (lf 3211577) (lf 6936768495413189017636) (lf 3211577) (lf 3211577))) (node (node (lf 1269911) (lf 131949851967495) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 1080990361923141690) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 124807858061382) (lf 132507057856689) (lf 132507057856689)) (node (lf 3441003) (lf 972880879779774524) (lf 3441003) (lf 3441003))) (node (node (lf 3154485291) (lf 981879283478380588) (lf 3154485291) (lf 3154485291)) (node (lf 65426780905495) (lf 9298239994716249522262) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543863466164312) (lf 8191029986742780477454) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1080958476085460999)))) (node (node (node (node (lf 1335429) (lf 8926117934) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 119852807651374) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8120901705) (lf 1117024657037197412) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 7969930266636251168782) (lf 1007707) (lf 1007707))) (node (node (lf 10403029131) (lf 112159246352442) (lf 10403029131) (lf 10403029131)) (node (lf 66524279119897) (lf 1035940071326974004) (lf 66524279119897) (lf 66524279119897)) (node (lf 107598678076773038304280612) (lf 1022425976996937748) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 1153012774407028762) (lf 3293463) (lf 3293463))) (node (node (lf 10256777027746147745798) (lf 1035945570965700694) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1646665) (lf 131948912345142) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 124805710577702) (lf 2056363) (lf 2056363)) (node (lf 3227975) (lf 8560081975002093977638) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 94566456082476) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465229) (lf 9298140910026889052236) (lf 5436465229) (lf 5436465229)) (node (lf 811091) (lf 17181925468) (lf 811091) (lf 811091)) (node (lf 3449251) (lf 8191327260602071187536) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 8456093701) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 126450682773550) (lf 26941189349391) (lf 26941189349391)) (node (lf 104576584825608357357961290) (lf 1022398488668962828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703804) (lf 6493992585651732906004) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 13758734477) (lf 138547525812282) (lf 13758734477) (lf 13758734477)) (node (lf 68723570860077) (lf 1080983764853276724) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 1022439171270885398) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 140749299908640) (lf 3326245) (lf 3326245))) (node (node (lf 5973155865) (lf 126450683117573) (lf 5973155865) (lf 5973155865)) (node (lf 14564270277) (lf 1080976068271767610) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 1022420481854636088) (lf 16175177901) (lf 16175177901)) (node (lf 3277145) (lf 846773493143404592) (lf 3277145) (lf 3277145))) (node (node (lf 88859811120682653817520134) (lf 981879282806997036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 1135019264740130892) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 999876089398689804) (lf 1728691) (lf 1728691)) (node (lf 3506559) (lf 140753058463836) (lf 3506559) (lf 3506559)))) (node (node (node (lf 598023) (lf 119855827861556) (lf 598023) (lf 598023)) (node (lf 11879686313) (lf 1117012562409111598) (lf 11879686313) (lf 11879686313)) (node (lf 6376054863) (lf 1130525561656688652) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 82469546360854) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 1080976068271767559) (lf 5436088337) (lf 5436088337)) (node (lf 17248526513) (lf 136347898544180) (lf 17248526513) (lf 17248526513)) (node (lf 136904835915977) (lf 124807723647008) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 118753430536224) (lf 3309873) (lf 3309873))) (node (node (lf 14698111123) (lf 1117019159478976517) (lf 14698111123) (lf 14698111123)) (node (lf 44535388921869) (lf 117656200593466) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 1044959920737026108) (lf 16175194343) (lf 16175194343)) (node (lf 3424613) (lf 936849883737489464) (lf 3424613) (lf 3424613))) (node (node (lf 7046897705) (lf 8855355984270085161004) (lf 7046897705) (lf 7046897705)) (node (lf 16443285653) (lf 1135043453861691470) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 8191237151226128269324) (lf 8121147447) (lf 8121147447)) (lf 94561892663301))) (node (node (node (lf 1253521) (lf 8925954102) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 131948911968308) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241853473) (lf 124804099964942) (lf 6241853473) (lf 6241853473)) (node (lf 3162383) (lf 8191201127926667378710) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 8926298190) (lf 12013707411) (lf 12013707411)) (node (lf 13758931139) (lf 1117004865827602486) (lf 13758931139) (lf 13758931139)) (node (lf 909387) (lf 846766896543399972) (lf 909387) (lf 909387)) (node (lf 3359035) (lf 8560118002699601379364) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 1135043453861691399) (lf 1826971) (lf 1826971)) (node (lf 1062963875027697860) (lf 1117024657037197370) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419314353) (lf 140752723689542) (lf 141303419314353) (lf 141303419314353)) (node (lf 3375473) (lf 140750105575484) (lf 3375473) (lf 3375473))) (node (node (lf 3154468899) (lf 9298140892434703007788) (lf 3154468899) (lf 3154468899)) (node (lf 119311441748119) (lf 1135024762298269782) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 936826793187606542) (lf 136905775325369) (lf 136905775325369)) (lf 1135001672419213317))))) (node (node (node (node (node (lf 155653) (lf 94566456066055) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 8855473077860397006892) (lf 11611234443) (lf 11611234443)) (node (lf 122609976533143) (lf 8855473103149164445786) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 8191102044336818536462) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1646761) (lf 117656804573238) (lf 1646761) (lf 1646761)) (node (lf 93091568007182266614972436) (lf 117653516009524) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1585318752055590944) (lf 140754333843470) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3326223) (lf 1153030366324899862) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 131950455947342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834057990211) (lf 138546787237942) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958125) (lf 1022431475628900388) (lf 1958125) (lf 1958125)) (node (lf 3522875) (lf 8191201135623248773156) (lf 3522875) (lf 3522875))) (node (node (lf 122056126677134) (lf 136348502573176) (lf 122056126677134) (lf 122056126677134)) (node (lf 1062963875027648652) (lf 138546921832506) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8892402629997261095088) (lf 1022439175163199568) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3539313) (lf 936857580318883910) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597575) (lf 119855827861550) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 8456142894) (lf 130304007577765) (lf 130304007577765)) (node (lf 136903762043081) (lf 9150666050922397696102) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329366109) (lf 999877188910809102) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624270987) (lf 6711361541) (lf 13624270987) (lf 13624270987)) (node (lf 16711622825) (lf 119852807864372) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563847118798886) (lf 1044959918052671508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1153040262198132762) (lf 3277083) (lf 3277083))) (node (node (lf 963853893275631750) (lf 1135024762902249558) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5436416069) (lf 1135033558256894006) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 846773493613166640) (lf 8389533805) (lf 8389533805)) (node (lf 3457357) (lf 7969930279830390702118) (lf 3457357) (lf 3457357))) (node (node (lf 88255274414894044227608580) (lf 963864884029063212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 62127843418129) (lf 1135019264605716556) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 639588115048153100) (lf 2056437) (lf 2056437)) (node (lf 3391869) (lf 140751447752784) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 9060139060) (lf 1105927) (lf 1105927)) (node (lf 11142328842320922066958) (lf 1035940071326973998) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1126021967331868826) (lf 1022408384273760268) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14093884496544902529118) (lf 1153012774004375572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9961593089371192508422) (lf 112159112151116) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16980091053) (lf 131948912345140) (lf 16980091053) (lf 16980091053)) (node (lf 66527500754985) (lf 124804904779802) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375405) (lf 103360267517984) (lf 3375405) (lf 3375405))) (node (node (lf 14563877013) (lf 131950455947364) (lf 14563877013) (lf 14563877013)) (node (lf 1663051) (lf 6711525434) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1044959920468590648) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 936845485690978352) (lf 3473755) (lf 3473755))) (node (node (lf 126455112851590) (lf 918828887084318764) (lf 126455112851590) (lf 126455112851590)) (node (lf 1794259) (lf 1080983764853276750) (lf 1794259) (lf 1794259)) (node (lf 8121131061) (lf 7674584201973245181964) (lf 8121131061) (lf 8121131061)) (lf 9060171781))) (node (node (node (lf 598057) (lf 126452763508788) (lf 598057) (lf 598057)) (node (lf 16174686353) (lf 1135033558256893998) (lf 16174686353) (lf 16174686353)) (node (lf 69825364451407) (lf 1022399588314824718) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 8191093041535610290198) (lf 3211529) (lf 3211529))) (node (node (lf 11879456909) (lf 1117004866834595916) (lf 11879456909) (lf 11879456909)) (node (lf 5570650179) (lf 6711361590) (lf 5570650179) (lf 5570650179)) (node (lf 1117024664621465768) (lf 15234465824) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522869) (lf 127550328897568) (lf 3522869) (lf 3522869))) (node (node (lf 12684796045) (lf 126452293746693) (lf 12684796045) (lf 12684796045)) (node (lf 59928820162573) (lf 1135026961187029050) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510992432) (lf 1022435875822960708) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424615) (lf 140749837140024) (lf 3424615) (lf 3424615))) (node (node (lf 11879653541) (lf 94564711514156) (lf 11879653541) (lf 11879653541)) (node (lf 134154513055892) (lf 9298140915524447191126) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798647) (lf 8191327223218675843084) (lf 7986798647) (lf 7986798647)) (lf 981879285692973100)))) (node (node (node (node (lf 155659) (lf 9060139054) (lf 155659) (lf 155659)) (node (lf 33538124898317) (lf 1080958477025542188) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798002144061571222) (lf 1080983765792981082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 1153022669206519822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812045835) (lf 126452897726518) (lf 1812045835) (lf 1812045835)) (node (lf 11437512781245968695318) (lf 136347495383092) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 811075) (lf 1022407285298987028) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 1153040261929697302) (lf 3277077) (lf 3277077))) (node (node (lf 1243022086067363844) (lf 138547391594574) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 127008023060679) (lf 1117010363385823286) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 140752723410980) (lf 1941675) (lf 1941675)) (node (lf 3178821) (lf 936838888621211684) (lf 3178821) (lf 3178821))) (node (node (lf 87650737709102135901454371) (lf 138547525828732) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 52232238784527) (lf 1135019264605536332) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 140754334384208) (lf 974965) (lf 974965)) (node (lf 3473779) (lf 1153040265150922822) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597587) (lf 126452897726510) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 138546787041326) (lf 103915460010125) (lf 103915460010125)) (node (lf 1117012018962432152) (lf 1135033558391292006) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 1153049057485979662) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9887797105876965343236) (lf 131950321729594) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11585104750433446281258) (lf 8456355892) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 131407143297191) (lf 1022418280549646358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 936839987327189024) (lf 3277089) (lf 3277089))) (node (node (lf 3825410071) (lf 1080983766396960858) (lf 3825410071) (lf 3825410071)) (node (lf 7047094345) (lf 1135043453861691446) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1022435874480783408) (lf 7315693645) (lf 7315693645)) (node (lf 3457359) (lf 1153040263003439142) (lf 3457359) (lf 3457359))) (node (node (lf 94569074278532) (lf 1116987273641361452) (lf 94569074278532) (lf 94569074278532)) (node (lf 131955422757064) (lf 9298194953222417596492) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056439) (lf 6493920523659648335884) (lf 2056439) (lf 2056439)) (node (lf 3506557) (lf 999917870841036888) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 9060171828) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 119852807864366) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389369947) (lf 1022420478901846028) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 8191201126827155750932) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214731791) (lf 981896878013235276) (lf 2214731791) (lf 2214731791)) (node (lf 1548465) (lf 1080990361923141684) (lf 1548465) (lf 1548465)) (node (lf 66527500738601) (lf 124804905271322) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408175) (lf 140750642249760) (lf 3408175) (lf 3408175))) (node (node (lf 1270046982567772170) (lf 138546787418117) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 6107521091) (lf 138546787237946) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 936852083230507068) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 140749300269104) (lf 3408225) (lf 3408225))) (node (node (lf 3825541159) (lf 94564711350316) (lf 3825541159) (lf 3825541159)) (node (lf 14698569923) (lf 138546787418190) (lf 14698569923) (lf 14698569923)) (node (lf 16980582645) (lf 792710506405560332) (lf 16980582645) (lf 16980582645)) (lf 136348502523909))) (node (node (node (lf 1253511) (lf 136347495333895) (lf 1253511) (lf 1253511)) (node (lf 3959873587) (lf 1135043453861691438) (lf 3959873587) (lf 3959873587)) (node (lf 6376104025) (lf 1022413881966198798) (lf 6376104025) (lf 6376104025)) (node (lf 3326217) (lf 8191147084731138834454) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 1135019265344110668) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 138546787074102) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621220008) (lf 17180680224) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473719) (lf 7305658340891777351716) (lf 3473719) (lf 3473719))) (node (node (lf 12617728140) (lf 1135039056419192944) (lf 12617728140) (lf 12617728140)) (node (lf 100344827939109294114947084) (lf 136347495727162) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419363537) (lf 140752723673156) (lf 141303419363537) (lf 141303419363537)) (node (lf 3309929) (lf 7969930291925018607676) (lf 3309929) (lf 3309929))) (node (node (lf 15637815465) (lf 8043744281021662281772) (lf 15637815465) (lf 15637815465)) (node (lf 52232641470487) (lf 8855473100950141190230) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781975) (lf 1153049057351761932) (lf 16577781975) (lf 16577781975)) (lf 1035922479140667397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060171822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 3624304686) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777753) (lf 1080990361923141732) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 891790797719519246) (lf 2056315) (lf 2056315))) (node (node (lf 2885804043) (lf 138547525812278) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136309) (lf 963882476215304244) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859747) (lf 846758100450377748) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 1153049058022850582) (lf 3211543) (lf 3211543))) (node (node (lf 1253525) (lf 9060728910) (lf 1253525) (lf 1253525)) (node (lf 8486466154191170060422) (lf 1135026961187029046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 1022424878693253158) (lf 1958059) (lf 1958059)) (node (lf 3342661) (lf 1153043561404153892) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 1080958476085477420) (lf 11476983971) (lf 11476983971)) (node (lf 100949364644900102929465358) (lf 9298122895628379537484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 124809468690524) (lf 974947) (lf 974947)) (node (lf 3375481) (lf 1153043563685855302) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106501) (lf 136348502523950) (lf 106501) (lf 106501)) (node (lf 8707709976289488486540) (lf 117653516009518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133398212635) (lf 1135043453995942008) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131196) (lf 828743699054985236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13758472331) (lf 138546787074053) (lf 13758472331) (lf 13758472331)) (node (lf 1548349) (lf 1135024762163740724) (lf 1548349) (lf 1548349)) (node (lf 8781695141208057757862) (lf 1022431474689376278) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 972874282441244704) (lf 3227941) (lf 3227941))) (node (node (lf 5972893717) (lf 1135026961925505114) (lf 5972893717) (lf 5972893717)) (node (lf 14564270279) (lf 981896874993221690) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 140752723509296) (lf 7315497005) (lf 7315497005)) (node (lf 3424599) (lf 1153049059096592422) (lf 3424599) (lf 3424599))) (node (node (lf 56628540203047) (lf 918828887084285996) (lf 56628540203047) (lf 56628540203047)) (node (lf 131955422724240) (lf 1080976069211586636) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056403) (lf 1153006176397639692) (lf 2056403) (lf 2056403)) (node (lf 3408255) (lf 1153049062452035672) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1630343) (lf 9060335668) (lf 1630343) (lf 1630343)) (node (lf 11215841098488869093392) (lf 8456355886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6376087639) (lf 1022435872064864268) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 999880487445692436) (lf 3326211) (lf 3326211))) (node (node (lf 3288473613) (lf 1035940071326973957) (lf 3288473613) (lf 3288473613)) (node (lf 2105521) (lf 1135039055815114804) (lf 2105521) (lf 2105521)) (node (lf 108807751488355205487591464) (lf 124806918242336) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 999913472794427424) (lf 3211569) (lf 3211569))) (node (node (lf 1269907) (lf 9060728932) (lf 1269907) (lf 1269907)) (node (lf 14698504387) (lf 1080981565829988410) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 124807186972732) (lf 8523735119) (lf 8523735119)) (node (lf 3514795) (lf 8191246182614638837816) (lf 3514795) (lf 3514795))) (node (node (lf 7046766629) (lf 94566456180780) (lf 7046766629) (lf 7046766629)) (node (lf 16443449541) (lf 1117024657037197390) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 7674692288364302270476) (lf 8523817079) (lf 8523817079)) (lf 94566925893676))) (node (node (node (lf 1253509) (lf 138547525812276) (lf 1253509) (lf 1253509)) (node (lf 33538661834773) (lf 112155286749236) (lf 33538661834773) (lf 33538661834773)) (node (lf 6376071201) (lf 1022425976594284558) (lf 6376071201) (lf 6376071201)) (node (lf 3260685) (lf 8191183113528157863958) (lf 3260685) (lf 3260685))) (node (node (lf 3422740499) (lf 117656804573262) (lf 3422740499) (lf 3422740499)) (node (lf 11953832472922519257092) (lf 981896874993221686) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 747687706351681572) (lf 892971) (lf 892971)) (node (lf 3227961) (lf 8191147092427720228900) (lf 3227961) (lf 3227961))) (node (node (lf 14966546583) (lf 131950456062064) (lf 14966546583) (lf 14966546583)) (node (lf 130306155323589) (lf 1117019159478976570) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347121) (lf 1022439174492110918) (lf 141303419347121) (lf 141303419347121)) (node (lf 3457387) (lf 8191327249606954909756) (lf 3457387) (lf 3457387))) (node (node (lf 3020251171) (lf 8486484153190006341676) (lf 3020251171) (lf 3020251171)) (node (lf 103367511432038939215151174) (lf 1080981566769725526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 1153003977508569102) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1116987274514333740)))) (node (node (node (node (lf 1597573) (lf 9060335662) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 6711312430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8120901657) (lf 1135039055815114852) (lf 8120901657) (lf 8120901657)) (node (lf 1007675) (lf 936826793993306126) (lf 1007675) (lf 1007675))) (node (node (lf 11476770955) (lf 8926117946) (lf 11476770955) (lf 11476770955)) (node (lf 11511025036863824265240) (lf 1080976068271767604) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 1022431474555158548) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 1153018271965249562) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546404981246148614) (lf 1035945571099918422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4899528773) (lf 136347495727158) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 1044959919260631078) (lf 1663147) (lf 1663147)) (node (lf 3260743) (lf 8560118003799113007142) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 94561624293420) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843434573) (lf 981896877409255500) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 1044959923018727518) (lf 811059) (lf 811059)) (node (lf 3473785) (lf 8560262142076933308496) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155205) (lf 8926511150) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 131948912001070) (lf 26941189316623) (lf 26941189316623)) (node (lf 104576584825608357357961242) (lf 1022399588180606988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 7231862348601457147924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7527046280383705464964) (lf 8456192005) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 68723570810925) (lf 1117012562409111604) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 1130525562327777302) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 936849882931986464) (lf 3162407) (lf 3162407))) (node (node (lf 10268893333) (lf 126452763508836) (lf 10268893333) (lf 10268893333)) (node (lf 15638012101) (lf 1117004865827602490) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 1022424879901212728) (lf 16980484301) (lf 16980484301)) (node (lf 3342681) (lf 8191201142220318539824) (lf 3342681) (lf 3342681))) (node (node (lf 88859811120685952419553286) (lf 94564711317548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839151123) (lf 981902372551442510) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 140746883858444) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539327))) (node (node (node (lf 204817) (lf 8926298164) (lf 204817) (lf 204817)) (node (lf 132503030833321) (lf 1135026961187029038) (lf 132503030833321) (lf 132503030833321)) (node (lf 8523604055) (lf 1044959917515800588) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 140747554947094) (lf 3514795) (lf 3514795))) (node (node (lf 5436219409) (lf 1080976069815566412) (lf 5436219409) (lf 5436219409)) (node (lf 17248493745) (lf 138546921832500) (lf 17248493745) (lf 17248493745)) (node (lf 136904835915945) (lf 124807857881120) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 999917870841004064) (lf 3375413) (lf 3375413))) (node (node (lf 14698111115) (lf 1117019160485757030) (lf 14698111115) (lf 14698111115)) (node (lf 42336231399437) (lf 119853479051322) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108085478) (lf 140750105632828) (lf 16108085478) (lf 16108085478)) (node (lf 3457381) (lf 1153035866164822072) (lf 3457381) (lf 3457381))) (node (node (lf 11342766245) (lf 9150503889449974857772) (lf 11342766245) (lf 11342766245)) (node (lf 134154915823812) (lf 136347898544206) (lf 134154915823812) (lf 134154915823812)) (node (lf 8523800679) (lf 1153030365653811212) (lf 8523800679) (lf 8523800679)) (lf 94566925942828))) (node (node (node (lf 1384593) (lf 9060171830) (lf 1384593) (lf 1384593)) (node (lf 64325255864357) (lf 138546787041332) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241787937) (lf 1044959917650018318) (lf 6241787937) (lf 6241787937)) (node (lf 3211535) (lf 1153024868766679062) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 9060515918) (lf 14161191059) (lf 14161191059)) (node (lf 918844288368394372) (lf 1135019264605519926) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 1022420480512458788) (lf 909355) (lf 909355)) (node (lf 3391803) (lf 1153022670682914852) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 1135043454599921784) (lf 1237135) (lf 1237135)) (node (lf 936861435992506508) (lf 1135039055815114810) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789224625) (lf 140754334302278) (lf 132506789224625) (lf 132506789224625)) (node (lf 3408241) (lf 1153043563014766652) (lf 3408241) (lf 3408241))) (node (node (lf 3959808043) (lf 981879285223211052) (lf 3959808043) (lf 3959808043)) (node (lf 122610110881991) (lf 1080983764853358682) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956283609) (lf 972855590743441422) (lf 141303956283609) (lf 141303956283609)) (lf 1135001673023848492))))) (node (node (node (node (node (lf 90119) (lf 94567060717612) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 9298194935630231552044) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 9298194960918998990938) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 1153012773601722382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7379454317793767374980) (lf 119855827861558) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025196665124454420) (lf 119852807700532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585318751787155488) (lf 1022399588717477908) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3178773) (lf 936831192039817238) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 136348368306254) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 8456355894) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 1022435873675477028) (lf 1941731) (lf 1941731)) (node (lf 3244349) (lf 1153024869706203172) (lf 3244349) (lf 3244349))) (node (node (lf 158331889188880) (lf 138546921832453) (lf 158331889188880) (lf 158331889188880)) (node (lf 44535523139599) (lf 981896874993238092) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107209818288) (lf 1044959922079203408) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3359091) (lf 8191291226307494019142) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 8926298158) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 5234933806) (lf 103915728511117) (lf 103915728511117)) (node (lf 136903762043033) (lf 9298240003512342544486) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329235005) (lf 140747018567694) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7453250302387237781643) (lf 8926298170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622809) (lf 131948912164916) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563297027211302) (lf 140752723279892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 747687700647411744) (lf 3178785) (lf 3178785))) (node (node (lf 1253401) (lf 117656670683222) (lf 1253401) (lf 1253401)) (node (lf 5973286981) (lf 1117024657037197366) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 1022420481317765168) (lf 7584194637) (lf 7584194637)) (node (lf 3490125) (lf 936839988132839462) (lf 3490125) (lf 3490125))) (node (node (lf 95119098552483) (lf 981879282806980652) (lf 95119098552483) (lf 95119098552483)) (node (lf 101553901283135817486237712) (lf 112158642569292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 6493893502061884063756) (lf 2007267) (lf 2007267)) (node (lf 3416479) (lf 8560289163674697580624) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3892740101) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 1135019264605519918) (lf 1450033) (lf 1450033)) (node (lf 1126020317460381850) (lf 1022413881831981068) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224751857) (lf 1153018271562596372) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 79174434898054) (lf 112159246368844) (lf 79174434898054) (lf 79174434898054)) (node (lf 2072765) (lf 136347495727156) (lf 2072765) (lf 2072765)) (node (lf 66528037642341) (lf 846761398985261082) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440941) (lf 999902477677985824) (lf 3440941) (lf 3440941))) (node (node (lf 14564139161) (lf 136348368306276) (lf 14564139161) (lf 14564139161)) (node (lf 5302231115) (lf 126450682937402) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 140754334187576) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 972874282710007856) (lf 3490139) (lf 3490139))) (node (node (lf 1384489) (lf 94563234955308) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 1117012562409111630) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 8191093036038052151308) (lf 8389566565) (lf 8389566565)) (lf 9060335621))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726516) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1080961228892078224) (lf 126452293746734) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825364418639) (lf 124804099473422) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 1153011674626949142) (lf 3227913) (lf 3227913))) (node (node (lf 14026940557) (lf 1135019264605519877) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 126450682773558) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 124809468690464) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359031) (lf 17180622880) (lf 3359031) (lf 3359031))) (node (node (lf 103364428988556) (lf 126452897923174) (lf 103364428988556) (lf 103364428988556)) (node (lf 51132458639373) (lf 119855223881786) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510795824) (lf 124807723843652) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3457383) (lf 1153043562746331192) (lf 3457383) (lf 3457383))) (node (node (lf 12416524453) (lf 1116987273641574444) (lf 12416524453) (lf 12416524453)) (node (lf 134154915709076) (lf 981902374967394390) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986667575) (lf 1153040261258608652) (lf 7986667575) (lf 7986667575)) (lf 94564711235589)))) (node (node (node (node (lf 286731) (lf 3892690949) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 9298276000423524368428) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076770979996205891734) (lf 9298276025712291807322) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 846754801445732366) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2885787659) (lf 136348502523958) (lf 2885787659) (lf 2885787659)) (node (lf 11437512780695877238806) (lf 138546787074100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 811043) (lf 1022408384810631188) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 140747555438614) (lf 3293461) (lf 3293461))) (node (node (lf 10268876947) (lf 138546787237895) (lf 10268876947) (lf 10268876947)) (node (lf 127008023044291) (lf 1135024762163740726) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 140754334023716) (lf 1958115) (lf 1958115)) (node (lf 3195205) (lf 1153035864822644772) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 94561490026540) (lf 11208532131) (lf 11208532131)) (node (lf 43435743043599) (lf 112158642389068) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 124809066020952) (lf 958563) (lf 958563)) (node (lf 3506547) (lf 999907975236386886) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 131950321729582) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 8456159278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 9298276037806919712880) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 675621310113693716) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9887797121270128132100) (lf 131950455947322) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104750433446215706) (lf 981902372551442484) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 135805189808295) (lf 846759199962005526) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522851) (lf 972868784883023904) (lf 3522851) (lf 3522851))) (node (node (lf 5972893719) (lf 1117012563281772634) (lf 5972893719) (lf 5972893719)) (node (lf 7047159881) (lf 138546921832502) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 124806381666352) (lf 7315693613) (lf 7315693613)) (node (lf 3490127) (lf 999890383050342438) (lf 3490127) (lf 3490127))) (node (node (lf 94569275629700) (lf 1135001672419278892) (lf 94569275629700) (lf 94569275629700)) (node (lf 114912656949392) (lf 1035940072937799756) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023651) (lf 1153002877862707212) (lf 2023651) (lf 2023651)) (node (lf 3539325) (lf 1044953867785830488) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1171591) (lf 112159112134708) (lf 1171591) (lf 1171591)) (node (lf 62125695688745) (lf 131948912164910) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718605901) (lf 1022424876948422668) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304157634800) (lf 8560136008302017871892) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 3288473615) (lf 112159112331340) (lf 3288473615) (lf 3288473615)) (node (lf 2105533) (lf 1135033558256894004) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 124805575901216) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457327) (lf 140750776483872) (lf 3457327) (lf 3457327))) (node (node (lf 1270064574753816586) (lf 138547391594596) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 6107521035) (lf 8456355898) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 1022431477239513148) (lf 8523735143) (lf 8523735143)) (node (lf 3440993) (lf 1153043562209460272) (lf 3440993) (lf 3440993))) (node (node (lf 7046766631) (lf 1080958476085575724) (lf 7046766631) (lf 7046766631)) (node (lf 14564352197) (lf 8456536142) (lf 14564352197) (lf 14564352197)) (node (lf 2040053) (lf 8191147079233580695564) (lf 2040053) (lf 2040053)) (lf 138547391594503))) (node (node (node (lf 1384583) (lf 138546787024901) (lf 1384583) (lf 1384583)) (node (lf 3959840787) (lf 136347898544174) (lf 3959840787) (lf 3959840787)) (node (lf 6376104017) (lf 1022418280012775438) (lf 6376104017) (lf 6376104017)) (node (lf 3178765) (lf 1153018271696814102) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 112159112544332) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 8456192054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 17181728800) (lf 909421) (lf 909421)) (node (lf 3522871) (lf 1153012775078117412) (lf 3522871) (lf 3522871))) (node (node (lf 103364428988556) (lf 1135039056553410672) (lf 103364428988556) (lf 103364428988556)) (node (lf 100344827939109294114897932) (lf 138546787418170) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507191877809) (lf 1022431477910601798) (lf 132507191877809) (lf 132507191877809)) (node (lf 3359083) (lf 936852082760745020) (lf 3359083) (lf 3359083))) (node (node (lf 15637881001) (lf 9298122878036193493036) (lf 15637881001) (lf 15637881001)) (node (lf 47834326425623) (lf 9298194958719975735382) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1153002877996924942) (lf 2039929) (lf 2039929)) (lf 1035922481221517356)))) (node (node (node (node (lf 1138821) (lf 112159112134702) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 3892740142) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120901719) (lf 1117019159478976612) (lf 8120901719) (lf 8120901719)) (node (lf 1024123) (lf 8191246159524894654478) (lf 1024123) (lf 1024123))) (node (node (lf 2885902347) (lf 9060728886) (lf 2885902347) (lf 2885902347)) (node (lf 66524279136297) (lf 981896874993221684) (lf 66524279136297) (lf 66524279136297)) (node (lf 57731139018789) (lf 1022420479438716948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 140747823382554) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 981902375437156438) (lf 1237015) (lf 1237015)) (node (lf 1035945575462789254) (lf 119855223881782) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859787) (lf 1022425978204897318) (lf 1859787) (lf 1859787)) (node (lf 3162439) (lf 1153049058962374692) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 1116987273641312300) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 963882478899740748) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 127558583386204) (lf 974931) (lf 974931)) (node (lf 3408249) (lf 1153049061244076102) (lf 3408249) (lf 3408249)))) (node (node (node (lf 172037) (lf 138547391594542) (lf 172037) (lf 172037)) (node (lf 8707709974640019669132) (lf 119852807700526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909905947) (lf 138001326563388) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606975676) (lf 140747420729364) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11611021453) (lf 138547391594554) (lf 11611021453) (lf 11611021453)) (node (lf 33539064504365) (lf 117656200593460) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076843046387410583718) (lf 1022435872735952918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 96763197653024) (lf 3260709) (lf 3260709))) (node (node (lf 3825475609) (lf 119855693938778) (lf 3825475609) (lf 3825475609)) (node (lf 15638012103) (lf 112156897542202) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 140754334122032) (lf 16980517101) (lf 16980517101)) (node (lf 3490135) (lf 8560118009296671146032) (lf 3490135) (lf 3490135))) (node (node (lf 88858040197222780681601030) (lf 94563234922540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080978823225868432) (lf 9298276018015710412876) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 792710503452639244) (lf 1859795) (lf 1859795)) (node (lf 3441023) (lf 1044957166320730204) (lf 3441023) (lf 3441023)))) (node (node (node (lf 139271) (lf 119852807651333) (lf 139271) (lf 139271)) (node (lf 11216124826914795094032) (lf 981902372551442478) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6376087631) (lf 124803965747212) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1153006177068728342) (lf 3416479) (lf 3416479))) (node (node (lf 5435957261) (lf 1035940073407561804) (lf 5435957261) (lf 5435957261)) (node (lf 12685090993) (lf 131949851967540) (lf 12685090993) (lf 12685090993)) (node (lf 108807751488355205353373736) (lf 103360737280032) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 1044949469739221024) (lf 3244337) (lf 3244337))) (node (node (lf 1269899) (lf 1080990361923141637) (lf 1269899) (lf 1269899)) (node (lf 14698504331) (lf 1117010363385823290) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 999902478013808700) (lf 8523735087) (lf 8523735087)) (node (lf 3375461) (lf 1153030368606601272) (lf 3375461) (lf 3375461))) (node (node (lf 3825606697) (lf 8043699245025388494892) (lf 3825606697) (lf 3825606697)) (node (lf 14564237461) (lf 1135039055815114830) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 8191201122429109239820) (lf 8121147495) (lf 8121147495)) (lf 94561490010119))) (node (node (node (lf 1384581) (lf 8926511156) (lf 1384581) (lf 1384581)) (node (lf 33538930286629) (lf 119852807667764) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376005665) (lf 1022431474152505358) (lf 6376005665) (lf 6376005665)) (node (lf 3293453) (lf 1153022669743390742) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 119855693643854) (lf 10134659219) (lf 10134659219)) (node (lf 11953940559313576148996) (lf 112156897542198) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 1022413883442593828) (lf 909411) (lf 909411)) (node (lf 3277113) (lf 8560081973902582349860) (lf 3277113) (lf 3277113))) (node (node (lf 1269903) (lf 1135043453861691397) (lf 1269903) (lf 1269903)) (node (lf 114912724033677) (lf 1135033558256894010) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 1044959921408114758) (lf 132507057660081) (lf 132507057660081)) (node (lf 3506539) (lf 1153040264479834172) (lf 3506539) (lf 3506539))) (node (node (lf 3959791659) (lf 8855419034664868462636) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151126) (lf 9298276023513268551766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 1153006176531857422) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1116987273641295879)))) (node (node (node (node (lf 1138823) (lf 117656670355502) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 131948911951918) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900403601495359512) (lf 131949851967588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072827) (lf 1153035863346249742) (lf 2072827) (lf 2072827))) (node (node (lf 13624254603) (lf 9060335674) (lf 13624254603) (lf 13624254603)) (node (lf 94300641405253634983526424) (lf 1117004865827602484) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892455) (lf 124804502618132) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 1153022670011826202) (lf 3162395) (lf 3162395))) (node (node (lf 10256777044238889312262) (lf 1080981567239487574) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5436416071) (lf 138546787418166) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 140752723427366) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3293511) (lf 846767995585265702) (lf 3293511) (lf 3293511))) (node (node (lf 88253503491431971867082756) (lf 94561892728876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7583965263) (lf 1035940071327170636) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 140752723886174) (lf 679987) (lf 679987)) (node (lf 3187075) (lf 1153040265822011472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1220741) (lf 8456093703) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 136347495383086) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 1022401787203895308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1720444884832141422) (lf 7674584206371291693076) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1171471) (lf 8926511162) (lf 1171471) (lf 1171471)) (node (lf 1423171021246464044) (lf 1135026961187029044) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66527500755045) (lf 1044959918186889238) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 140749836845088) (lf 3227943) (lf 3227943))) (node (node (lf 12416393367) (lf 126452897726564) (lf 12416393367) (lf 12416393367)) (node (lf 14564335817) (lf 1135019264605519930) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 1022431476971077688) (lf 16980484269) (lf 16980484269)) (node (lf 3359067) (lf 1153024870511509552) (lf 3359067) (lf 3359067))) (node (node (lf 92370185240710) (lf 1080958476085542956) (lf 92370185240710) (lf 92370185240710)) (node (lf 6107586627) (lf 1135024762163740750) (lf 6107586627) (lf 6107586627)) (node (lf 2007157) (lf 6125057699778824273932) (lf 2007157) (lf 2007157)) (lf 8925855751))) (node (node (node (lf 335889) (lf 6711312391) (lf 335889) (lf 335889)) (node (lf 11879686289) (lf 119855223881774) (lf 11879686289) (lf 11879686289)) (node (lf 8523604047) (lf 140752723214348) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 9731956877) (lf 1117004865827602437) (lf 9731956877) (lf 9731956877)) (node (lf 140750106329264) (lf 112155286782006) (lf 140750106329264) (lf 140750106329264)) (node (lf 136905372803273) (lf 114355853721632) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 1044953867785797664) (lf 3391797) (lf 3391797))) (node (node (lf 10403094669) (lf 1135033558256893957) (lf 10403094669) (lf 10403094669)) (node (lf 51132727140421) (lf 1035947767908483130) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 140754334220348) (lf 1974385) (lf 1974385)) (node (lf 3539301) (lf 972878680756518968) (lf 3539301) (lf 3539301))) (node (node (lf 11879653543) (lf 9298077842039919706156) (lf 11879653543) (lf 11879653543)) (node (lf 118761350267028) (lf 138546921832526) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800663) (lf 8191291194421656813580) (lf 8523800663) (lf 8523800663)) (lf 94567060160556))) (node (node (node (lf 1646737) (lf 112159112134710) (lf 1646737) (lf 1646737)) (node (lf 33538661720085) (lf 8456159284) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973352481) (lf 140747018625038) (lf 5973352481) (lf 5973352481)) (node (lf 3244303) (lf 8191237156723686408214) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 126450682937349) (lf 10403111059) (lf 10403111059)) (node (lf 1630279) (lf 119852807864374) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 1130506871569350692) (lf 811083) (lf 811083)) (node (lf 3440955) (lf 7231970443788607258660) (lf 3440955) (lf 3440955))) (node (node (lf 14966513807) (lf 136347898544133) (lf 14966513807) (lf 14966513807)) (node (lf 8707800064226900869260) (lf 131949851967546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419117745) (lf 1022435876628267088) (lf 141303419117745) (lf 141303419117745)) (node (lf 3441009) (lf 1153049060572987452) (lf 3441009) (lf 3441009))) (node (node (lf 3959775267) (lf 1116987273641754668) (lf 3959775267) (lf 3959775267)) (node (lf 122610110881943) (lf 1117012562409193562) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641107641) (lf 140747018076174) (lf 136905641107641) (lf 136905641107641)) (lf 1135001673158066220))))) (node (node (node (node (node (lf 286727) (lf 8925904942) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 9150666019036560490540) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061571270) (lf 9150666044325327929434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 8191147080333092323342) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1138699) (lf 8926298166) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 6711361588) (lf 31339772698647) (lf 31339772698647)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 8191291199919214952470) (lf 3195157) (lf 3195157))) (node (node (lf 1243006692703223812) (lf 136348502523982) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 98530627489893313900199942) (lf 981902372551442486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 124805576359972) (lf 2056429) (lf 2056429)) (node (lf 3350935) (lf 1153029267752779812) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 138547391611004) (lf 1335331) (lf 1335331)) (node (lf 52232238784583) (lf 112156897558604) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464106941382832) (lf 140751447810128) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3391859) (lf 1153035867104346182) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 126450682675205) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 119852807667758) (lf 130304812916909) (lf 130304812916909)) (node (lf 16711885001) (lf 1080990362862747750) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 8560289127390813863950) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1155085) (lf 9060515898) (lf 1155085) (lf 1155085)) (node (lf 136351858360472) (lf 136347495546932) (lf 136351858360472) (lf 136351858360472)) (node (lf 131407277777095) (lf 140754333892628) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211553) (lf 792723697592205344) (lf 3211553) (lf 3211553))) (node (node (lf 1677910037) (lf 117656804900950) (lf 1677910037) (lf 1677910037)) (node (lf 7047028805) (lf 1135039055815114806) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 1130506872374657072) (lf 7584194605) (lf 7584194605)) (node (lf 3408207) (lf 8191291208715307974694) (lf 3408207) (lf 3408207))) (node (node (lf 774711505958748292) (lf 94564711301164) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 132505178579145) (lf 8855473095452583051340) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 1152999579327774732) (lf 2007251) (lf 2007251)) (node (lf 3441021) (lf 1153043564356943952) (lf 3441021) (lf 3441021)))) (node (node (node (lf 188423) (lf 8925954100) (lf 188423) (lf 188423)) (node (lf 26941189365801) (lf 112158642372654) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956382669815962) (lf 1022418279878557708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 8560117993903508357140) (lf 17249050873) (lf 17249050873))) (node (node (lf 1187857) (lf 963882479369502796) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 138546787418164) (lf 16980091053) (lf 16980091053)) (node (lf 62129454227497) (lf 1022424877887946778) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457325) (lf 140750105313312) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 136347495727111) (lf 1269787) (lf 1269787)) (node (lf 6107537483) (lf 131948912164922) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 882808887701962812) (lf 8523751535) (lf 8523751535)) (node (lf 3318163) (lf 8191327243009885143088) (lf 3318163) (lf 3318163))) (node (node (lf 2751782949) (lf 963864884029112364) (lf 2751782949) (lf 2751782949)) (node (lf 1728659) (lf 1135026961187029070) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 1153011673955860492) (lf 8389566517) (lf 8389566517)) (lf 9060515845))) (node (node (node (lf 1106053) (lf 131950321729588) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 1135039055815114798) (lf 3691421747) (lf 3691421747)) (node (lf 14967070935) (lf 1022407284896333838) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 8191102048734865047574) (lf 3260681) (lf 3260681))) (node (node (lf 14027202705) (lf 1135019265209892940) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 131948912001078) (lf 13624713411) (lf 13624713411)) (node (lf 1117020816129196200) (lf 138003608223776) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408183) (lf 140752387293216) (lf 3408183) (lf 3408183))) (node (node (lf 10335977612) (lf 1117024657037197317) (lf 10335977612) (lf 10335977612)) (node (lf 100344827939109294114947140) (lf 126450683117626) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192074449) (lf 1022439174357893188) (lf 132507192074449) (lf 132507192074449)) (node (lf 3211625) (lf 1153029269363392572) (lf 3211625) (lf 3211625))) (node (node (lf 15637749925) (lf 1135001672419491884) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 1035945568885309526) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 999876089399181324) (lf 16712130791) (lf 16712130791)) (lf 94566926286892)))) (node (node (node (node (lf 548875) (lf 8925954094) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 1116987274044571692) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 1117012562812010586) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302006923448) (lf 1153024868229808142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5033271307) (lf 138547391594550) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 8456192052) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 8560289131788860375062) (lf 3326229) (lf 3326229))) (node (node (lf 10268876947) (lf 138547525812302) (lf 10268876947) (lf 10268876947)) (node (lf 963880284776317062) (lf 119853479051318) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056431) (lf 1022413883576811558) (lf 2056431) (lf 2056431)) (node (lf 3227973) (lf 999889283538714660) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 94561892679724) (lf 11476967587) (lf 11476967587)) (node (lf 52232104501263) (lf 963882477154910284) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 1044959922616074328) (lf 958547) (lf 958547)) (node (lf 3539315) (lf 140750776664134) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7158066364012550996100) (lf 131950455947310) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 112155286781998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52233044189211) (lf 1117024657439916144) (lf 52233044189211) (lf 52233044189211)) (node (lf 114852565098911132447113276) (lf 6789077440436839301140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9887797121270329483268) (lf 136348368306234) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 94905178115550791936065562) (lf 1080981565829988404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076870068535266394310) (lf 1022424877619511318) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 140748628738080) (lf 3178789) (lf 3178789))) (node (node (lf 2214797333) (lf 1117012563415990362) (lf 2214797333) (lf 2214797333)) (node (lf 13490512069) (lf 112155421147194) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1130525564072607792) (lf 8389501005) (lf 8389501005)) (node (lf 3178833) (lf 140748629180454) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 94566456131628) (lf 1368103) (lf 1368103)) (node (lf 1080978823225868432) (lf 9150666036628746534988) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023635) (lf 8191029985643268849676) (lf 2023635) (lf 2023635)) (node (lf 3359103) (lf 140751984623704) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 112159246352436) (lf 1237127) (lf 1237127)) (node (lf 62125695688721) (lf 136347495546926) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389369933) (lf 1022425976460066828) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 1153024868632461332) (lf 3162371) (lf 3162371))) (node (node (lf 5435957263) (lf 112156897542151) (lf 5435957263) (lf 5435957263)) (node (lf 1515697) (lf 126452293746740) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 124805710135328) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 972891874627551264) (lf 3522863) (lf 3522863))) (node (node (lf 1270064576834265106) (lf 138547525812324) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14698520779) (lf 981902372551442490) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 972880880249536572) (lf 7449927759) (lf 7449927759)) (node (lf 3473761) (lf 8560136028093227171896) (lf 3473761) (lf 3473761))) (node (node (lf 3288670245) (lf 1116987273641410604) (lf 3288670245) (lf 3288670245)) (node (lf 14564352149) (lf 1080990361923141710) (lf 14564352149) (lf 14564352149)) (node (lf 2072821) (lf 1153018271025725452) (lf 2072821) (lf 2072821)) (lf 94566925844524))) (node (node (node (lf 1646727) (lf 138547391594548) (lf 1646727) (lf 1646727)) (node (lf 12013813906) (lf 138546921832494) (lf 12013813906) (lf 12013813906)) (node (lf 6376103969) (lf 846754801915494414) (lf 6376103969) (lf 6376103969)) (node (lf 3195149) (lf 6936804516513626652694) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 112159246762060) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 112155421147190) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 17181925408) (lf 893027) (lf 893027)) (node (lf 3178809) (lf 6789194542823244169252) (lf 3178809) (lf 3178809))) (node (node (lf 12617678988) (lf 131950321844336) (lf 12617678988) (lf 12617678988)) (node (lf 114912724082829) (lf 8456536122) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 1022435875957178438) (lf 132507057856721) (lf 132507057856721)) (node (lf 3391851) (lf 1153035866433257532) (lf 3391851) (lf 3391851))) (node (node (lf 1400875) (lf 963864886713696300) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 675618015605342222) (lf 66527500640313) (lf 66527500640313)) (lf 1080958477495304236)))) (node (node (node (node (lf 1204357) (lf 112159246352430) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 112155286732846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973401625) (lf 1135033558256894052) (lf 5973401625) (lf 5973401625)) (node (lf 1040507) (lf 1153030365788028942) (lf 1040507) (lf 1040507))) (node (node (lf 9597722763) (lf 112159112134714) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136281) (lf 112156897542196) (lf 66524279136281) (lf 66524279136281)) (node (lf 107598678076773038304280644) (lf 1022424877485293588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 1153011674895384602) (lf 3277079) (lf 3277079))) (node (node (lf 10256632912558071889926) (lf 981902375571374166) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1035945575395639430) (lf 126450683117622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859755) (lf 1022431475763118118) (lf 1859755) (lf 1859755)) (node (lf 3211591) (lf 6789194543922755797030) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 1135001672419229740) (lf 1351717) (lf 1351717)) (node (lf 44535523156041) (lf 9150566957436944203852) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 17181728860) (lf 974899) (lf 974899)) (node (lf 3424633) (lf 972891874896052304) (lf 3424633) (lf 3424633)))) (node (node (node (lf 303109) (lf 138547525812270) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 6711361582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033349713947) (lf 1022395190134030348) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910140) (lf 6125057704176870785044) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13758505101) (lf 138546787074055) (lf 13758505101) (lf 13758505101)) (node (lf 68723570860085) (lf 119853479051316) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870067985174806694) (lf 124804636835862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 999895880608120864) (lf 3309861) (lf 3309861))) (node (node (lf 5972959257) (lf 119855828156506) (lf 5972959257) (lf 5972959257)) (node (lf 14027399365) (lf 1035940071326974010) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 846777891659677752) (lf 16175177933) (lf 16175177933)) (node (lf 3227993) (lf 1153022671488221232) (lf 3227993) (lf 3227993))) (node (node (lf 88859811084653856798556166) (lf 963864884029079596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 1117004866230616140) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 76971988221964) (lf 1859763) (lf 1859763)) (node (lf 3473791) (lf 140752387293276) (lf 3473791) (lf 3473791)))) (node (node (node (lf 335879) (lf 119855693643828) (lf 335879) (lf 335879)) (node (lf 11216124826914660876304) (lf 1135024762163740718) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8523604059) (lf 1022439170599796748) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 828744798566613014) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 1035940073541779532) (lf 3288604689) (lf 3288604689)) (node (lf 17248526521) (lf 1135043453861691444) (lf 17248526521) (lf 17248526521)) (node (lf 136905372803303) (lf 124807186710560) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 140751447654432) (lf 3260721) (lf 3260721))) (node (node (lf 1794203) (lf 1080990361923141639) (lf 1794203) (lf 1794203)) (node (lf 1679437) (lf 1135024762163740730) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1044938474623098940) (lf 7449731119) (lf 7449731119)) (node (lf 3391845) (lf 7969930289725995352120) (lf 3391845) (lf 3391845))) (node (node (lf 7046832169) (lf 918828888695078956) (lf 7046832169) (lf 7046832169)) (node (lf 16443449493) (lf 131949851967566) (lf 16443449493) (lf 16443449493)) (node (lf 8121147479) (lf 1153024868095590412) (lf 8121147479) (lf 8121147479)) (lf 94567060127788))) (node (node (node (lf 1646725) (lf 9060728884) (lf 1646725) (lf 1646725)) (node (lf 33538930286613) (lf 6711328820) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853521) (lf 1022435872199081998) (lf 6241853521) (lf 6241853521)) (node (lf 3326221) (lf 846759199492243478) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 119855827861582) (lf 10403094675) (lf 10403094675)) (node (lf 11953940561512800755716) (lf 1080976068271767606) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1007727) (lf 1022418281489170468) (lf 1007727) (lf 1007727)) (node (lf 3309881) (lf 1153018272636338212) (lf 3309881) (lf 3309881))) (node (node (lf 14966546575) (lf 1135043454465704056) (lf 14966546575) (lf 14966546575)) (node (lf 130305886822541) (lf 126452293746746) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314385) (lf 140750776721478) (lf 141303419314385) (lf 141303419314385)) (node (lf 3285391) (lf 999902477678247996) (lf 3285391) (lf 3285391))) (node (node (lf 3020251147) (lf 9150566939844758159404) (lf 3020251147) (lf 3020251147)) (node (lf 103367511432038389123694614) (lf 1117010363788755030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956299993) (lf 792711602964267022) (lf 141303956299993) (lf 141303956299993)) (lf 1116987274648551468)))) (node (node (node (node (lf 1204359) (lf 117656804573230) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 136347495333934) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564384969) (lf 1135043453861691492) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 8191327224318187470862) (lf 2056411) (lf 2056411))) (node (node (lf 10403045515) (lf 117656804573242) (lf 10403045515) (lf 10403045515)) (node (lf 11511308765289750265880) (lf 1135019264605519924) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 57731273252903) (lf 1022439171136667668) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 846761398515499034) (lf 3195163) (lf 3195163))) (node (node (lf 14429659287) (lf 1080981567373705302) (lf 14429659287) (lf 14429659287)) (node (lf 5973286983) (lf 8456536118) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 1153029267886997542) (lf 3342663) (lf 3342663))) (node (node (lf 88255274378863047984037892) (lf 918828887084269612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465169) (lf 1080976068271964236) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395718072385586) (lf 140754334498910) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3219847) (lf 999913472794525776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1351813) (lf 9060728878) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013457958) (lf 138546787074094) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 104576584825607806998102042) (lf 124803965255692) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1720444884832141406) (lf 8560027921910960783380) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 43433863553039) (lf 8456192007) (lf 43433863553039) (lf 43433863553039)) (node (lf 1423205656064065580) (lf 119855223881780) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 66528037642343) (lf 140752723296278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 936852081955274784) (lf 3260711) (lf 3260711))) (node (node (lf 14563877015) (lf 131950321729636) (lf 14563877015) (lf 14563877015)) (node (lf 15638077641) (lf 112158642372666) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 124806918537272) (lf 15906480301) (lf 15906480301)) (node (lf 3391835) (lf 1153029268558086192) (lf 3391835) (lf 3391835))) (node (node (lf 1035920284480454790) (lf 1135001672419295276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107586579) (lf 117656200593486) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 6493992581253686394892) (lf 8389599349) (lf 8389599349)) (lf 9060139013))) (node (node (node (lf 598033) (lf 9060515892) (lf 598033) (lf 598033)) (node (lf 16174686381) (lf 138546787418158) (lf 16174686381) (lf 16174686381)) (node (lf 52232909938767) (lf 140754333827084) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 6789140491931134230550) (lf 3383707) (lf 3383707))) (node (node (lf 11879456911) (lf 1117004866700378188) (lf 11879456911) (lf 11879456911)) (node (lf 1597507) (lf 5234966582) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 124808529051680) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 140751984590880) (lf 3424565) (lf 3424565))) (node (node (lf 12684845205) (lf 1135033558861054054) (lf 12684845205) (lf 12684845205)) (node (lf 44535388872717) (lf 1080983764853276730) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 1022425980218163268) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359079) (lf 1153040264211398712) (lf 3359079) (lf 3359079))) (node (node (lf 12416524455) (lf 918828890439909420) (lf 12416524455) (lf 12416524455)) (node (lf 134154915823764) (lf 981902373222563926) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523800631) (lf 1153035863212032012) (lf 8523800631) (lf 8523800631)) (lf 918828887084204039))) (node (node (node (lf 1384601) (lf 112159246352438) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337380) (lf 112155286782004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1585318752055656528) (lf 140752723230734) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3260687) (lf 1153029266813255702) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 126452897726542) (lf 12013723795) (lf 12013723795)) (node (lf 56630151028807) (lf 6711525430) (lf 56630151028807) (lf 56630151028807)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443)) (node (lf 3473723) (lf 7674692301558441803812) (lf 3473723) (lf 3473723))) (node (node (lf 1826967) (lf 136348368355448) (lf 1826967) (lf 1826967)) (node (lf 1062963875027697804) (lf 1135043453861691450) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818464107210014928) (lf 114355853819984) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3457393) (lf 8191291225207982391364) (lf 3457393) (lf 3457393))) (node (node (lf 3959775243) (lf 1135001672419672108) (lf 3959775243) (lf 3959775243)) (node (lf 119311441649815) (lf 1135026961187111002) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 6125057700878335901710) (lf 141303956185305) (lf 141303956185305)) (lf 94566456066053))))))
set_option maxRecDepth 524288 in
private def p26238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216c15c80851f82269c05a8232994f2f7c2d585a31aba0a943058d450286329c13b8ac7150e0b7415c825f134d366615d89ca97bf168c2d58d990c162f7c84c509b8cde1e7c3494bdf8c3e108484d845b08ae2f7a84dc61f212d42662d185ab1b32187c600860b179a1154210909788d2367a84ac8a7114a3f026ccd0950c0a364467784791b31199e33381070eee1a2a398c6650f221cc284ac50f05aa1602359c7910d65424e4a889530109424616a8608a11f0384042508d828a0212845c46317793f06131826101090f9630e8fc087bb0f742d383e485d70bac17283daa0bb186c83250158c3e4052816c61d20291cce3cc87328e7f0f0c22043b187621cfa3b6c5010ac240b43b647278a920e6c2808727072140c63a9872ca057039c04247af8e121c0a375c6eb0ee71e043b2464195b2421c55d864115a214dc29a8a9d081e2b5a320cad90c82421c82e464195b2151c30b864115b22a2c30b851f0f5e1ec43d08773153a14fc29d903113560ae456b47738f6e1e043b98ad90a8e421c55d8a8b0c2e147c1a3902b15ae14f456289ab090e07d428050898f5e1be431ec6170c7a165c15550878786141c28481570889421660187a0a10709ac840c61b055541fe1dc8453087141f63d2874aa0431224810507b8bb6153431d50798a2a16d42225077860a128221dc7510875414e29a86490c651dbe19d80848e7f1cfc3b790529fe70d3c7f9469d8f3a1a7283ac6ab2013402403250738d521bce3c886f28e4f1dbc3d287268def1d1c37b50718a8e18ea837c7730a01195632a87a2a0db0e6c2b250298c320d1c29790288cbf197c3d08628a0d7154c55350698a7e02e4119503b8f621cf221dc619087a10ec27c903aa0cf1d2c24146358b9e18d2832c5df0c7d1d4630a87af0f66197c32a87a10e7e419232dc65b0ea1419621e843b09e2163c31350638a8e415e2ef863a881f413455343c78a62415c31d43c5878a0f1c0174409881e16bc20450618aaa417e30b85df0c79417680f8abaa0b7185c31386cb20b3185c2ed854d0c79129624484a4a0af1b2c3165055891e124c0df4fc99f9218ea829c4390b321402390c36b20261c842cc90518cbe1db428047458cb61d12827c44b20954136297844d2097118c30b90490c4e1e8432f873d0f5e3fa2824c4630692154c30b858b0b1e18ec8218438a08f1e9439f50458c76410e1d8873ea0830e742b2503f8a8e40f630b8640a04b40943da503b8b2a18ea81cc491092600ba818c53b15ae40c456250378792119c22350358bba119431d47238f021c8a819c7b70c7540c62e28628a05f3f0c3bc502d8f621de2815c3470c2e40a63d986550e7e1ebc32f87a1089a189c2c78438a04f151c367c6170c791b2e80787ae84871224280876f0caa1b2c3b087b3048612941c786428cb3122437d86ff0caa196436587610ee6090c252838d0a01197632e86cea04b1e643b1502383f608fa7e3cfc70a01408618284a4a03f118c553501d8c864036806823ea03702e411a501989e613fc2b282390725405e0fd826b056118ee30b863aa02b173c318501388720dac39e87b10e41195e3b186570f6a18ea808c73d201f1ec43d046cd8f021b32806c6cd0f021eda805c29f00ca1bd4804c7770ccd401e1728310a00b010404e83710175400e01f81db031a06a2800c05103ba06f27ffc6871ffb1e7c35341518792110a0a7c1510016053a7fdc0d1030903ee07d80f90b753fe619883ae9fef00f40a080849fe312a419a8fd09fdf123c255851c9fdb07740ed822e9fcf336c18e8cde9fa301447e84fe380a2077c0424fd7801a00040e8819c9fa3070401683129f7f014c19a80849cef0cfc300857709d11ac63cf86b0984f076c028818d03811c563ce871498470a8c152808498270cfc0424c038f621be25f5c61704d6177c1588fdd0c792f3e7f2847e876319543d943ab875601f41d84acb87320d141b54a038a7a0b0c1194639890e17242968fd684db309c7f3826d0f42197c3d78fec84db09b46128c270c2e2b2c2e38c13056e2dc2136c5cf04da0b1c29e82ad8c3a18e2136ca031fe230947f7865f0e921c846138fe71fa209b460181570c3a0ab42338beb179e0f0c2228343069e2e9c299839908fe0d9c209841505de308c2e583da855b0f0c221426d96e2309c5018ff1184a3f447df87b30caa1cfc37d8457058a185c4ab81f51fc63ddc15582ad030205fc2ce826b04da05247618e0d1cee10e40658129022e0d2406186950f2219f27f1c2b515953efe22b82c50c2e3f8c7df4fd19fe230947fa8c0308923f445d34ff58c3a055c7e68ff3878611127e6c61d0a12173c7e64ff1984e185c7f7865f0f423f845654fef984e1ebc7f38c271fdb185c5e78feb8aa619027f4c6170aa60d2431d859508713f9e22e8bce9f7f308c2e98fbe9fcb3f0c3a44fe38b96187432386349fc3171c29882bb0c51304e314852918253f7e30b863f0c82162c27686289fbb1ecc7edc7a50df53f6613482aa9faf066c24d4fd5873211fa7e9c6170e7a1cfc32f86550f421ecc31384ed0c753f462258c251f9f18742e7853b1f9b0b1431c4fcb8c2e15540f8863d1f9314043d98fc78f4a1dba7e2c5bf0a5e18a27e1c7b10f5d3f062e786389f7f18ec7dec553179d3eee32d87b889c711641a2830507211386270808309c5) (q (ReplayFast.packedGroup 6 0x6cc2514887807600fc15987c1194e211c420c2bb0fb51f0612f82368f0f1e1c3e0884090f31554404c61519e51f062988615006217b42e38879110e1f0440481fb04d23514243819b0df21ec43aa86c30db6126424d821704fe0a140eb83270492367e098900a8f0f00ec01f865f0f0e1f4a32fc03b007e1e1c2e386150f9e1f6c3f38d450a52197a1fcc5a707f2182a6c8c4870eaa1b6c24c827f09720a3c3044d8b8b8a14a4314c6150c5134d62478d349af7121c3aa86c30932085c25c82450b01357637086c78f021b1a315c6150c5535160fd8fd89a6b135c2f3881e847f349c0d78245047d34be0cd8f049a4f135c2ac858099e718a480790888e571e043954ca188c218ea32fc65f0df1317e13785ba92bf186c0fd82aa8f0f097c62f476384fe1d6e3ad87810dc106fe3b184d700ce006403a8835037e3284437876309ae257c2a884b900822534243803d007e172444785e30366099c67984a30ec21e943c38cfd8b3e0edc2e683e299cf06cc7764ca190de25340cd87fb04be00fc01d8c5f858208da62cc799076e42623b1c763007e342c3b18041129a35ac5efc4951b4121ce0e38d1a90bf019443980ae848707c4296819b0485207e2ac84b08ec7261c3b1890a8e7b1cf43d8874908fd1d8e22e8553103e223c2ef825f0ec5207e4a68067003201d43fd881f12be179c2ac81bd0961207e03a8067003212740df807700360c44296883503e2005403880c5007e223c121819b10dd090e2ed85530c2e06cc6ff8eeb071a090a3b1c03b007e08dc159886f0462185c0f788b50c8609a43d98fdb05551cc63b187990e5116ce21084068b471e043ad43b1876200f402085b30b460f8a390c54d094119963c8866500c91bee39880648c271d643cc87a68a1f04f404243b18e422f7c1d88613103e143c2c2885f0c3e16ac2d182631f82308c37d860a8d231e74348481f8a520134029881f0c0a31646508c5e99831e943c3859e9943362c6bd83891905317e2d9804f00a616ac20688f31b220fa46bd4c59809e330240fc04f0c3e207c6608c59050e351262cc0511a3d207e4428881209e225236ac38907d223ca309cbdf10be184c2d585a30daa182c2bd881f1845199e333806497cb422c34a481f9b2234d42d985ab009e013402880531982320c68f8d7b081a08ec1f4881e8d0f1e7c34346138e422f7c1d886d50af612e406380e501c2184a41bc9af056e274a309c5c50a52121c3098d351b2233bc62f8c83026e00cc0448045106e189c3d487810eb6126424b81cf041e0c945ddc065015221ce6cc8662906f11e46c846d58842187c36a47fd84aa030436c87470d011d9607581188df7109436ac4691b3e1b54373c45308aa115c5df46d58c3e146628c8be508b22f2228cc45b08ba2eea1d8cbdf09ae137c25c872110be143c69385850762146232bc6f30da914662d585a30c16184c30f85190dce195c0708085024a10940a18d5d01c2187c06283ad08d2021c04b83571a5e339c6508c5901ae00d405586ed830a19be7fe866e8dcf121c5378a5b14c6115c2a685db0c861edc3c087650842295c83b8a508caf184c30f85190386347c641823b1a6914662438933131625842a685db106e224c0d984570cae128a1d8cbdf0c0a143c693858509ae137c25c872110be146415283b10dce308c01081a9059208ba373c50f0b0a146407282c904650ec60d683b111721ff43768872876306b424386130b6616ac04283a90df60c5467e83b1022a425c3738adb212a2b3284bca05212a284267ec61f19fa1b9c4fc8a1108c6279a373c6ed0dcd33f630f8adb157a118c55446fb8b6616ac84b8115076211442038d5c87630a3c30990a30a5a1b9c3768adb159a176c1d846ed856a066c1648cfc8dcf2a340cd8d0c876342940fa861307620a2c37386ed0f4a1c2437d87bb05560ad456d854d0c850ec630f861316262cb457d854d0c8611241a383b0a14b09a41358a7aa147274450289bf1422177c135854d0c860a2c850c7b50dd31e6437450978c3e16cc2d59096a13f172484ec79921331e242cf5097881a357484b46dd8f4a1b7239bc7910e6d19e63ce8678a1171e443544d5d8c3e35746088bdd08be2fe2693cd27211542562ed854d081a102c22882fd0c864094250508b8b56168c167860a9a4f2f7c26f8d2710be262c845861f04c602142128468a117187c6088d9f08aa2f726ccc79f0cdd35766ae8461211535765f18465178d349e30f8d271266357422e8bc69a4f2f7c26b84570c261c8424384b91a4e357642f8d9f0c3e11a42128fc09a4f115c4b0854d0bb6243c32187b70f021d9483b842112452f7e2878bdf0b01329e15c82b70fa52f7e2d185ab059e1822390c85f0a1e425439081e909be160242fc5ab0a1e168c26e857f067a181a390d095194e2f7c390909d1aba098c42f4721a12a329c5ef85190a1e16142c084d70e42357442f80e50466349c6cc8a869a4f0adc84c485f90be308c45282b710b5217e45382b710bd1c861ca861f0c2614646108bff16da25344a78c17010a153407283a9158e08cc5e58ba313fe06b422b8349089214cc0fa82b519fa1c841078d26a12b329c5ef85ab0b46182426f84dd212942764a6894f1f8142566ae9095213e0ad415b909d13fd425684a82dca13f146484c509d84be0b7284cc85f158e) (ReplayFast.packedGroup 6 0x66c13f50e78c4e1b2c31f44fd89fa10e286cc5c70a624362872c097005d438e2988626a1c3179c25b50df8aaa29327e9cfd30875437681282aaa1b717ac25846eb8dd60a2286cc2bb0c5d435e3a8863e8ffb155c3fe50d58b8e18aa869c7050d12042283ad075030943462df9052a19f146c1194fcd9f9a1cfa866c2fb07b9432e1cc8f9ea1930d3c85e50c783ea09a415746fb8656076437d83a4a18b174c2df90baa1870b141f250c18f66195431350bf8a52171431350bd8a7e02e41bf50bb9fa610e427884f90c4e1b2c31d50b98e961d2432a8fc30c4e13b431d50b79f8610e427c863aa16b168c24b50b389720bf425750b187860f6a857c6cb0c5142b6172830ea157121c7e350a9889e414c1cc901ba0361eaa853c3c107b5428e76b8ecd071237f284cc1e10379425e3d58626a12b06540de508ba08e10e2844c2f30e0e01923a9c7530f2541fe76f8ecd07d2396a2cfc7450b3d41f632a8794a0f3170425e85f2a0ef3ba476f85ef1d791b6633186d904a9128e0ec81cb094541be1628634a0cb1a44329477788920d1c3bb50138892404a82ac2690561414e22790378a5e189a271c39909c540d68088626a03b1cac3a1501b8cb611fa80cc53b0c61404e1a38438835b078c0d6500f869210e2803c25d04b202127fec6630db2095a7f4c52f089e416a7c5c1eb09c93646294862e9a8b10542f8485f83f60ac2274c1eb09d11ca6394873307e51ff60f887708f833cac24f8f8a8f630b9418943eb8bba0faa3d2c5c91b211e7e30b90948f3b03343fe47998066217a393c3450e4d1e5e2ab90188f23185c80e478d8c32404a1e3c615078d1e2e2f090768f0f118c7f444e38a9e138a251c48909450fe62d783f88f0b187c3c347818c3635123b2c0470ec91c8624487208eff14e43e047778c3241fa3bac53f20351da630b90648ebf0cf41d64497890e125a250c4890941067e01b819e834300dc0d0419d806e0672179c03905e50bd601c82f4815b00cc05640a9806602a2055c033015502be01980ae8237011c08d4119808e046208ec0470239045e0238116821300d408440c1808a0302061c045018506de02481b6837301240dc41b5809206d2085c03502150bde01c82f6834700dc0d141bb809206ea083c035020d0c260258308860f012c183463f8c2e18fa3abc7a50ead19ae3d8866a8ea71ec43af46e58f621b92328c7770ca11afe3bb86be8d6b1ddc35a46738eee19ca36bc7770dad19fe3bb867e8e371ddc38d47198f221da2387c7910e1d1af63c886bc8d2b1e4434a46898f221a22384c7910e31062e384818a8dc71c2437146c98e121b2239ac7530e691c963a987248ee31e04837476b8f021dfa3acc7990f2d1b7e3cc86de8e271e643ac47078e0e1c4a39dc7070e751c7e383871e8e8f1d1c3b546d98e8e1b62360c7470d811ade3a386b68e1b1e7c386469f8f3e1a7a327c79d0c9d1aee3ce86ba8b3f1e342cf46ad8f16167a335c7850b3d14063ba85008cd31dc4280418b8d5a062a032c66b00c9198e33480648cc3198c03246538cc20192009c6530025194632880129fe7065c24d47038e061c247f5c7bb0c753f1630b8fea8563186c15842af8c360aba313c6150c4d18be30a862e8c5b1854316481f8c2a3f1221ec619087910fe30c843e8873186421c4499890e126224dc48709351e3e029878e8c3b123c40f43b18c3a0ec27f8c61d20a518d630e86349fc3014c8034fd98aa640d27ddc61f206d054630f81509e1f07847f84e7783da39da0dec0510379070602881c08627014c189431780a60c5a188c05306210c3e029830e862b014c18a41c380a2070a221c61f0885111e30f84468883187c22044458c3e111239fc61f0e7d0bb624882ec818b013406244b7891e12da091c04f024502ee01d80ba896b123c25a44b3891e12ca258c48f096112be24784ae834f00fc0d341ad807e06b20d4c03f035106ae01f81aa85f7010417d4dff8c2a3f8231bc61d0c6d18ce30e86328c6318743184bbd8c2a2ef26bdc61f1fe51be601f86f899fb187c83c4cf380a24152673c211041a371a327c64f00251cb6051851c814b145c28a80a52071128e2a684a28c87185c2a983930c863eec396478f85d20c421f5c2670c2e17240cd827f0dc61b6c38487b10f761e3c37286430b3e0fac1454bed8a5a066c10b4bbd8c32185c608493b80a61022454c4870912305a443c34507320e4a431c5db0bba2fb2414c45d08b62ef23d1cfb51e1e12547c047898bd21734210860a8c23117422b8bc68c1f183c2d086108f0f17341e185ba8df301b401081a88cbf173421386068cb33f0c3aa42ab891215442f18cf2848707ec43c41bfa0fa1e8a033c1bf110e1854033801900ea1e1c0de8d350486201c42d884710c614a40fd826b055606cc2f185510cb22142121c06700ea00640df88870f0e06f469a86150cbe14c41218825114a24ec0f88d450366178c2a8865911f1090e0df88870f0e197c13385c700ce01d400c81bd1a6a185401e8041090e090c407882903ea0aac2f186fd0f321e2467e4243837e221c3c3865f0336121c00c80150a62171c0338075037a34d430a80710076006c01f804100ee07c44548d450df21ec43aa86c30f4235ec24d821b0c5e14441b280c506220e0446a88c3048623b2454c19b1a6a00fc67388a899e7))) (q (q (ReplayFast.packedGroup 6 0x47f60658c74a3f7157c66f51f98a7a169416382aca3ef09dc0988108a3eb049c8f3c0eb022d2ea625d8ba8a3cb47946b483231b0921ce8f388731a1147ce13e9116a3e31a2c08351ef807e00ec11a46f5a01217bc37a82a0a3db03448f5c08b015147a6249912c992b47a464a8275191547a613b827919f5479e0e981cd19e133fe01c803719fd479619583271ac1478e06880d918a1346e04b80c49a1f343c69881c91a35343e0eb81cd1a1d472619991c8a3c31dc437f82aea3bf1c8c1b551dd9b02157c69650958a4242528edd1650d494766249885c8f3b012411d879ca3af125466c51d582520462658c04b008e32c28e9c0d71ff947462d685b5091e1244188840c9afb35f423e847b1b1935f66c084791af9473e24991cd83ce06a28e5c7470cc54726247849107f60c4a8b3cd9901513f4619b82fa84b7096c0f68580880300f420042f780ca1c1c17b4b4f866e03941ba83b4928f03941d6486b8d76194a42ec1e503511ce609781cd22b91c6e2e4849504fd12b66698ccd04f23222200c0f7013240e21ecc0e70765056e0ad8159005d0f462a385d30d9d0f3622d8b4e8053011c0148df28203107438d87388053320c63f804b0092385c7028029095212b41e683d10c0e18241ff810087a3012470291671c1631fc641804b1c2e00a425683cd01fe12a471590031c020f6471084010bde21ac13c8ded07a216ec202c19504dd0f660248e0518fe320c0258e17005212b41e680ff23890f360258e170092381401484a91c5612b46418c7f0b5217348b390031c1638041ec8e21079a0f5c70884051bd910067158e1110ba3802014c0491c0a012c70b8c8318fe251c0e08029032a47242008fd1024547260258e17009238144a381c1005247147108c271c0217348b38e0b07b238ac19a84e687b3173442e85ef1c2221ac1ec82791bd9471609f83ff0245251e0248e05184e38040258e17010601fc4a38e2107fe0c4c0158122928f012470281df1c160784715807f082617bc307886b04f237b407a91c51bf921762f78495128d101613c849510b9100620084050b753f46040807f1fa1471e0ef81c0a38b012c70b812308060ffc8e1ce2908e638828e0c18d034d40662e79018a313171c2e28a1aa13312dc84c84ae9e7714fc11a4f038b8246226eacdd51e06083c79d456d8aea15b428e51bf84be16028bdd17b0f2546f61a78440a37719fc35151b98bba0ee42c451b7a15e18ea85dc3b9236d162622590ba8b0f162428185868f1712243c551b7889640463139011201d41f6313907d0be119ae13385e50cd546d63d4876b0ac132862ee8ca0a3670d141c851b1898a17c28d7c349072146b62e68647203146ae3da87590be146a63d787bb0d9d1b4e0698253015236643694753a30e17c2250c5f10ea612828d3c6cf09f642028d2c5f323471d643be46ad8ee21ab28d0d1190d9d467e133866aa33b0cec17d519b860a3f6423287b70e560e428ccc44b201e1d143d5862ca32f151c29283a10ac146560fa9080a12b151c2e984c5212a1b3a8c9c34f06a60bea8bfd17f0f6d46463ab877aa25344a43da518f898a463624c91870be5462e1e0842aa313131424b51878eae1e5285ad0b50f3546167e186cea30702e40b551818976125a8bfc76b0ac545f62d7860ca2f73f0c31d51798b8e0adc3145177a05e18ea7f9c2ef1fe53ee624f8fb8a2eb0e84227847ea12b40bc2b044db89b6425425b51738766135c18a45fd8196061209ec2790339040609e85fd0bf2048c07fc10101fe16ea341c71f0d0545c68b28652a1c303ac084438389ca4384275437b870614241bd516f82120a6c8b6c6f70d1945ae24f81b6a2d300140555167827a077c15351658d22045a8b1c03301aa194a8b0c37305f5457e2538310a2bb0344019804701d6199a8adc50b0a360dfa8acc56f0ace147234dc71f0d35455e02580471d01455623e8fb08cef0bcc3838676a2a7039c1da4fb380f210aa3e0c7c11f65454607283b2a29f045c00881b4a29b1734304514b878645260ab84428e7f0d3c39f4a558e0e1a3a524ca4908a611645254a4994aa11545245147810601ec1d95145864219921e9c5090a3608ba14ec18900b6017436086f70d6e06e414e84bd03410f361e683d30b7544ae06e912aa28703ac08346758d6e19d28a0c6b30ce202a289fc0ed020d44f6201830ea2771a4c3438106a27303ac08386850d221d9289bc6b70d1944ce04491328cf7366433d510d8212443408c5133818644cc33d513581e2053408c86950d4144ce6cc80aa8c7b3f0c601863ca2631b3c897cfdd210144b60f181a8a1af112c22b90d68edf01043b7512b812e02ea894c7590be5431623090c4a24f13b436751258b2e4202891c0f1022d448604880c2a23f032c26ac6630e8e135288eceb51e8a11f47a150598bb641648128720a23707ec12047b1865e1ec288cc7590f69445e0c4819ca22b08840d35113808200ec1be5111a07a3f967f28482a21f0424886c6870d25442e2aa863aa2131b7c14051078b7e18aa882c6730d1544068049100a207174c31f51018e72107287fc59509f210e287ec267051543ee3dc87ab21f340f431f84ed0b16189a87bcb4707322ce287ac5d321cd1e462aa8790a1e7066c2e48498a1e3165c31d50ef856e1e02876c555207943ae06880aea1d3) (ReplayFast.packedGroup 6 0x330484e87b30f4e449a98ac5d320e14bce30c863b0f6a4bcc3d9531384d20a12988c19b21e61d6e3ad8284a26315540fd9130a61f051c0b54741a13a1d0421c530d8a6a192431b530b855e4c266018754a60f1ecc7ed9194a60b155c1a29050a5bf0d2496f4be597ca0472981c5130465498e2aa9262a24f449c31353018f423f0c60191a6a5ff14e411952d989124b6243cc2b903ea14c443c4ff387023fcc3bf5297856e4a5a97ec5210ee1480e0ee9202a5f7077413252f982ae05428f7c51b06a60d548f7802e82a3119c0a852f78aaa42ba97ac7ab206d12960d984a4a5e7427482384fca5e3155436752ef9f860f42976c5470a4642ba8c2d1850f41410e821900ea5d71bf43da91a6a5d30ea47f15297a52e1e02889c077008200ec038920922253d0623d8f4098bf03ac0938c5ea33f17648cf52dda5ba04621b3c72306cd1b8e31586e30f594b9e01d803d02cd45f62d3917ca5cb0cac33252e38bce12ba970c3450ee14b7e2ab87708d7f014402984b6836b06d435f86968383020c0e0469f8d3e052a1b6c03900660db262fd10f022d00ae015802d18bd456e05c915b20d14b7632886968cd31d6433452db8912153c3b852d98a9e414296bc521098a158296ac39b0ac146468c88560a5a702c40b552d18a12146c11a52cf807e00ec11652cd86b21592965c5250a422e8a964c5eb0c394b1e07180baa0db14cc3b843778a9241b21b8c37106ee14728c7c521231d4b16281851106f14b0e2a58562861b014c186802ea11712ec6154ca199420ee4230908b0f654b0612f92bf8a72161295ec4fb0d9d4aee29485c509314ae61a780b90a7e0e0295bd12907a1478630d91e0a2ff151c29083d1098a45fa375c1b30dd612f4155423f847e34d295ac5c9098a4a9a896c53f1e7644b411952b3a34a158a954c4c525651d5e29084bb0eae4aa2959d2a7256344641e852af857607c41258dff17da4ab636487aca15f42bc36752aba2f2421487752a989760aaa8cac269056a4652953c2930bb217ca1f5c48707d51e7e244879ea183148c860529b8a464a6a952c1d12419488618d92208ceb071c33a519988aa46628b7c13122dd136e2d884da8e4f1494393478d868e1e328d4c5df2351498e2e99262879b115c1e6515d825245722fec1350bf9466e2a9919aa5470cdc1d652a184d6465282fc54720bd4a1e0f59286a2e704c48b9527f868249fa907c131241d494e0679252a433033c90c521d819e48728f9c1c723e5480e06f920284b714e412d529f825e041a899c0c9226545ae0e6916a827b074409e50798baa41e20c5c48d0315458619f916089d30cfc274524f83da493a926c1e12499445e0e391169e071484781515f866a457a3c5c54f0f1544f6198913ca22b078c88a44a38bb6128a3b2c1270ec91c862ed8720a53b07740e050178c36405a014c0450051346e06e8d1a8f1f14ec1f2450786621e3a1d8c50707613f861978fe0a35346a484150c1a182417a94dd0af20bd4a661638636a52f1ebc3d6862aa52b118c21e5045a08a10f2949c4ed09e644c2846c1e921194a460f181a6a51f0cc418a528d8676139a945c5eb09694a26023812d0cc948160c4819e8e5b037c06292050e594a1e2b8822304c9002601c870f0cca002417952858cde3fea8b9c27902150fee1fd917308554a0e11d8760a503140c289822e8daf1b5c355527f8aee17fc275527d81c2031292dc0e524b5304e0f58c12a4f7039c0f5857b04c913a62bd84e8a4f30dd417d418f831e06a293bc02d034d49d617282faa4e703841d652718a5e0d1c2268366a4df0d141b344098b4e16bc30543f9881217a41fc8406a4db124424785b50b5a101c935c331062149a633c86910186002c08b4fb380fa3eca933c7a90b46126a8c0c521230149962919178a4c716fc8db526183f62faa70fce1f1f320e247c4525f8e923f0c7ec513b81d644ea92ec1272285496e1ba80baa4b308140d552558112495292bc5ef0839495606480aaa47b0e1c91e525381224862912c12924491c7e38f80648bf715741d542378056494a07fc5fb0bee03fa116c22d0a1608da929c3ff061d494634d8308a49f051430282a6a4230c2490882f4a49b12a40e0524b89520cd41885249866a0c3a8edd1db0309491e91b8108a48b0dd41d652438d3a0532920c0d506be02aa91fc08b015548f618e8306a3cf0f0c22246f78256076414fc117053e1bdc34c513b824e44ec8f3523b811203240615073830a41cc14f5239820e48de34386a7030948d619e8946a46705147f1523186660c3a917c35d05e548b61e18442a4570cf4215514580964512914c19104dd005600a801d010945b68b6810aa44f0d940555225808e41d2173c2e705f5488e19e83fb061d488602582e12111487e0f684e6813b04bc89f409b8136027428e521d8716030a8e0c1db2381486e3548184a4330e240614667806a199a90bc3c10821485619e83b4a4270c6c170830705e64846386871686df03941b7809d017519d60568675222d483e07682790211483637b829aa417071c0c481a087c30f0421085cd07c144e60939138a4130ecc1d692078a6e0e02902c0a1018942b619790ac9827039c6095203838200940624761812203023abc4990eae1d82900c09f207147fe02780fd1a73055481c4c95992a33dc69c827d1921)) (q (ReplayFast.packedGroup 6 0x465454f48e98a8e1582472c0d120e91f9629289dc89ff154c8364433873a2ec2009c4ef099e004c218c5c10b862b1a009c01303fb07f42ec84cf09de0f0c218834f263207ec51044318bb20f0c21981fd099e13bc95e84310f6d10ce27f89d683fb133c27785d9257a1ed43ac92a709721ba41358293051206bc2fa841503fa07ec3db83c326320d0c1a792f917d24c6c5c941fd8526297c52b92b520f22392009c4ef099e4bac009858f0b862af422b905d0f66411c8098a21153e498405c930e82930e648d94013802610cc27784cf0bb207f410284ef099e1764135861b08ae417498e87b70f6a1ecc1de83bf07721b7c37487591fb641140a484370fca10c2472ca672592298a3f2c5d927020a4c953828b051217d40968119039a1a643498687020e0a0c01b92dd26ad10c65638a2126362a7a0ffc61120b9004e267843309de176400981fd97fe2e643f28a5b0f6e4c6c1a28bc68027133c21984ef25d61764135861b08ae112482e8ba311d223943db87b50f66121c84a85a30eb23f6c84e8bb108620ef41df825f0a720ac40f784f303fe07f41178013153e065c38392a726c2126a219c4330bb2133c27787e50f663f6c05c92eb1432287452d4a1984d617649758457261e4112219c5d9099e13bc3f287b31fb602e4975826b086613cc98782b08867176426784ef0fca1edc2d187b30a7e02e4975843317fe296c2439095210e30241a18ff28fcb4174978845714b510ce05c84ef099e4bac30d8a1904be41a499c81ef17d610cc85587e4943313bc26792eb0bb21f94243909518b2299a3f2ca1d14bd13be277935b056e1f942df85d91432267c297844f21ce11744d049d58896113c4ea4a1989de28641a7935b056e1f942ec83c3263207ec4c64a1989de4d6c15b87e50b7e17644d389a50a522ada4ecc0d704ae1b5e36b818489df4e149ad82b70b7e4bac2ec826b09de121c2948ab713b2113c82990e70f42114422e8fc318061b3c27d82b1028e48b455149d994322a541e18a1725e227643db4a198172286450ed30f24c1286650e8a1904be0f0c1a7906903de4c6255bc4570896439a277c26b09de2adc9c1852f089e439c9c3c451229513be86b84ef028e460c54b53858bb216fc8609095089e112c9ad82b727074e0c0a38a971af62ada9c1d261143542561e887b50eb2425423b91b0a7030124023828ca6ff092c52f537d8eb227fc95a89ac98b309ac30d92f124c21edc62c87b4a6f7055c0b45377831a4732970c52f25c14c6e243852b210d4af699c86ce98b3427421b908693e3051c6bd44ef8a5e1134873903709de10d43d08fc318064af24ecc1fb210e275e1a193188fcb0ae49ad44cfa5d61764135861b13e227642a383d10f6e1ed43dc85a30ed6196c3c785cf07ca147c29e8c5908ae4c6c3f289d70fd20e8422485610aca11fc2678482a637115c1e887b31fb6411c3db854703ea4c1c158937720262a5a62cc75918b1133e26784cd01ae4dea4ecd2eb0c6a1e3c1f286490a7a4c6c5cf89d913ea2a6a98dc9f108ae41743d98fdb208e1edc97583e50a7a147c31a86490bb20d1c22490130b32421c4c9919526362a92997c0a71595421e30d855503f61dc24fac5c104d60a4c0cd9195056a4cbc37e49f1a10e4bac2ec826b0c3627d41e887b70f6a168c3ac85cf07ca14f44f88c59890e17045e1cc5926e127c64f89307156d27d684392eb0bb218d41f286490a7a27d45e187b31fb6465455c537b883641d29bcc5c3254d4b762ec8289051617d40d8812d25b94dde2cc843726eb186c0fa85270ee1421e975908707c94dce0ab8444a6e33c0c8d882ef26df104c1ed51b18b8246c29b6c3a115214dae22e8fc4a6d3035c83a531b8aa64d14821931b0f6d4d9e19b83daa0874d142319042a08b0ac427d84ff20894d964f3919515514c6e2cc931aa02f09ac158901726c707d44cb536189920bca9afc5c10a561262975d361056609ac2ec92eb0eb21ba436f935b22620b149af82930b864a9c140827f05160a240e693570d1a49729abc18926ad4d86159935b058a07d495091a90f5e154c3dd905d08ae2f1c97c8828a6bf0b044d6535d8f5e1eec38087450772118431d84f9087d4d6e2ec85bf266d4d6622b9012a6af1b0435b81b720f2067a9aac65b1fab11747ea53538aa62aa29a8c45d073a11fa9a7c55315494d162a984630c754ce62aa9344a66f09ac9498629266e4ce29a6c5090a2216029a5c07b00f20a9a9a4c5eb0616101a9a3c21d044614729a2c55314a14af695e82b0a687400416e53418ab212ca5e1c6cf0aa62f0a99fcd1b030549862aa926086a302cc1a8837ea67b04ec09150fd852643f299dd06d0f6d4ce694990aea66f1e8427d8c0321054cd60fd9126a66714e42c051858a6e0b0412f93330b01449e84090850c5d13be89384ef09ea4614313529b8a8e4a6a999c25f017241a43bf933184024732997c6df04fd444e29b9112a65b148c313532b8a760ab2994c07904c9442688487a6a60f4c1c1e8531984d611042228451028e4c6431f532783ea46a212dc1e52502096a992c2c526194c8e1a290b38ac242cc1c844fd8f4e1e8484e903b09f94c8615d90aea63f0cfc1d650c18a8e4302982c1fb26094c7682e92f30f6a13d484e531b8c3607d4836c34520d94c667ee82b0a62f07840e151278c2a) (ReplayFast.packedGroup 6 0x17fc62c8e1d1f0e3ca4409877b071a08f47e34baf8a5241ec25d906d0f6d2de646088a708a2104c5bc8647116221ac99288ac96f3154c453845108262ebc45885d316f2406431d88a111321ee42249354975f014c028806d00de108480c889f08d2226480a8399068a140c29a83830966466c0804b7988a2104c43588ad0a6a4052592c4d725c52b463bb8b5f15ca2d9211bc333046e4712480c903120200ba503c4bd26f125a60ab8fba92cf2de44b38b2525f2301a4b3cad1185a2f4c5d78c1912d2259c163939d140d2ebe3db8c2f0c361e3c1f28baf0a7a3064503848703ea4e6a568cbd30f6619545f782b715a12fbe6c58c1897a730bc5f78fd917a54e4e1cc844f1f452c969c98c19164a477c5034b25985e115c5bc939f20ba2c929cfcb7912d2259c9ced08315a14e6e27f8bd2a1071ecc7ed87b50dbe1edc36385a30a5a07d413482b50b92066c8799083042e09fc9be828509360c9c0eb8d9ea7274e4c22a8bd2a72730b4617844b27261ecc32a90bf1831466630c91990b324b7a9ccc2b903ea4e5e2aa8808a6bb17749ae5395889a40da9c9cfc517a516462c88628a04317848105391a32a3f747ec538f84960dda97ec48725f902ce0598380a71b1e84316512f891e139a404c809271a1644897538d8d9e162c40451a78a4618a2280c5df234d12de243852b068a1402258c4b709620ba4924538b83ce069a810c54f20414a561a49294a71302640175385a10a257a7f6cfed03854c1625e8d44a5ab121c982877925a912862eb83050a9e12826a2c5d71a894b562a492d4a133156484c51b1890e46c2982c61b260946fe29c91be9e7f3cfc24a8ef6a6bf4d7c0804721897a1c825a0cafd00262d029c1cb6300262c4a250c4bd09414b5626292d4a6fb086c0698216a6df074495d520da41a1a629b2cb4b00262c0a9afc013164542de81d90b6a6af2c9c0098b7aa36314b43fe5119859e161a435c5d3262a44648d841bb90d606ea9a8c6cb20794cde15c93369e3b3ce4706823b1e39449681e863f09f6449297fc53925021612887c0eb024e443a878c4631f890e8e30b8553068a1dc437f87b721e24202127c24f07461592923c48705724dd43d48d8a8a8b12ec2a251cb81da04bc92351ad8bbe4cda894c5d322524c5287dc5490a96294a305c5cd0c15134e8e584d2a1af4c541d08bcea12f0ccc189504d8bd2183281ac2f925712dde9b7847e96eb0b0412f906896e7097c97f4b718db207540eb85f296cf14bc22485950b1640d48094b5d8c8e41ba5a8c64520592d16224902921f618fc3a2859526b11d2e3a58749208e3f0c9ac85950c7d2cde20a8fae88771d4421d90d7207a1d142c584ed212d1a7e1c48e88880f0dd41ee4101968a101c0808b510d3e2d743bb87450f723f645bb469f9fea1a7a572c45b14731774838440796ee101c59b869f02022d443c99019235a19245b98b7716e2174c20a91b116cd1a7e5ba869f089e112c59b8b5d0e2f055c6bd469f96ea1a7c3d093648d3f2ddc203cfc302022d447ec8b4482a3174c31d410196ee04045b9815116ea2d1451c83e725f22d742038fcf166d101e22e85d30c761ecc82383490f72196c3db872b08920e6444393591faa10f41c883bd077e106404883090d3e1c5a080cb4502a22dd45bb8a3907ce101c5ae8ae508ba177c31d87b3208e0d242e585ed209a403c1de810116e214d4322863082031ee432d87b70e5611741ce93510722120c18f8309026e0402826c44926bd101e21083c10b9617a423384071fc20f6a0a8cb45209a2cdc5bb815126ca1e8481d8fc30f0e2d748dec3c908ce46f20a8c15108964d5a9b2d0bf16cd41365bb8b45209a4be45ae5361889642fa816c53520594d7e8d68b3688170f04210840aa6b7163c3134151889605445ae4a39947215545bb535782ae2d729a9c1dd032606f28a7c6950d7a453a98ec08901814c662e58630a16b0ce4020804d01be4232351d079097a42d22cfc6190eee0ee42cf414b8ca21a8c0a552f58e8a4bd2975c3b908be403a96ed2bb0c2642fa96bc2ef020a0f8a965c0eb0ccd4af61a38770a507033494151b988ae46e2953c523259543ce29690f290bb064442e5171809245c294cc34708920daa0fec4bd03fa41e23b1c52d21e6066c3b1526f8a6e16028efc2c70a7a0f928d9c53d2531443612f910c84b7097c12d51a3856a28428c3c39523bd46162a48bdca21b41a42899184a15701e41d65095873249ba836c76b18b1411629084c52362468c62c50178e9611fa7f9d085143931662a4839d0ac115162a28560943b09ac4af4a19820a05a2277c0eb22190dde2928376899f15241ce92d683ff14241f241fda30e4d7a009c4cf09de07f400981fe93e311a40c1401384d61ecc7ed801303ea46543da81fd09de133c2ec861b1432121c2e0852d213a1ecc7ed82b10f6e186c55e843726a61dc24ebc5992025004e3da87590dd2004c27784cf04d64df44ff8a1d141107f627784cf0bb24af44eb85c103f9275e3d98fdb099e13bc00989d713e2405a52bc3a10a4a15924ebc4ef099e1ecc7ed8a570026275c26784ef00261ecc7ed936503ea1edc30d84ff0b1a07f252bc4ef099e004c4ff4a1d935a17042ec8293254e0a242fa9079097206bc20a8a05259227b250cc01309de133c3d98fdb13fe465456349d793ba)))) (q (q (ReplayFast.packedGroup 6 0x292092c119091e04947f08cda93c3054c69c46d59796278c15c8b42824b046409286d48e5f049c96546818d821a022bdc48f0af51b562488cdf066e32bc17d8c3f06ae44ca2bdc57b1f1504960928ce28c6336341f48cb682b70ae4317412585fa0464092815a874b2a0455482b913410d462da84910b4a432c17d415b9986056c1ca85150a0a12441bf82fb067211dc670415b808214142d28161055a056c487835082b70e54249849119da18c40ad844b074918c6247806f00da014436a88ff24ce17fc27343a591ee0d460a99388824b14541ca80410b6a14142498491028e02442228125089e112c5c288f706a200bc0748c27243104962da8515028e1114249812517822f1c8fc89e1154606ac0cd8ccc824b11dc23685b50a2a0e5418e80cf00821414247849309221694224872f074a15745c4837f06a242f40928bcb17a2243c25d802f02220f7c2478ced18e233a2092c0910a0a124c2d28631055a06ac0b18ce119ca33346448339243203b433e868922e649740838cd31952049430193d89713123c24882fb17122e1c19d84bb275d1cbe3978d138cf2494a66cc48f1fc1331e6d092011b11220e1438882995f124419b9278992f013c07e938898e317fc2704c4d8b6a16941ef46d599be338402780530cfe32a436a8cda8cf719ec0544c27a37605323e4c3332735046608c93948cff16b42da804f00a6103208ccc2707ce359c24791c907fa357c6588caf0cfe01340288c711a26336409480cb189a35a4190849f039a1f243298d3b0d22331c0788118989b19fc036806f091e139c2ff8d6a8cff19fc66c469793aa277233fd3d5192e00f40889039010e309c6b383fd195e35941f3812902aa331c078913502321a4c6cc867f189a034422480aa8cff309c6b383fd195e04a41f393d5192e00f4088903902aa331c07881190d2e19fc059841f2392357c04b8c7124a6251c6b04c279ace05fc6578d3b184e331a69dc1791acd309e6b38cd91aca4f7c613847b1ac133fe02690e4984f476c6b2848f251e357c094804727aa325c23c8d631ad64f742ff86031ad234ec19081d9050e344c83a8c2719fd476e09480f123b5468e34891a2a7bf032c0c08c70a2a715f48a953dd828648aa9edc0f52071359e6b28d6708de336204fc04d013d4e26249849100764e229ecc3fd08554f5e04480a8a7ab04142da93d38b4a0f8a9e6c27d0211089628a8505044a4f3280bc1ed0c0a405a9e8c0c926394f3e02481cd0cc14f361bc912aa79719e498e457983d615e4272425381ae1b5c1294c6b8196035c63553c9807a497a9e3c4bd0976259a850d0a105194f1614989ce975f11745d753c3891e124c94e409f807a124c248809f01ee00ba9e0c1f5224d4efe06593bda77603023b0c761277719e48d1c6a5030920de41b8b8323462b6a9dccce5193e315c8ae8cb8a4cf499c66d4d8f86420c7c6c75267999e127c6744d1d9a3a36828e3c5290b8a499c85f4d79891e124c8e34d1d9a3a127c6bc53b7912a25940d9883ea76b36846b584951a154ece8eb8ce8a7632cb453e82b715d94c26879930923294ebe6ca8d8508f633a29d6c34103d644ba9d5ccd1041a335a9d4c50d0a0a0b5416b8580906f20dc15d82b9151d4a3624781ed25194e9e61f8cd1041e33329d2c341225d4e8e03e807b225d4e866968d07041e3152623cd2119ee083c623539f83a2075467a425783aa035c12b539d9ae211ec6b6539b891e12441ff8312a72b16d42d283daa3af475c666535588923042845d08b18414a7e2ff83de9737112c2278b9a8167145428280b2a4ff124c248927e9a6709a415b827e98bb342c699820f18b94a46247807d00f6139293fc15b19f9497e0af811102c60292900c55f1a65087e249821f252147768ee8d94a3f733a48fd8cd09abb09a42e481f503362fb46ae827ea357341c24a8d64a1970ce41ef50c580164a7a847c0fd240141b61338288a02f0cfc897450b8a16144c2c05015825e06127eac33d211d3f367728fa308ea3eda7ddcee51f5e11f47d14c2f88f611e47ce4c2d8842181a60cc4e30e621e2a603c3b921892fbe26e84df01092f4e7cf8e2307123e32453ce1d071e3e1a208cfa71f260e24714438d9182104445c8fcf082222e41c68899114e11247e688a0914f22641c6806900de22741d6845d219510461c68053009e229c45088c117a60f2420885eb0bd2040445885bf0e7e3fa444c4bd3914e2284460838d0826227c39f8899089e227492f8fd4914f227422588c1209614a44534b7988aa0e64456c44b115a405a1c6c38d113922b682386552026163c9ca4645868a466a1c6c45100d2014c028806d00de104c453838d076622b445c8b7924fe19144609341116204042e085d302a212f48d54b79915a22e40378069071a40641d648ad914e1714228805300a2104c46088ad16f222c42e981510f6a1d642f884b9097a4a2c0804b7980d201bc1c683b317a6229a456c06900de0e341d988a700d60144456842a871b1144035806f16f222e41c688b108562fbc3d08fc3118205462a9815097df229c85f844b08ce22821c6c8a716f222e41c68bd380a222b669a81010b8a114420988c120f642a43d988990caa42fc225871711410e364538b79117214a430a848708a2014c028804d115a15241ce88c1175e04042f384b50972) (q (ReplayFast.packedGroup 6 0x49608c80a507aa02b46578957024a058408c8caf014a02b4277813308f611d463c8ccb1b2602748e486851a264e72099c0ad023232bc277821f025e04940b08493222a029419c8d811a0631d4664846f008a360c6c491c902664e746c281d306421a8a277c0ad025e04940b080e3023232bc052833907aa01042da85b7009a025c9e1903901d2040c09f939b010a18c49ce81c503d62e24333831d06423612092c0e30926445408c8caf014a0ce402089e3024a42d4846805300a2010c02780ad043e04bc247939d17a2340c6a68cb304fa13bc432830510a52f46056847b063a341c65b8d19038e1cba092c0ad13c604bc08c80a507aa124c88a8125192a042c3458b8917a211ec23a8d071a7e364c0e891c91ae2012c613c31d20112f4605689e3025e124c88a8119014a0f5464a810b17121a2c0928caf0672360469e8d0308de07446c18d89239204cc9e186311ada36145e0c32120112e2608c8b43995e02b468d821e93c7046405283d5195e02b44abcc9d08f6326a3d8c4931a1e44544394737a3b233d2351c0ed0ccd1a361d49290895b075c0e781d51a1247646a1441d83b2074c69e91d91a050cee02793da815f172498840a5815a04640528caf1af9029620e849102320cec17d80ad0a2a14141bf857b014a34ac23c8d2c814b107408c833b0a0a124417d851506fe16d42d283df0222044c02080a50232010420e833b09220bec2da85a507be044c8e785050a2a0dfc39b868d015a15ec4f98357091e474435187b1095a34141079285015d1cde2bd848f038a4e7c0e781c909ca33dc9748cf0895b12b410784791a0d12b66588799063e12b2346c957015919ce0bd8c36883b04640208673195e16d42d283df02260444052841c895b11e46b840a5809e47fc09180a502fa49b220ec1190ce60cdc2da85a507be124417d8caf0082145c249868d017a10740d586f924be44b220ec0ad091e046419b91d10f621cdc3518cb1195e255c08c8caf095a02b40658491066e0bec1ab92550ce21074332468d8ce616d42d283df0222044c0568119195e0cdc24791d10f621cdc4ab868d015a0344019848f02320cdc8e887b11962124417d8357195e0104249804d01c200bc0428087038a278a4f9c0d701a231124f1c6a30cc23664055895798a611e462a47379b1e35bc1968d748d4704dc0948cb48d1b31dc23c8c788ce735f405646318096012468a46018c6235c22bcc5c10d45134e24981a8895b00dc0198c40883b07146798872843f03648fe4125806a00dc645410f88962692084c577076502b66768125023216d42d28c65015a0cec0878133043e04245a183de843f18049464133891e15e2084c11919da0494632810f015a0cec2da85a502124a7c897410999a633440ea8cdf01b63224098803509220cec17d804d00821454282849303c2079c6678ccd095a01240998ce106fe025c01780e902121a2c3469009254a3f9c143939b195104ce2098c4c821f1244056833b05f6013402085150a0a124c1ea8ce10266337c1bf832901ba025c01780e901ea043c654876f239e04b40e281ed03c207ac6668cd3199e334401b828701b645c2099c491015a0f54670833b05f60d5c2478caf0aee3f8473b857b187e139466d8cd319a2278c0e2804b063e04e420e40ad826602b42be833701c20eca056c337195e087c66685b50b4a4e9c056867307bd02b66578c3f19a2034c28b8505043e08c49d38ce9091e3f8466d83210096124419b82fb06ae338c0708ccd03a6010428a85b507aa027c67080ad1986111466981410f323f8c0969267195227cc217817d19c904ce09983d519c2337c23b8ce2826733a466f832b1912346c61f80d509a61cdc098813319a642d46704737843e33349e18ccf009233a40e980370cc21a1c0ba913f1985134e66f8d1b187e03546448ce90656087c66681d3009a010428685170a0a47ec2c193a704621fc40b3908f0e5e32a210fcce9009a010428685150a0a123c24984910e6e337c19591d919a6076410f8c8923d20d4401a813119a247ec2c1837f01b6037404b802f01d22f0467084d30bda199c4ab93c71281134e19c8cdf19a2036c8fd8ce9065601042478b89084210a43d8808519b6076c025926709a52f066698ce90b5a169420985ef0c1a2e2210fd1d919a633a439b85ad092616941ea809f19c218342f78b89222a087c0b54b898a1a14148fd858312cd1cde8ec849324b2334c0ec848f1fc2336c190804b09220cdc17d8357195e30fc05683d5191247a40988cd1083b034c3cc40ad89220cdc17d8357195e30fc67185b5091e169467083df065a04e42f7809f1986022c05686710e6e107423583e719ca1ec466d83e902fa32a2339c3d51912124417d8357187e01045c4868b0ce61ad405780ad01a60034668813d216a334a5c4cc89009a4974654908f02cd2e160f68ff6968732bc19b857b13c630fc66880d309220bec1ab83d5202e32246698131015e19c4344810b239e12b24f1c493040a4e2c9d341258232278c0924aa39b0a0e246ba49e3891e3f8466d8389071e337c6728491066e0bec1ab8caf187e4954338868913c632240b3925d02e632a24f1c737195e30fc0648033066e010424983d519c20c7c4f18ca907d24a2409681c5083a06a42f68ccd225e074c67449e3822202f4027903902aa) (ReplayFast.packedGroup 6 0x125474383731cf9037606f92fa80af455c02b84ab1d0e01247338227004e03748e08e63044636bc1af87df119e083c24a8e6b0ae23a3a255c0491cce089c01380dd2382398c1118daf22ae0cc42ba856f24ea39ac7478e7d041e12543f440dd808a37c48ab80dd1d0e0c460708ff881bb089c1118daf0092399c8ab91c10382398c74780051282236424a80dd24ea39f2113c2231b5e009c0248e6722ae14fc29c81c11d1e089c19880dd1d0e001446c4227804e14e429f80451be2455c93a8e7d044e3a1c07083ae844f455c0248e67004e14e40e08e8f0a7e088c6d7800506be2362111c0451a3637c20e0c1e1066a12a427240dd86620cbc743835f1cf9015e73e8055865e49d2013c0451be2009c0708e8701ba36bc06f8e6b00f601247339157037a070c8018193095612a473182311d1e160c10780050fe1009e0228df10092399c8ab8cbb004d0016002855f1cd5009e0628027004a02840518fef03820c42002c0491cce01146f88cb91976455c277855d0092399c0228df103ba037c13280051ce60b6c7484005845236bc0228df1040a001402a8057228201247339157000e32ec65c84ef040a089c1118e791cc615ee13a819c89df480c255872c827b04f41ebd137241d0dfe1e783d70b75089613c8e4c8207040c02d821f06fe337c067822486ff016c081821f06fe124c88a80a505de06d49d9816319ae14142d282ad091e4f0c183926702022b0415b8c1686ff040c10f805b19a20334112cc650222046210fc5b5014a0bbc9e941198076124c2488cfe8207029417785b50b4a0f6c081811901aa016c66f4119818e02941778515043d043605282ef2729040e61f805b80be031c05280d10196046402d91e3186e06d49e18c5b18860c1c62782e1093e040c61d810d187a03c411283090d364752112c307189e0294177851507d2314c10fc33d241104360528307189e0b8404f81771872315c1f792510ec9040e068805b019619ca02dc11901b2031c05282ef06fe087c112804d012e4f0c6a68d1700b604340bd8102821b124c88a8d03014a0bbc28a85050802326c8f9820506f202ea081c0d906fe04640528493222a340c27784951b0a07ac10f804d0076025c81c80c70b6a16dc081810d010a0d046be405b81b20dfc052849302324454681821f2786345c026803b012e40e407482ef044a016c35786b50d1615ec6599165050e0b3c69e457b9a9a00ec19d93cd193513be08c82cf06fe036408c821f2786345c05282ef044a353424991151a06016c02e848f1a7a09d4560920b0d621bc414d81b314350dfe2498119091e4a74065813306fe0c1c63980a5023206d463d8493222a319c24a8c69093e13bc16d8c7e89df31dc63d85ad091e16943068c6d0bde30521bfc0cb02660c1c63980a5023206d463d8493222a319c24a803b018e123c19e837f18c64f0c634849f127a42346368287162d0dfe19e80a5019604cc1838c7305c204640da8c7b0926445463384950076017c063804f027e42340428c6d03ba31a424f83510e220bd21a8c18900be017436086b70e8e06e4905829309a10c1e247849124d506d619f857a82cf0b841834133812e031c0624125836a045a08cc9f318d6013401d8097207202b605282ef0b6a169408883e2814b04640568125014a2d0c4f940a5815a04cc09780a5030905860eb81d903a61cdc69040a58d4e04640528133015a1a1c04e83d506a20d5c0b0925d02ce32bc1bf8c97196611ec65b437f815a332423d8cca82cf02b462a8c3d187611bc0b98c5682c3366434390c5015504ce08c848f1fc2046405283d5015a32644ab8119014a0f540998ca3023202941ea83510d1a0ce40848ca48267046405283d5195e30e40568125191e035c1a8835702c232446bc8133191a0384630925504764f2c3364161824a046405283d5191e075c6578c39006602b406b8c9d06a20d5c09a91450ce211bc92a923f193e31840bb8c8682670c840928119014a0f5464781d7195e30e4056804b01ae0d441ab8041028a04cc630804d1faa0794645820f0f32059c094908f190904ce08c80a507aa0ce40a280411fc6323424f8c39024a323c1a88357091e495411d867110561af4042916b03ca06246454125824a046405283d506a20d5c05681610266315406884ef1ae20dfc3338cca89df336408c437f815a046405281250266315406883390a0a0f541a8851506fe15ec6ca8161025e00d41ab832109de31e492a86711b3245149e781d91a3235e469f44ef8232029419c850507aa0d4428a812506fe15ec0998d9518aa05840568041009a4f0c8478d190e7232da099c119014a0ce428283d506a21454092837f0af602b4020848f08de04cc0268fe1278647a4439863102ee423c6cd8d7306424ee2099c13309de18c2333c09d220a48fa318c119014a0f540928166826702b42378505023202941ea83510a2a04941bf80e7067204cc6ce44ef82c2046405283390a0a0f541a88515024a0dfc2bd80e7015a01048e4817309de30dc63d8c7318c60c848ae81d9039a31b49198c6889df058408c80a5067214141ea83510a2a04941bf857b01ce0d5c05680cb09de49543388689076649742be8cbe89df32c462d8c4f18760c8439781cd2786310a0b0c505023202941ea83510a2a04941bf80e706723294099c57d0765))) (q (q (ReplayFast.packedGroup 6 0x914125823f0fce1f6c3e985c1098a070495b827504ee38fa11fc2c3259d019e2e980170062090c455886703820ad48ef87ee8037005c8ef801b22fe1f9a00dd17f114a4c1c42d4017802e21bc00d803100e200ec01f807500ce099413980170486223c2ef823e84e70acc1ad40678036019c01e803f1dee38e41668ef104ee0b44777401b802e00c44b5801b0485019e00b803112d6090c033801b848a006a033c01710de005c121806703f622d2033c017006225ac4a6852100ce00f4020837304e61de43ef84951ca209f413c8f6705aa3d421b9c017006225ac4a6852100ce090c2aa803d007e01047228f3f04fa158c45a863d0ef1019e0188071007600fc03a8067048a099416c835ba5a2005c018896b0486155401d8041129a09cc29087790aca0e541d088e70a7e0df2033c017006225ac12180670037092c00d87fa85e34bbc3bc4067802e00c44b582430aaa09cc3bc8067129909ce00b82431f86418444740678a4215941ce890a8063090c00b803104e621bc03389770ba608fe0e088b480cf00c400b886f047e00ec01f8041129a192c0cd80671b8e3c1c29b88e706ca3c4213fc64b1a5d09ce00b8031047e21bc00b8272806300c411f803b0c9209fc178820f058a375a178c23f00621924163c27f007e0b14782427f807600fc673403180620acc986801710de005c018823f04e70ad445a4031802e4c94018894c838309a48984031802e4c9443787cd048608fc0f885550c2e00f401d8031007e14b40cd8bed03821b14389863921e60c9c139827f1dee39046e382d51df63aa409881d911c909fe00b87cd007600c401f864b05ae0b644bb8eef1d4e36fc265829911c909ce1a1803b007e01047828ef11b8215f42b9835b06fa239a11fc23f002e4c9401d803f0efe1fea11fc017047e1fec29c8273119e25da139c017116a174c1598243002e44c4134886e847f0b1c29a82b3048615543e986490fb607ec134878122621bfc2e985db0d9a1fcc11f87ec8487090c4168017106a4c3400b82c51069090e4038017106a2094121819b05e1090e13f855d002e20d4038803d007600fc020807704860acc3c7881504e636a471d835f076a38f2139c2b30f1e20543338821104a1724243803d008209dc139918f10620f842cf881c8487005c121883485e3477c3e74243807600fc02082c50f1e370477e881506ca3c02112c2750449009e15b81bc80370b049674017802e1574310807100ee006c1ab83b5004e193402bc44f07423e8a013c01b007a01041ee8413002e17341f083e30786009c02b8a390ae2245202bc7b90cb645d200dc03d0082006c02b85cd07c20f8c46383c3119246e42e3884c80af006c01e804107ba104c00b88df0ba6233482288c28037005c2ae8460802f006c43385c7105a005c82987a1180643bc455401b8f32006c00b852f05e2090c3ed80571149090e653824280af121c2aa852f0c2e07c402b88790f52211c2d186c70ee20aec0cd863906b6086a178c0170a5e00c43de88070f9e2094407827f057637fc0cd81f50fd209a43d487a70b461b1c36f87590c7243cc10b937d1a660a1417881d902622dc480543138ba617d213fc03d0082174c2ee883107c2207200dc03b007e0b043bf4017802e0c4c00d884d119a14a440a92ab112d006e00d87e10e6e0dcc13f401b803613b4294885b104a23e422e903d0f663f6c87788a48037006c428904f0e6e215a00dc03b007e171c00d88d90f66195431482b325a2444a00dc041007a174c2ee85db09560f8400d8077061e24641f5c55916490c4e433893f0a5220b495588aa84ff413c3f141bd83f64e5a00cc2b91011005e298872f0bbe005c41688670aaa171c990401780ea00640de862100e600f401d8017003600fc020807704fe34d432580670a6e205442688cd11aa0f842aa82bb033606cc09188c7062636f472e8e3707d63bac148830122ba3a9213fc87d095623c46ff826705260aec3d387a10dbe3f0c13f906103362092255c4ab11bd1cbe39c887d11e237fc3d08fc310321cbc46f48199bfe1e847e184ab0cf6206443c889a91e321f44038879108d21f62df85c710d11e662e287988e7300f4020887d105a1ce41f085550f4224747e185dd08b618ea43ec6210c96019c29b887c91b34bc436785531031233e3258066915b099c3184873a0e22196365932c9057055c97347f18f6e1dac47447e98bbe4cda3efc5470ac51e662e3885a8e8f179c26b86068e7337fc4334737807601041a7920680af37fc31482b9108d009e01380568e5f19ec46147118526099c13f46c38e3618e2360c59520e11a6e1d091b48d1b115c98a467b88ba0542336c45d0aa646da255c66d12ee251429480710076010403b8905209e12ac496446180ee01c401d804108c119b6039803d008201dc2e7866c8ce7112c49a466d87ba462c1f14667878600f402085cf07c518c6243909e8b73084477945b7882a175c2fa45758a4618b22b8c3a1115915be2dc83e289cb16842d783e289570d3c904837a88c30ecc1bd43738a5214c43f342278a624f02111c089019219ec98e41c1890e41443618bec80af245423288f4804f015c230802680af249423188f0804f117c4884005809201148ab8e671be2009c1118daf044e015c29b91c10382398c74780dd1cd6083c3f887e9000a) (ReplayFast.packedGroup 6 0x114c55a4835934a0ae4542483190ca2b92416c2690c6120ae06b81d7065a04dc83a4827825206122a6c54d0a8e3ef20f2c1e903ca08b240ec0eb23ed1d06292876b259a1dc237dc5d308ae18ea31ac2b70c6913e606c85f50be2158c37d44f589f213d43a04677a4820d7c33b47f981e205323cfc64b0a151c0622b86370c7e40f43a290fe824b07649b7400d8392453c33e80c100160034092465f8bbe17a42108789078201dc14784b9051604543cf437d8c6e1cd4818830506f918de22b87b9207a115c3dc903f0cbe18dc2a990de8cbf1ee43d58457089643e231bc7b908ae40f499c864908ae1ee438091030a6a18dc15991251f8a2d445a444d98bce136432f47d98bce0fac26b82fd0c0e104c1f947d18bbe2c8a04dc09b01751e4e12592c28dc7186495e46c5850e476a309c2b305821b1430987d10dc61f62309c033006e14c430987931089184e30990d90f4e1b7c40e88a28d8b0b0416282b3006600dc459886d0ff207d4413821b0d8a1c4c40c894a904f14b44a546e38b8e1b8c40e479383ea1e4c316481d8b8e2072412cf151e12127c77643af81ca0eba3c9d2ad0435184e29486130f251f4e0198039068a14941cd83688f171f4c3c5482181c6099240fc60505b9207601b8035056e4c4a3f5c9630fd62574162930d12aa00e449c8b5d12b23c0c97787548eb71d6c31c4819806e00e42e4849a8fd7206440e87eb0576218240cc81d0fd614c440c87a90d8e00cc01b821b03e2209a40cc81d0fd637fc43046138c26206240ec8fd00662074469852f089e2b2c39187a9103e40da40ec81d12c5207e2e38860903b20744aa8523104e04040138860903b258c47e881d12b219ec3d98fdb104e04048778860903b00cc32582c1017204046eb82b710c1206601b80390b8a126a40ac44f238d203e1438c5e901347cc13e86b50d161cda394c27722dd117e2f083050a9e117c1a483b90e520e4200bc01713c10cee00b833a900f005c7ea4801802e49fa3fdc01717dd0c3600b830c8fe7005c84647ef802e304a3f6c017200d1fa600b8fc0878b005c1e247e7802e40e23f1c0171f7d00be00b802e810b005c04247db83661f6a3f0c211041a370a3c9c5c51b21199e33387928fb740843e9d0251fb11f3e24385c904ce3302279c4f309f64d4431347cd802e0cf481547bd8256045a3ccc453217518f6025863c89df4f0c277403184d200c2250c5c109411d2e22b874a8ec7115c5a240af8a5a02ba39cc2b51ab9056e298815a896314442584737824e4382398c0ed23ed059e18d81668dd7151c87d4573878215ca002c047000913f630c84fc8bc7178c375472f8c2a4b8227fc61709fd1afe2e487628d47171c94b46858a1247ba339c61925bd199e2e1919e8cb3170c95443fb867e0fea323c0392441162622b85888c7b036461346358caa3f6c134917909e642022e5c5cb055916ce2f586be8b4f4c5432c8f028b3f16842d3840c8afb2204930881a8ae3014c02783c90ae115ce029804f084215c62f4840c8ac704dc09a85f48a1f3a041c48e86895711dc76944618eee407427143e3831204f21f0c09101961a1433c869d224211540a6437d8aa611741dc834920860fcc23b839086f7005c61143739ba237ac2f78de486b70b8418d82f485ab0c8c01c80d9026a1982163c2e1245d0b0e06880d91bbd09fe1e085e90b6509ce3988390848717341ef423f867a454a0e0c0d1247d063e2a4876b0e560e6c99140778bd217346164075856a07d4134819b0b9214b43d487a70f42168c36386df180618e410b937d1a660a14157832703aa04c4351407384ce0a4c01e4071825a04ac7ae4041845a063c119403f802e013c287403b943a421440f40318b8e0adc99a4017838200fc018801700e601c403a80771076261c4b789110a9618542e383b3007623b41a290530f5222f40fd92fd212500ee01d804106f508962e3932c807f00fc00b807300e201d403b9092807f08940e0803f0566005c45e82c1100208fc4158934847f07ec0188017130e14a40188017130e24446ff91990f51089600b883a807f005c1128875006200ec01f877f002e08fc4c38ca7108108fe01d803f0efe005c4008075002e01cc0388077212600fc13f4225802e25fc00b8875007600fc3bf80171002170c45e8269002e20ec0f88031130e0aec298803b007e01044a8819b1dfa370411288ed06ca449a112c031002e261c01f87370ce63c020e0c01710e9019e29092d4807b17248744031858a005c4a8906f0c8e25fc2e0864912de1314290883b0a9601d403b84eb007a21d40188801047e091416d85630efa1c4c24c82251e9e09f4723403180e200fc03a82050496066c1328ef4803706cc8104017802e477c00b801b00621fcc32382730c6900c6121803103820b0c00b801b00ce092c0cd89670c8e0b1a161c86704961f4a0e0c031002e006c038807504ca00ec01f82c310d21f4c3238ef71b9e084c0e042c380e200c403a82650036005c01e803f05861fcc3238ef71c8a09e413e8f3705923cf2161c2430062005c00d806700e201d4132803f03363bdc32382731de20ad44574273858a005a033c07100ea099401f893f0fce251442d824b0c8e3bdc03381c1858a3cf2033c03d0076084c13e8daa803701d40188077002e17b427585d3048600f401f80670036)) (q (ReplayFast.packedGroup 6 0x42dc3a44c6b84d609a453a495f9fba442a3e8d0a512be1ebc3dd907b0fa2442a299c5290aa10e8e2a9853303ea46541d187af0b263faa634c457089611fa633cd1d127931961d0839d1719318e06591da861b0c3490b4c618e2a0c2262fc55d228d269e07889a6838336640e04c5781e24752629c24b13a5219645788648f27149c3c94c4f8a463162163c31b058d046e093811a91ab079c46a4c4d838e4812621c2c1221912ee08084bb16d930f67e68c3d08de310a4c3c5bf234d25fe4c3897e988b1a9480a47f981221fe2621cee708da3b5a61ecee708f63e9a61dc32b09a123c68c8849886bf0d847cf8de706be3e0225fc4bf11e130e60098b0e8fbf409c81787de86c30d846ec835d1bb90d861b083651efd30de06b80cb1c0d264e09a81291ce125164a28e231e92379c7b08ee1026a264a616c2bb056a2cf2613ca9709762a62611c0351b3d304e8bb856497531484293855091e32ea45d048a798263e0a208c8f1114e10425f2c1d103963bb24a8cbe51e4125164a28950982b04bc09a8e4898270e3c70d4bef819603446d34be5850e3a0a5e8c2c102dd2f0675e8e5b050e3aba087cbc1056e043a5e0c44b1391251606b8944971304a409a8e74964b386c7a180cd16492dc6475844912652d1622489f8968701bc035842a9683075483a4b259d0a3d647928e1b001b04ac0064099813202ea1bcc5050a2a0de2591c5050a2a0e024d2c0f526790036143800c81fb04fc07e497f92fe269477781d31e692c5e09a8646961307ac46142358a0a145c11a4ac18a0a145c1194a858a12433a4acc503260512fe26284bf173904c64ac813086670ccc18a4a7d83ea478252aca9f08962a5250dc449157928061ce8b0293ff283415b89ce8473081c11c8222813b40547ff809c93fb0adc15d89c48fcb148c29387e493e74dfc2a849ef8b8e469a4f5ca5f14c617248c049e3826a41ca098c1311c5a04ac71949e1873a4db24bfc9a512fd275e9d993a70aa116a6052822d188a3494698889b19e915be2d4856e939736042378d8293770244061402b892200aa451c33d22a1042e92e88a30215269e8d191d492b304bc4ac499182522f940c246ed8dda4952004c0091322003a4d2c1d7039e07544c38ef8932702247fd93bd0d4e092c8b34897912e4972007c0390cca19c41b29227001e42224c8c67122d125fe4c3897e832306440d584930b75261e801891492ff07440ec8ef48a8308342a8449583aa09dc2a042f7806e125419382f692ef01440ee80849147228c72f827d1cdd228e13b82791cc121d643a88a28deb076437a40d581aa03646dd496f811248724abc0d912ad25ae1918676826304c409781271cad258e19182f4918701344614015802a02ea4aec95d1f520c847c3495d86560c747ca495192a237dc0648db492b304d40948e2e92af032c70e495592aa3d047a2495588fa11e47a1493f866e24fa4a8c0d1019636924a6c341085524fe072893e8a8304c48b682a086eb0dd48ce409b8a82026a197c053065e02124a5c94b08f611f47d6494b9f4211e47cd4897825e48da107c20f112d251606680d31b45046e075811a9283035c4a040c3a776030a4a0c0cd1bf924fe00a925a9273012c5e040fd81fa048a37ac32d0de924d62ae83b2914b04bc376483b914a20ea496c42b07ce44e2492c13f0855247622b845d12332d045e24915922a24640eb81c91e35246648a8f17039a3cd248ac1cb03b2075478c4911831a4002485ca5506b524160ec92e491fb17ac20648f9852606cc3ce48f5852e0a2c09685f4801b08ec00648f188220e2c1c38e16908f07ec42342f985f200ba365c53103e218541a485570d961dc43a187a9201e163c87146cb8b32163480844ff8cf61b2c87143c788ba154c29782b903ea0f1c316859309fe1ea22c8c2b903ea14c42c8908091db171c7f4401983ea0062280cc031f8609ac28040758f52168c03a90f291cf14c49cc48df83ea0ae48d448d9a1ba41823bdc61907420d1c2b2877b208e275c7e34807809a201a46ad27723391e2e07283372489042619f81088abf466c2af878a91a701fc99448cf9bf23aac11d8eb0915f09a41358a7c915722ac4e48991115e26e2466c8cd08ae116c4f548cd93f6114c4f748c988fa3a82463cb5908a62d92461c0df010922f62a3934e916b0bbc8ce80a5005522be0fd91a883c301440f080849157151c2aa899290f32f3c81f4191832206aa3f0c7e110f1229622b845b155920ee41d8abe8b7337542dc820d042637322dcc5b91b891b0e15a86c2914745547d3489b8426225e24a8550911f01f40418264881717a4205487da1ee0e841ce8b2e90f33bfc1078dd290eb11d42398f9c8f3b177c14446c384d24c248ca84b90dfe1bf430785a30dbe0a3c36146e783aa02243ce45198dce1462437c0c5030521b62a9863b1fb241ec2ef8b0889ab125419384d490d32b741338a7e90cf2a141338ae090cb2bb41338a8e8c470d1c98d44f189e2163c311843890c30e847f24551939628042a889bb00262d744fe485b8c6e1d149ac455193fe28042a889ba90af171c15b91ac8aa3215c2a891ac90af0adc4d3419f8312071c0cf913724b915462e389a6837f120c0df862c894b1544252485191de0e844b9484d852617642fa48478a964142422c37b0f11210619282f49077) (ReplayFast.packedGroup 6 0x1254657807d02e212ec23682d105a601c412b82110a323d2225dcde71bc211cc6db4257991a23347708f611e92251412b449581ee054c657807d092a0f12250cdb908f2378a24ac4a1092a0ad450d8a9e892b1b5c2248b3c878b27545a2869687034a1487542ed9e923d8424a8e5282a701f423440f780fa0f140a9807d09aa05bc07b838109760be416d82ec896316bc1ed438182a613540b7811301ee12c432685cd09760be43f787ed22fa4d9a17cc53f150a41a41c0820304020be225dc153075512c60bc846c82a701f40a983c588d211aa176c46908d906a612f85390efe08cc0f282010351054e0a9825f0a7202e45ba816f150a080c10080f705f20e02173cf611f6a17bc7d5415384be05540a982ed150a05741ee833705cd0bb612f8539096205743bf8233040200bc1e281a905da01ec1d644b199ca05ba24dcffb0cde47b204dc955223a026c75841ff869e0eaa0c6c8cf12aa11e4791823b1c31026e23b8eb2811f1fc481f407d82ae01f40ff91e680fb1a1465382d102ae35ec1e18685194e055c0b5818d0c9a187c222851106a6023c04d807d05f63322047c157088a0d4c288851b06861424342846b02fe329c169816b1a36063432680a7197608bc0478cc886d3179c258408fa006065c235845105de01548ce886309660da49d8808f18ca2c94845844f0c4a12ac523875717590da627987b70f66168c391872b0caa23b495384bb06d2089415b85c7089e126c59a436993c20da461344bba54e168c52188a90976421c4f548ed84da252c53188ed056e2ce2531caa51536138c557494b97aa2ec42718bf0902b273415d8a88856326b415889d0811f30c45d9881518390236047808d0ee1218e4a58ed51dc611dc76e46858e2e1a1237ac15723cd1a160c683aa8187032c061454d82721bd2299c0e5013113ce2a6903c89ab2d3c0ae83dc85db0cdc19882ec893314c42994355967a2ed40098afa831b1c5c24c818d04c6055c8f3816b06aa02ea24cc18d02ae479c916816b0a120d0c288835319660dbc228930d09aa32d441b849910c642c42de84f30d0a154415c82bb150d1a1630b8487217e14a43d487710ec2154c65244998b0612e424c44d58b0612e426a88370942126634287b70f6a1d6424c4a4395522acc54f8acd133f0e648cd44998b46218c85885bd0932267c5b690f313a1267e15a899713ba4c6c2a847618b7e43d2342c63f220617745fa44a1889e128453f82bb1385128615b82b9133d0ac613482b089332acc6a28ad68563217c9b182b08887174c8bd85f287a717042f9418d84be14e4986844308a21c5c6708a630c96055c9bd91e702d60444288835506a61a141e980b5032e063443180c52162126479c8ec31ee23a7c78e8e0d026e035c3b044998b4212c426a83950932336c2278b8d174a2e545db84a1175912662d084b1068612642278a43173a2e3c8cd8b86948714a46c587a90f42168c7e192bb20f6336408080271485298e12f844308a214e49868ce10c96305c0ab937b23ce05ac08883430a220d4c34283d3014e065c0c68863216216842588be719b6298c5b782b715912f9e2d084b10b7a14441a1849914c612ac2978be694c714a496e90bf0972298c3d491870b052f9e873905b0bba2f9a670c25f19c1110e1e18441088611ac542815d19cb1e2c1ee4c1784be305c670cca705ba096c661815702d60a9c3c58cc8982f114412f8539261a192c0ab937b23ce044428883530d0a0f4c0cb818d10c642c42d084b1182e338466dcc3317f230846158bdd094310542504c178b4212c424c844f0956298c95d87551f86336a531ccd9056e040425e8b3a90c746747e8858289330d0c2d085bd0962298c43193390c761edc3da87590931298e5e58ba30732298a24cc49916ae04049828b7e94c72f2c5f4919b182d126624c8b93176a4c145d544998b4614ac98d849914d612f45314ce1889e2cfc15b8aa099b741ec08082b71531336654e84bd153112ae54b82b7166911ae23584aa8a6b0f9429a878f075520b630d882c9977135465a4caf995e32ea653cc2f1f7511b62368ca69993173485849939fb619542c84071932601c472c4cbb9ee23b0c2398f76996b3dc4761847d1ed912ae2558cbb08e611d47cb44ab9db23b842388ed088d711ac2554caf996a32ba1d3c3a9074e0212661c081215532ce2e690b123ce401403e919289ab32cc23c847b1ed5074e0e984d4998308040174cbb9f3e11f47d54ca79dca3ebc2398fb6985f30bc76f84771dad12ae66084ab1db511b66538cba88d711ac237846d1d9d330623c847b1f3126ee06589ba997f41248dc4cbb9dce11e47d84cb98eee1d1431b4cb588d611bc7604cb39d8211dc75f4caf9d8a11e47b94ca788d611bc76f4ca593ca293c4738b4899471424288858485ef029417b86471a012bce599801315e5327e2f59098993b37b411d8e428ad715ac9624c9b814a0d941ae8c509933029417780b91645325e31c92d7050932568ca8fdd220532467418e93093e39a236bcb33089e2d8a12bc6d704ad323e1a0833d0b0532366468eb501a636da646c0d701a2372a645cc0d27063042644c33d24e5321e1a0833d0b0d32160528327063635d263fcf8f1f723cba0dfc52f089e0e640df44f18c5a13c43154c77889631c6824862b0f4240ec7e1878698db))))) (q (q (q (ReplayFast.packedGroup 6 0x46ac1074307814a043410f8143036a365419382ef0a0a124c24885a51b020444017808713aa47246b882e10cee31540b1811901620ab46a98c7903560e248d586d4836b338c02d809f014a00e424793ad09c211041a086011a5a157490f81e1038a079c69f8d19026a01241838ffd0db24e8468d81b4860f029418d83231ae20c1c6c04601813e4e922e5c67f013e23c40298051009e123c6ca8d191ae218044aa45b5813e123c47188d7097a23422d6c04d00a602941778379013e23c46c28c7b06ba2a8c46245a9813e123c25f8b9f278e2e9a2a0c06900de0eca220c09f27450ebe073833d0fe5095e5b8844b089e232a113c2b9044d083e28b850504624e842a841b59a5a346411d8c78813f027c169809f0b5a16941078609036a290a108c0a505de123c9da8c66841f0b3c04fc09f0926095c05282ef013e087c086820f042217fc4bf835701660cec43a8103014a123c24884210c8e425c6ba8cb105ed095e64c81aa8423226c16e820f821a181428286030a1a160404f80a505de0de44518b22813f027c31983ae83a7145c282822f014a0bbc6a98d2d1b2a341c8d58540813f087c44d8493013e06ac37c8ac1022202c43f3409f821a0ebc2ff860312fe123c2488421212e226c28285cb0bda145c11781d304ae08d42d48c9b041e027c1088696813f036c08683af0bfe123c2488421212e321410f86030a2a16d467e8441013e05cc43a89ea84af0434210821f02ba44ac67e825683a7036c052803919c6365469f91dd1ae2341c09a804b03a518ce32583aa875f04342d6850d0a0a169440f85810c124764319833d075e2512319c5170a0a226c10f85ad0b4a207c30491d9045e18cc4eb8cfd1b2e286c1e293ab1999275e8ec815d1289084610682111881207e44d881f0219226e05282ef043e275c44d82d9113604342d685a5155e0cf40da80e714b20eca557c89b0b5a1694848810d0a0a4c6444d821f02c6050c1a08b091b2e326c0af93c919fa2dc422588ca94c7029418d83231ad929669d4860891370294177821f13ae087c0b1810d1136293e19e80a505de14549048c8900d24f224ebc1631645226e5ae8a59014a0bbc1bc810d149e226c10f81631936180c06d848f0922108484b849314c60b044bf81ab0d2e275c6238b172739298e0af8cfc94b3293c05282ef23ca036c2478491021a108484b85ed0072124c6718d711a5a47746ca804b03ae365c3018d3f026a074c8e992591a0d226e282850d149e160c05282ef06f216b42d28609198e365c8ec821f02c6326c44d8b9e949f04342ff8a439b2e33b450dc47b1b1127ae2478491212e029401c89eb20e9251628b8505046202941778944913702945ef8d0a846b08d444d80a4841f02946258cfb041e356206dc05b19be036c66849eb8096011463949d59b26360423a8ce29137333466b8c3f113633a24afc06f00d20ed24aac49f1235252e1969288928b4ed462e855091e301bc036912e90eb21d4669812b195121d6094813519550d3e1a78874902f01f440b48ed88f23d5a466c12b026a396a32bc1d504aa195c14d4407880e3a8a2c2d2c10b0e156490f40838102020c153435586aa2ee2205c5850b0e15642734233845a4cc411943358742484a13fc40b00ee09fc19a803e8fc7174c8d085f487f30fe43f1860e81932fbc0648dba9193117422b8bc4918f27dc1258a589153314c52042418aaa0902453cc0f08aa2f6a43acca3263e4d32206c5850b0e156498b4055881a01541ed43178bd2108418b470394de1c0c51f455b8ba6177c2ad45eb878210321c5c0cf071644822adc5db16410e1e45383870716384a212c32906463b2204dc13701350c362f5830c884710942118084894f129c2ad40418a7e010210dc19b0a5a086a1eec46907b9219e83d826c90c3116c4308ae4909b07d430d92d8886710544264333873210ca175c33305d5218e2e1884c89f3185c2aa81f11f911206240875909f1217e1f4847e8fe3148447847818bca22b218bc5cd0c190bae17583168433149c12581f1043117c62df85f08eff30e45fe475794f6004c56b47039456004c53546d7a6ca2f62342c5d325e119be5298a4f002628922d7cb9100262bc229ac4c521e5063e292818e8a671954279cd8b0c5214c42a844d58bca09ac84e44bb92be1e02250d10b092b3f7442f44718bbe15543818a1c801b033400643dd8a323dda064cbef019237f2158c2b107b9101e4648e94856321d415843dd90ea3b7a1e6c08b0122369a1c0c5090a22160a176c04b008a3852173c3dd066e4332158cee708e23b5a129c1cf04a501c6086807084af11a44d28182831b31ac433415381720eaa038c15308d614d4038412d844206b204dc12d0272395a038c09b00e226940b4410f819609dc8e540f79f5e3a341f48f8e813701c40b5815308d6039404d809710dd026e0388153030501f604d818d08f611dc6fd823b1d5901c603e80f704ae054c087817100e102de1e688c680e332bc1ab80b702ba12ec23682d105a601c424a8211119a0e0477040b788d605bc05b8caf08da0b44169851902120b9c176410f880e054c657846d01ee051c03e82d30a32128426a8211106e043c4fc89ed26ba0ac226acf4708f23ada203c15304ae11ac0ae840684af05d412b44959e923d142398eb484af054c07b846b0a66) (q (ReplayFast.packedGroup 6 0xdc0e3800f1c22058c0af8ded101209f4102868b127e18f470e4163801e38440288e05009e37cc6d38213101237b40afc3d51c4a11e4710400f80a6385c18d804f00a238140e38037001e382c6f9922501ae0b3c05e414f8d42053a08dc00f0592382a007c051009e37cc226800f02be058c08d8dec82c7057c0078051009e113470281cb1be604ac0b1815d1bfa37d49068c5682bf0a3c010806d02be38040d381630456088416e41639bfa003c028804f089a37cc5f7899082bf003c0278df3025609e413a8ded1c1e058c0af8dfd1b4e37d471283cd18ae44d434984490381003e028804f1c0a072c6f9812b00a6385c63e8c8100520fa41f783f107da388428682c7072a0b546f683d51c22389418d86f91c0209c413d8275213a383c3a681631b4e003c5f7848485ab141428642c7863a1a2c0278df3058e49746f642c79c3a013c6f980531c2e0fa471080511c0a072c01483d51c220b1c38682d51bf90c760298e171c3a0c74028804f089a1efc6f98e05039604ac0149009073e2202286c051009e1134421450584f213de37c8e008237443c08d427d84fa1cda269c6910d4a3fea05ec0bd1c123ae40c084d2817b3ae405e8e9b02f2134a26dd1a30ec902f675c84db1cda04a40a380bd0306032c27b818508d21a94216869d0ff113de26d8e6d1d7204a406583e7134d136e0bf84db1e9913d614384e18252448a0b3c38f02cd134e2698f4c89b73ae4269c46f1e950d8e19f81e086b349549e8923b01120d641b187fd0151130601691cc858f389470882c71c3912b62878df0892737a46dd84731bc912462ef8ab6891f1084826444d9c0a0a1c6f9444185fe130482c4437886e20d415d82b7139110de5b189f9056a2af210bc53105ee4ab410b441d809e24ea200c43725f90f1e5ae837f0bba0b141e3840111c223742e791df07ca3fc44ed8ba108b6259c838864121062cea200c401264a06d2200c4150bba100422d90710f6a1d644318a968803116c43543c7858a2be42e78ff115ea116c20a886b15ed0f162df85d325d90dfe598837f17290e8e2ef92f686ff2bc42d78b5d1726215c549437da52614049c643798bd217341e081d286e3121c262876c86bb148c3cc433b8b8e37fc15d9108860f1a049e842f78a6218a216cc54920a1080e1358a1282b335ec0ac903504063302156c5bf20f90a6615a83a284ff0b044ac423f8bb243f20f6c77f16b5036e03b878903da036a004c00922b108d60048370846300249a3421f80120dfa108c0090e5903fe00480fe841f00242b641e780121e1207dc00901f5076e004851c83a700242dd41cd95ee06d60098b388357302c588801316bd05865be904b168d04669af8c2a821b2d341cd8b3e8207174c2f940db84fe1e22059c44b197d02c613388f8815b136c97140a5889a40a4838858b068e165497a8438813f176447a40978a4a1dea043d2f309ee13d202dc44f078d00662988018802f17841be4009813e0294177848f09260024036805100a623c400b8ce324ce33a449e91d7034e47e44b0844f1932235a00bc009009e040c04f88f100a60144021806d014a0bbc249805b002e0d5c5918c990f62069c10882f705a221d200bc0170012016c034806f014a0bbc28a85b5010e482464d40878012005c10f806b00d201b4037801502ba47e467e8256802f002404f85cb002e0f9c5a1405b813e00244788053009e040c034805100de029417785151b2a32f46ba85ad02520eb490483570f62191a00bc09f11e2014c642804f0206014402180a5007232dc68c8d711b2a04a40e682e1093e31843294009814a0bbc00480b3015a1f9a004c05b00120434043801702d5021e527821e80b7043491a8009812e021c25c850d0a0a02c464d85a90afe160c16d91e900120b6411a400999360294193805b08f610746288d3d026a0022058c4930922025c043821f022200bc40080a50a0a16940b1811901620ab41e280db19be335c1ae8c2d14a9036e24981ab014a0c9c01c805b143611ec20e8d4d18ea340c022820d1a5241d416d81351a79021e04b810d013e02942498491043e036c19e93dd02c233a402d8111005e021c4a38c5b06ca02ac338870f036a11bc6d08d9b047e47241fe8d31190a32c4256800e836b0294030812905e632f417087c91ae9058606d8441263d036e086821f0286025c04f80a50a2e14142478493092205846748cdf275a11041a0860103c20c8c1ae80db243e07140f38ccf19a633340248801022200bc04381b5187e4e9c118800f0cea0a644ed41b58a0a16940b180b1055a4eac34b416182c211ec6c2416180b6087c0a1809f014a123c9d68441068218040f0921f038a079c08881b508f6272c68b8d3d18a24724024813502c106d62498491005e200428285a502c602c4156847b078a34a4681820d1a990586531800e812f043404f80a500720bbc671805b043e050c0da8d95064e05841ab837916460cf49ee80e508020f9c0428ccb038a025c65b80470252419462b409787ce02941fe87c90676364c6b8809724260e3c63c4161821a087c0a181b50926124418381db02c204440b1802f03a602c40d541db847e365a0b0c307014a043410f8143036a36541938ce300b600e42498d2d02c2083c8ec8d3f026a134c03d81db242a34642ae804924b23ff2107c0a505de) (ReplayFast.packedGroup 6 0x44541ac8dda871b014c028802100da12640d3855125b6082441243838712127c794426f84de416217fc4bd0e4209be1c48fa884db00ec00a820d1f8a1ecc32a87b70b4625ec4a48d8b04da09bc4ad426d80a601449a084b9257609d40b1420d9f8a1ecc32a87b50eb21edc2d18553009a003c029805104ae09b44bd89491b160bfc4ad93410ab212e496082cf25761fdc10680bc85ff01b4037849d09ce4462136c5d305fe16fc136844285ff014c028894f07a641e425c934112c109be00a88331f8a1edc3b984a3051e1f2c2ed8053007601340078043009e02fc8518b8920ea278c17f84a484db12e488c42579eb60e247aa41c1920e243c88187b70f6a1ecc2d187590caa23ec2e9805300a2362c0e084b9097a4d0447f41c18b7e17cc95d827510a5005601d8053009a0fac00a841101761ecc32a88fb205a243c9b0914b11ed00561c1803b00d601a4036806f04de0f0c0bc84450a22328c96082cb002902ee83d8fc511fd00ee05d826d00a20134027803b03821c5c42888ef05a60b442278b248383070405d826d0c4209bc326407da4ca216201dc1c1017600ec136807d0c42193412b83838e2e09be2b9846884af114412b903f00a2007c010804d07060b4c13781e70bee113c40b43838f6619541128051009a013c16982d113c22c9212bc4510a8e15cc12b87b3147218ec1bf8b67122d095e3108257208e195499682250b1e213c809885884db00ec05d864b1306241c2a9826d125e0e0c471822b070f171c02d4383930643243fb888d11be22c2136c44b18e222c415b816280fb259c0118021003a007c480897308a2014c028804d070609b42f384b5105e17fc4a185c50a52413c4958571123e1774169807d21cd0e0e4b9845120f61edc39585730046008400e801f120211a448f84e30e2e236a1b0c8a1110a4984411403b8176070422882cd05a605e40b5836101720e0c460883f112a23bc01d82b710ed0e0e2df85d30c7e1ecc32a83830026414c43f4383a0a622621b0c5bf00a2013416a85d30c7e1ecc7ed865506c2204c1c687dd00fa438a1b0c0130b221f5a16ac8c1107e2254402826b0a620b5205dc361017622e44c58013112502ee1628fcf038201a400e91df017605e40b54361870e0d841c18b5d12cd0e0e034805300a20074010806d00de10745ae89830a8e0b1448390c30a06147c29d853d0706238c3fb80bb034e12cc45883450fc2256c426877914ad10761ce8b5d120d0d861c3897b12da07044c5857312462b943db87b30e56411c20e836111d510762b9892300a21ddc4998157121e479c271836912c10e1e0e0845100a619244bd83eb1316258483d87b70e5615cc491836111d6138c48743618e2e11a219ac2c122b5005600a816a861b004c42141c1809a014c0e0830d066a0d84225838686c30c344c583611246103e2b983f192f6224c00988b886c3262c2318349009a013c7ec83b90f66411c21f814703050cd619a8573229624bc49b88850026228219ac1c1061a014c0268387061a0134029804f229624dc28c8917095a3f642ee87b70f6a1dcc39983f1009a014c02784ad122e01ac028806f1c3e10ac2fb85ff0c0617b425a8477125212c481083f31ea60eec14386f6861b014c3e2890f1226010c00f801d0042013c19a855d229623dc225836108ae23cc2b9830d083a485c48388ff082617442df907b21721ed4814848118d10d862258c070c96241a19ac90f1226240c326857310a623cc2e391b9106223dc227873f118907065ae86490382244c1b08053120e240c027806d00de23ec27584c51d1e21ac2d38fa51f220fa419a436188ae116c47b92f911e5070620782c516ba01a40298051003a008c026806d00de11747e791df07ca07041c380bb09d6140c1b08477096612fc46d440f96ba01b4037898312e6103c2758953098a11da258c051009a127c70183891e4d11de029804d1f22389c1c48fa4881f116422a892725f224da1f8c3e908ee3e121f6d01b0c590f362a49040873f11548074387870e2f4a18ec41508a60ee44318d410ccd0bee7f9862a85ab0ae40af420384d2080a163cb7b15a60ad450442718a920d141cd83928457117482987a11f863f120e3c99b057229ea0b1c05b038e2b5a02dca1f00b6259c0b1822b153a0eac02b422b80b608ac55d827113560b0486492b9066e02e48a383d9008109c654588e715b1016e1158abb1516058c56c805b153a310c138427b84d6177c250422b95b22a2c22b844b081e2a7450f88e713561c0416080b9261e1d420b1ca8b04562aec0b1827b08922a7213dc27b1f9e2b5a13ec4570e861edc360843882c709ec56b827d135607d41158abb0c32192456c89670a8e2b14553834925fa058a13ec27b23be2b5a13dc27b0456112c55d427b95b209ec15c89ab056608ac55d906b203e08ac55d827d207a051c3a8427d84562aec81e902923062a7213dc22b15762b6463b8aa684571c5c1154271943e239c4d5422b838e19340e38ad7153a2b64545805b80b64be4558405b82ae2a9c297844f00b63f644d587b70582097c39191e7265e2a120e3c641218507063c782fa836b06d45d94055878201520b1c7430f6e1e1a0afd3850c51046e2d084b0801f003c08d8e0e801f003c6fe41079216041a007c4f7009e37cc09480531c2e0144702806b00da))) (q (q (ReplayFast.packedGroup 6 0x2ec51993610305056605d8a3302b2060e97c8a3482b305640c18a3e82b329040ac8523209628c20acca3d017628cc97c8a350896056205dca41142a02ec3d08fc31fb228c205dc0bb147629040c18a3f0b8e37fc8dc9053131e28d4517800f801e2dd205dca4108b6060c51f85dd1022203483880bb0f6628bc32a8717142a28d4225822483072d7451e415996ba28fa0a5c49521d9045e8df833f2581025604a81fb03f2052a07bc13f00d503ce15a84ba8177116c05d40cf8bce063a05dcae50f6e1dac2ee8547089e0e84430919714ae20ac092409b826e4402007c00f02b1024e0078844810b003c1d7407d801e108a038c00f00e101be00783a680db003c17c406b801e1f32034c00f1709014e00787fa80a3003c3f7404f801e1dba026c00f0fd9010e00787e88077003c7fb402f801e00ba010c00f0109007e007837a803b151c6094015904e04a449c86aa801f003c00f801d022e01a401d801f00d600740108b5d002a03dc499892920f61ecc32a807d12560074010801501ee003c029864b08d201b47c9403b803e01a40108b5d002a03dc01d8961002e243a01dc069089600541ca801f0772177485b87490906010c20b84130166008407b8053009a013c01d864b00a21d444dd8e1307d237ba034c01d00422d7400a80f7001e007c026804f1236248c48b907b089601a43a8406b801e227c00f801d00422d7445088b92372171c4254069828e27c2028c45b15ca219a011c5210a89008600e801f001e008c49085d30042248c2df891708ae112c7e9814708d2069a011c01d004600844bd801f0bba003c049892f070e1622011c01d082a007c22d85dd002a0e54011847f0e923f0c31f40238046105400f845b001e01ac00a922b00d201bc1d9800f002a014c2348fb11f1203cc0364023882a007c22d800f00d600549158395089611240288023121e11a422f8fb101e62582028c2c50f1e0f1a021cc6d08fd003e2b9800f00420fc400f400f801e033c007801f009a013c0c1814706c2115c225843a80430054034806f0419003e00f801500d201bc23383b30382026c2078573002a01a403783b300a6008464f846708a2007c02680bb001e1ed43d987b90dd2196c021805110f618d44214051809a003c00f8051009e004c44e87c30202204c0dd844111b202fc7348eaf09864892021c01f002a0e5402187cb125e241c4ad88b11066223463486350366236405f826b0a9a1e7204dc01500d201bc1d981c10aba014c0108c9f08a2007c1ca80510086013c16982d10212192c05d89150ab61edc3d987b90ee6195432d83f1047a1f2c497890712b620cc446844b26c231a41a488d9094a120c04d86430642447a11ec451003e02ec3d987b50dd208f443d8101102602c4425423d803e18d418641c18c920702106c5cf058a3fc499583b48383005480c85cf058a3fc44af41a7809a013c0c14125979e18ea08bc45b08ae245a07bc06900a601bc07b40cf802a01a4037873f0759007e00f80cf0c96008a07bc3eb0765033e00f801500d201bc0678965076603ce02980510aee4d02067c983003e0054034806f019e19244c583ad00a6013c4a9852901e6104c20a89270782167c1ed887705de2254149857881e712f429485bf0baa0ab42f8844b0f361e5449b85a30caa125c6c588c105de0ae495c8804819f007c00a806900de0ed47e7864c812724bc1dc892080db24a418288f68077014c02780f6803f007449b801f1316005422580531f1e013c746839512a642fc3d5865b007615cc493845310bd00ee035806f130600ec493842b166d00ee036806f007613ac27385670b6500ee0298051251631fc4b240238a82005200fc01d126e007c010806d236620140d3887712a6066c788401f88924064477401d802a01a403787170759005600a809312e6007c00e8021004624042a9803a812708342a4803b8076033c09281c108a2013400780532146255c09481850d4a19e4079828704ae0b3c05e823b2506030441f881301262faa079c129030a1a9434891db1322045c44a887b1016177407984a0841b244c44e88811036004c4838b5d121e148c9558852838301a4029801d009a013c2088913113a21bc0a3857c819f01340078053009e1a7c741401580760054029804d08a21044489914b08ae23da00ac015019e00ec816898a8377040443d81b31025033e0678015122600ec092805307d64eda092c04d001e014c0288f2107123ca2067c015007601ac03689830b7e0b5412f82c1054e0b7200ac03b205a005401d804d001e014402781c11f8a1edc3da87b30eb2083413680cf024a0e247448f29050e224a092c05300a2013c4a88892819f174c32a85a30aa6185c01d804d001e014c028804f00da01bc13781250972139c2f885590b6606ec1c483291aee3c844a881cb11121efc29480ce8377014c028804f1f0e3a2479483e9110504962a9861700a60144027895d26821fac49e84870a5204940678e891e520a1c44540cf809a003c02980510086013c0678389070a3a0c79089511f8e04ac11e81ba84df16fc3b9861700760134007805300a2010c027806d00de127422084a309ce324409582ff0f8e09bc1c18f87019e0e1448286630ce219f435b8359071a13ca1acc03b009a003c0298f87019e01447908587091200841028c4d104a) (ReplayFast.packedGroup 6 0x31dc15b8a76834308ac57f41938b8e29da0bed0a700e105de069825480a7014c2c341738b560de4038409b8a460d242a48455189e0e741e692eb07260e4423f848303ae0334190809a827f0d1c22483a106ce09f2099cf771ca609dc7b0412797364d545dc4123a1a60af2090c37f17162ee457d8a450fb62eaa08cc64d0089042613585df06f9006e18282730035041e81884b681ff03ac39440fd8c361352076c61b108d01b605c806c81d3170c388407d80fa0fe2070c44d1c1502161318261010a03062138429004102163258263059e183c02984090226090a03fc0850c4201fc15d82b7136102164df8aeb056a29ea03fc1c714e101a60b18b81056a283a032c3c1083e0c2c47e4063823230a2027ca2314de0aec4cc404580fe39ec0228e4f01d6049c763804f2471011604280691d8e018c7ba814307aa3d9c7bc847b1ede0394022832706363df41fd8f68808b018c7ba8143010a3b1c7bc847b1ede039419e8021038a0f547b3803900d2013c03f8e7b0252011c032870701820d5c02282f31ed20b7c91140c180c63dd47638f7908f63dbc19e8947010b3b1c7bc808508f23dd2042c06907aa3d9c7bc8dd706ca05ac76380d100fe39ec09481770dda383a034c0691d8d013e068804f1bad01fe763817f00d33dec2378f7880c73b1c23c8f7880a3035c5a0404f819604cc707404585c20c6c179402d86ae2352006cd990ecd0006016816f0002351c3c5800c805b00046a383d5008a353a006ccd51a9611ec6a840018002353c243848b009e2102000c00d192600b46a5833d000232b40288d37028a24b43018d5a80a30034649804f000232b4245848705ea0d6c89d9139064e352414383e71aae3c3c688402d809e122c2438962801b013c2458487001a355c19382f4801b013c245848705ea018c191831b1a9635240068c6f01c204246ad400d828601446918341000232b4016806903c234dc0068d10805b123424480e5189200b4688823b060e06da016d24b005a4932027ccd50e161a440008cad008a353c03f8c930286030406b80d905b2013c6918d4b1a22331404284f51a6d030666a870d0d4e00044138cac80ff1c1c3478001195a09bc8a1404f81a20574624404583d23352000c0011a8e00e4246848b19aa013c649807f1aaa05f40b98c6f198a0114065809101da193c622407f80fe335461a847508e6352c6a78d5b067a04fc49280ff024501fe66a80011a8e122c244848707ce048403f8d5508e6353c8e28d490636484203fc04f192600046a3826f090e05cc2018cc51a9203b4083404f8002351c2458489090e26941f3804f1aaa0ff42018d4f1a920c94908404f80fe3352000ccd50002352c23a817f1aa9000666a80011a9e04fc19b8c350182048c0278924818300046a783fd1aaa01fe2378d5080030cdc03f8001006a00cc6498c49027600fe0728020800300046ab832d007e348c0eb8cd503420302000ccd5007e348c61a80fd000234440748d49032606840e7937719f1064e01b8193098233e20d0c04b01ae09bc24584892012194c355871506120f9c4d290151925064e0198375189103a6172915f22c203a2000c1c9000103f607e8cd481d3493425481930a0e076a03fc03f1a46335403d807f038a03a46ab83631a22000407ec31f01833524172913d018103a60e280d704de0cb40008d1103be34dc17c87192435000606b826f000231bc0be80c188e63552000c049091a122411d81b70d761af4329867d0002030201fc03f19a9013e07f8d5a807f013c01f8d3701d2269464981e91a9e03dc07e81c503c633140d08cf881d3013c01f8d37066e03a46a781e988f23542074c0e7027e03dc0288977038a078c6ab8d1104f233e201fc1e9007d013e66a8d4b009e11f46a7404f99aa0b5469b8d4b04de1234245813f06720ab46ab81eb1612013c63780e3008a3124019808905b6048c4d280e9034e324a16dc48b07ce0ff41ff8d551a9225bc341923c855b04fc06c826f091a122c0ec832b055a33e40f180211186038c6378c49008a00cc8b1808905b6193c0748122855b076401b82db01fa26946628c9303430f5c0d04279806e122424382ad05b60d4438e403f866e039c01f41a1891a121c13c81a085f3122424385ef03b20cb426842db87fe3524025826f055a0c8438f42d981b2035c6a58d2303ba01aa16ac2db1ab50ab6245848907ce0ffc6a48321061109be66a8129195a04bc64980f5026e353c030848b0912121c4d291c507ce0f546a492111a8d09b632584d700ed095e2f3864b09ae453211ec55308ba0e4a11cc547230908960fd86d2841b117422781250b1642a20fcc3450a921494391872b0ed61dc41b5888704720f320e0c61906920b620ddc34b069a193a0d3c65123e1063e2a48370830716fc20a818280b7171c2df805a8307116485440bb889613c2007ca41001e28fc9928a31147602ec0c7867a801f003c51d8523017616fc0c18a350896189c3d08fc30d1a29020c1c0bb001e28ec0c18a2f0e7e11445208a31262a063e3db876b099e28da0c1c0bb21a21e847e18a310cf62902007ca41146e003c51a8529209e28c2007c1830f66195405d90d1145e28546ff800f131d060e05d867b146102ee05d8a330306056651e815914762d4451f818f0f423f0c81d8a4108961e1c518418f946e)) (q (ReplayFast.packedGroup 6 0x8b497f825b26660cfc01f410d95da2a3c5a685d9021a13145b7410d8a920e9c29182930b7e4acc9bc82450f361e543b586550ac227bc1ca810d066a12da035c14300d5141e0bf846c8a0b119c0384503895e15920e6c0b306ce0bcc17187db05e1000600081cc82430004090411980020462031c00100c508e60008238809f0004027407f800201fa218c00108610b1e00082c6886f000421b44f980021b5a1aac00106a913de0008c8a8667000419944f180021c0a273c0010ead1356000908a89a300043e841278002049a261c0011401130600087e4897f00044ff44bb800227ca1d2c001074912de0008836896b00049d844b180024ce2257c001254d12b60008610895300045de44a5800220a2251c00121491286000890c893f00044ba4497800225e224ac00110e11236000864c89170004484448980022622240c001126111f60008c2088f700044c244778002224222fc00115d511360008b12888f000458644458002296a220c001144110fe0008b4a8877000455444398002307a21ac0011419108e0008bf4883b00045bf441780022d5a208c0011519103e00088b6881300044594403800230321fec00116c50fee0008be287f3000460243f780022b4a1f8c00114550fa60008b0287cb000459643d780022caa1e9c00114d50f2e0008c32878f000452843b3800229ba1d7c00117f10e9e0008b8287270004615438d80022fc21c4c001164d0e1e0008c1a870700045ea437d8002299a1bdc00117b90dd60008bb886e300046184367800228421b2c00116f50d8e0008bc686c30004608435b800230221acc00118490d460008a7a869f000456d434d80022aca1a5c00115790ce600089ac86570004566432580022e2a18dc00117610c360008b988617000457d430980022a7a183c00116790c0e0008baa85ff00044ee42f98002265a17ac00113f10bce00089ec85e300044f342e580022742171c00114090b860008bfe85bf000452f42db80022f2a16cc00117450b560008ac6858b00045f442af80022db2069c0d3177509be30f83cb0055053e332814e816702cc4db826f25f226e2137c9c1136a00044df8499209d02ce00089c1137e02cc13789c0816726e405989b484df26d400089bf08b6154c7ec87b70f721c8c395865b07861c5c4d9844f045614bc84a8149110e2b2c2de830304dd0ab6209887884fb112c99687a90ed61cac2918455073a40443cb85990ce509be044826e84f3066c2e4875a83a7012c02383f681f703ec91481d2841b0e642a9820c837709e498441b183e21b1c3a08218831715540f8819b0a5a121c30b82670bbe18ec3db87b50f76168c37187710dd222b440c90f30c720b8c9c083bf064e0bcc38581bb0362062a13cc19b0a5a17240fa82b504d21bfc37e85a30d8e1b7c31c8bed26fa00f4142832703aa308a139d2a11fba1da209fc525027d09be177896b16ed09560cd87130dbe325a127cebb11da3d62121c5c30ea643ca103c54705e215820f4c1d7065a105c9b441db822201b20e6d357186106ae02692c682ab0554969418f817205ba0c6c54b049d05f6856919d095d05b60a1804c8273179c25a4009867e00241d9412f8272495a034c12f234647d2000cff51f9e0b148ef80690002174c5ae85cf07ca3fc428f816d02fa0f1c1e081cd0d1a1edc3da85a30eb24dc40578b3482fb115c2e9834702fa216c2cc818d0026273427c800e831b2b9c53c8c95137905f62248457027e435c177841302f905b62e986170356076c0c681ed090e170426291970efa1c4c3ac8bc2815f004c0c940878b32166c043406783ea09a424385c30ba6185c53e86ad0ee210d4819400180d2081c12191df058a09541f2850900ce2b242a882b5074215741ab83ab00023db40a3844923ce3002033c207048601a48ef8255015e27a40338998815f090c03482070742477c16282550c3607d40c78aab03ea131413482b50a6a07a4057875d028e0414364816d014e086a12ac9d3151e2dbc2e184c503360e843f88549169900060fa8269056a07a41578bcd0dfe0d142a4800084874c940348b7d23be2ca456a8a0b13ea30720c7c525068a063a103cfcf174a081c7e78b3e840f0b143c78207264a2eca103c2c500d213148ef89df154209a40f482b5028e286405741e984d214d40fa82b5261501a67fa806883bf122499d4001856a00049ba4069a0de2d74324896703be303c8ef82c51f9e01a45db41e18eee114c39e4069868e2e04507816300d2465400086ff26ea15245ed41df96ba41bc324896703c2077c8ef906f16ba19244b38457207e07a45ae82c50f1e2e8446e88e11676420c0b141e996ba3f3c4ed41e196ba41bc32489670a8e14941d081e108ae18dc09f83470e96112404787450e4a00e41938ca104fa0dac21c847f22221dac053859901a204dc52b86e3048a075c0f782072202280c3fa41e196ba41bc324896703bf077c8ef89f7038e40fc3d98fdb232a058a0efcb5d16c1076e5798b96839f24744fd845513d1072620f83c12691071e46488a6836f247458a8455160906861a784468327064c0d08b1c8327064c58f41a183424c9458c41a1963e06845718a770a8e477c2a88ba903ea0ad41628b5d1fea000458d8b0f0df61edc7e786e315e9068658e819395c606dc57a8193034106de57f8717161e) (ReplayFast.packedGroup 6 0x4d0c6e440a1807203dc06d825f04b20b2c16980d102160b0c095927d0622028479d412b9b62376c0c08de907de44e4094cdad00d6124a085cd1b007101a603480d1029901a673281751d2e343409a8205030a1b1435286a71dda1a446cc8c5723d606046e38f1304520fbc2778f08807301a4169802901ee03d406d8135040a0b2c02282cf00722f94085803704ea08dc07080cb20ea0c64089804c821704d47328eed1c020a1c0658129132206140bc86a51e2649a423284b4807301a407b80db04b2081407a82cb05a6011480081c3030e042c35286a70cf2366435880651c02032c197803902ba04a2032c27503a2067201cc06901ee03d406d825d04b2081416582d3008a0574089802100ca1364095803905220a540b1403992ae008418c8029026a15ec83a8e011d2e3c3401c9253063e3c1a095c06b00e1042e07a813504be097412c82cb05a606145f7895701720ed4035806500e101a607b80f501b604d412f820505960b4c02282cf00d2042c353818517de054c4ab410b808a1a1c358810b1c623904143827503a206747218187200103de07a80db04be097412c82cb05a601140b8817b02fe04ac097813d01ee00440c48e991c0a3cc472183e10e6104f607a82cb05a6011412c825d01b605c40bd817f025e00dc12f812b17ca00a409a813b134a008420f831920ea032c8e1412f826a380474b810f1e2626ec09d8475071e008478683311e1104ae0bf817b20024d4c0c380f71e2611d43ba83ab1e1903de09a8205008a09d40e8819d0d621a9c0c2895701ee141a06dc2d31d5204ac07a82cb05a6011413a825d04b20814167817102f605fc74a8dfd1dce04f475783e3222e38d435786b90276269433c873b00420f9c06d83c1083e0e2c18c93491dbe3b5c274812f1dd104f69a181c3030e04f471a813b134a0724010412b81ea0b4c75481d10596011413a803704be097412c8205059e091472d8047025611bc5e0828726a64d0c0c38775033a1ac435986b50de21c1434582a1057e0af440e80131c6a2b545118aa10226152c291802120460c6432e86610f060632237c0f505a6396c0958ea903a20b2c0228275040a0a6c37786f10d221ac40ce80110f790cbe70093d71b8d01a609a806904ea074414d86ef0de21a44358819d002245bc3de8e3080d339947008e41019601a218fc32f1e1108de14d86ef0de21a44358819d222e00443de8e6882cf0a1c90684f4821f3a5c700810f1c81053668d8dc682533aa47328e0118c63a5a07ac2cf05a63af40a68dd101ea05d40b88e0b171239d406581850d4e1a1c18f40f585a60b3c75e8e9d025239d40bd817f1c163d94065809108de08dc0619121182a19f407a89a50e1247141f38f5502ce0f547a84237871e08dc7aa446f859e0b4c0948e751d7a05fc7b284731ebd04a616782d31d3a3af409484d30302382c06581850d4a1a4434e8c570ff20f9c23744d385a60b3c08a814d267e374218fc15d24ba39220a6c2d3059e3af418f8f65030205fc0bc8e0b171239d474e80891ff603c426986a518ae1a741f3814d08df10b4234431f88de3d8a002c17b0009012e025831f20ea120a2bec4990c4d15e623e836703360d3a2bbc51908d23d9201ec03d032515ce2238423082e004c1d7457196c2413c5a4456d890e11f22a0c3a1073a0c92139c27310ae26a211ac235258d0dce1b9854120ed153675e8edf0a9a3ba22a2cf3100923d947738f311bd204d40e585418066239229ec5cd03ce09bc6bd919d0add14ee17989c7056e268a29ac41705e60ad41a643db8b9a0f6a28fc50f02c5147622590470caa4d6c1cf451781b206143538d990112030c1cc9254855312dc009807e838340ec1a4839f08aa10f42cc82a90381145634d90528a1f18d43d982b7224a42147ef43fb88ae116c1fd450d8b3216547e44219801a10d42ae821913b60eac4f2848d27250866006843500b6265438b88c704fa27920d8c55d091900360d882b30432151c0b1850d00320034007450d87ae4c9c20e41b18aba12340d842198a4e0f2c10bca6d0a1a2e020d8c0450333058c15d82b50839003630b81f10a96092c2938dff0b8e4abc3d490af042e1b1c366876b0b26176c0cc821904821e4c2b281b124aa003461d450da556058a211cb5517ee108c0b18857161512ce2cc81f8861f171c2e28a86860f023c56e40bba08e195405d4139816a2dca08dc457089621ca047cb3514fe023c0808b2f167e117483d87b50eb2046c5038b3a82370c1c59f808f02022cbc22e907b0f6a1ba45d78b3910d2192c00787db0cbe0dfa056c64b1a4d023e59f811b1672417c3db87b30ed619542598b3b0a1a0acc2f38b3f060e2ce42918b2f0b9a29fc15d89c310fa1174047904f079a12e4599824503ce09bc1af8421084e0c3c09c80ad20064a02286c30713de29fa259c11b16722cfc53f86591669046e59f85df165e154c18386cf0f6619543da87590236104c59a93611666187c1e1802b1676218c53f402b87d6179c2e68421005648c208dcb3f0bbe2cbc2a986cf0f6a1d6408d84b909ae2cec9bc8a7e82372cfc2ef8b2f0aa61b3c3da86e9023606bc53f886905120a3c14982571675046e2ac92c90c3a12cc856811a86bf18341688606821b2e040868b7c867b14641af41738b6217dc0b9422d81ca0cf400f403fa502)))) (q (q (q (ReplayFast.packedGroup 6 0x22405486710d121a5440e811d1c6a0f9c0058ee9002241fc253924905d208c2008c34102d9002e02381d9120a252c76b806b1dbd000e0238221040a209c35286910d76002c01b89910f7a000c008804307ce072c0dc9075093a0c0418c83151bb500de143804280171a9c6cc86a50d2202a400580890f7a400c0704009805a001c010822103c603d416582d3008a00dc02e800901a20b0c0c090031b920a1c07f812880130b4c0038021044200dc06a805d02ea00b410e825d01ea23340f182cb008a0b3c67780251d2a3b5c07f80f11c6a0a7c062806b0146002483b403782ea00b400380210442081407a82d3059e00dc0128dbb1d2a03c48f5909b0f7900de01b8db30d8a010e8018dc8806f209c3538d990d4a1a4405491ed00161ef414390031d3100b600380210442081416980f5119a396c6d880d1030a1a9c6cc80a923da022472a81751be5008607a82d3004200b473481cb0092396c01b8db101a200cc466800703c60b2c022818511ca1a9c18c8d990d0e010c6f98089018649541cb83571d12039c93d8e93064e4a8c73f40439cb605d446181811caa3a443988e31028611cc745402da382001a010c007238203d401081cb03b201740218037000e0b4c7998dc924f63ca402c8e05104e02243538d99248202ac0168f1e80b30b4c07a8021039607647998d1f000e078c06f8265250e15a41084021808600dc16980f5000e078c16580450042234c44782651186039c03f88cd050e400c6e48f290a2e3812010c043008e00dc16980f5119a001c0f182cb008a098c02c82872006372401980d1104e239435383190d0e008440e8e4302863cac194832d1e5249ec799405985960b4c02c404385a6001c1658045059e009403f4039835a001a01bc12d000d00964888bc0800f03d416582d3008a0b3c003803919de3aa413a81d10086017c03080651b7600dc71a80691cb603ac8b78bc103ba40049a981c301de208401285591dae08d41918eca80d30b2c01b817102d100de01c82d3059e0b2c07a80070086017c03080651b76038c18c8cef006e01a45e081dd20024d4c0e180ef12ee208401285591dae050c11a842480d30b4c165800700b301fc022403780720b4c16782cb01ea001c021805f00c201946dd80e300b20c640228ea904ea00dc4d2813b004207ac774854d06420ffc76640659d52074402282750426028437882a105520192021c0f505960b4c02280391d5209d46758007059e09140218339135e266c03282a9012202144d485470a46417c3db86cd0ed615944c6908722360e144d04043808603d416582d3008a00e47548275069e0d442ef821519d6001c122841108824bc427385551f961edc04286cd0ed60b1c88d8565070a10ea021c03905a63aa41658045041203d413a8007048a0ae402184b700fe003c83087b70d9a090405f83a480870b2c1698045057200e475480f504ea074401b800710923b94021843726f6055c97c89a51d2a23340a7404385960b4c0228625000e12dc03f85df00723aa410a8ab68073010c07a82cb05a6011401c8275018e074409a8007030a1aa4379829b0542011425b82a9133a104410a85bf09224dec21b4043818e03d401c81d105960b4c0228275006e04d4003804320ea12543ea82b91091010e18c80f505960b4c022803904ea031c0e88135000e061435486f305360a8402185d901ea0b2c169804504ea091425b82a9133a2a2410a80688087044c02140c7819605d4063817b03020364800802510dd0366065817b02ea034406c80f50072074416582d3008a09d400380f724f603746f58db11b9236cc14380da81ef04d47448ea102ce3ca206ecd1b0197032c07a82cb05a6011401c8275000e0b3c0648957190649ec71580ef1c0a03746f980e1101e0a746f6869902ba13846fa40ef86de07749a9820f10410376169817f1c5205c46fa800706de0b2c02291e71c4a10bc21b40db89ea0a7434c40a18d62366413a82131fae02a201cc2d300723bb407a800705960114050800701b6223c169817f1e2611d41ec8f0c81b703d416582d3008a098c13080db02e205ec0bf812e81b70b4c01c8eed000e03d4165804501433994143807e80730b2c0d7803901ea04d400382d3008a091425b807f0bbe028404281990552003c2aa92f103e24032050c1dd035e091406e882104ca38046e380e70112082c78693bf08ea1e4201cc2d31a1a001c1658045014200e40ee900103860aa40ca8091010a03bc06e88211c822fbc452832e812312fc0b1403985a63bb407a80070596011416780b3050e39940b8817b02fe3a5c7008f130bfa0244065847500723c34071812f04c2451a050c00701ea0b2c16982cf01423bb405982871cca01140b8817b01b6043a050c1dd059606bc1698d0d01ea04d40038045016640040e181950142390407793c5133903be16982cf0bce087c30540db82fe26940b887891e2648b40e740a184ee048c4c689af01d603bc83085df214101a626687de80cb01147548275057a1c143598065222e061c9a18eae80731a9c0858d990152371a003c25f04b2081407a82cb05a6011416780db026a03dc01c8069006e09d40e880a1030a1a9c35486b10de601940d191170542061c00385ed2686199418c84c909d63cca085c04504ea1a9c6cc86b100ca3f5c88b81870152) (ReplayFast.packedGroup 6 0x2ec27d81fb03ea088c443837a81770d1c3bb8743074e186c11c92fd08f902461a2834706c5005e00b8375060e005c5508017174a14a49558a46808714cc3d94017860e005c08a885700862a54009816315224dac3db83c326e64be41a1851106fe02ec0158a990fb6285a015c5cd0786187c2f3809100560d7a05dc76b08ba005c29183cd0abe2a642f3813a80870c1c00b811510ae010c2318a9080870454183905d0f66195400b80bb26c2010a08ac30714e6045422e8aee822b143c00b40d18a52064a035c5d3082a2b943da87590bea0a3c012401786aa005c035815306160c2418685cd0bbe409c3d987b50dd21edc3b5872b04ce115c2a3812101a20454145828f209a12e40ac832482430c247ed8307232a0bfc160807081a317a42f582fd064a15048d7401780d60c3418585cd011e028400b837f0bd201dc21083c1116a0f6a00bc5cd0c6e1cd422b808f0bbe0ee40688303002e0c92035c1550612023c001806b00ba02440ad812080d701ac047800301960594042803512d204820b2c2ff064a05941bf9391060d0596001808f019625a2035c2d9064a154c22e808f061612e4035894702c20bfc87987551f86415a0b0c2c101c600da0adc0e712d1055618581550bd20c9422e90630f6e1dac2e6815306be12e40acc4af18b10556184837f15ca1ecc7ed83c302a60c1c8a491950a0a0b0417f415388420dfc57287b31fb61ed4185837f0612185c0a9830d07721e0416c415386120c1c8ca802f05fd053e2478468829b133c2e084c52349050e7e1850120c2003a09ec05b0c5104ee1ce85490e561dac859413980b618aa097c16503ca00ea095c05b0c4d0466042811880db02e41608bd1022201b2091c12b024504b62dc87a30aa10036006843482570864278824b025302cc00982e482470d9c12583b2823f14fc05c823280db000c036410d84464a6201fc55d0219000601f8000805700ac000411d8272000201ac035000104662058000822f0684000405380a60002087c55d0231042e136800081ff095c00040f9822e0002010c021000103de206800081eb1d1c00040f1a37e0002077c381000103ae2ae81fe81cf328c00040e383520002037c06f000103862b5800081bf323c00040dd993e000206dcc870001036695f800081ab1574455403380660002068c7d90001032e9a680008193142c00040c787d60002062c55d15a1030e9378000817f2dd400040ad98860002055d2c9000102a612d800081474b0400040a187620002048c4d70001023e32580008113159c00040878ab20002042c539000101f629b800080eb137c000406b89ba0002034c55d076901961d4800080c3160c000405f8b02000202ec58700010166225870080ab29840cd8a22809b00344ca404988aa147483340478b26021a021c4ab05b100e62df8430806b000c056403380061e7a002c00505d900b6149831c805300d40d3402180061612000c021000200b44b3848d00522b54594844b16fa0adc86a80450f4e0b0436f8a0b00e63072014c001004200cc014844b26c2441c15b8b6880531e847e180010b7e008437d84ed005100ce01080330f423f0c45e86fa806700840009361158500a601080010896189c01487a0805b17b40108001089600b42948c1d158600cc3518b6880670084000815910ae28a2016c0010042112c0198039005a0adc5348c77149900e60108161000100ce010800115aa412c552402da5560002014cfc30e0100860168717004200044b380330052060c01c40298042259c0da8028807300844b3802917ae004c5a340338042259c019802916a6004c5f9403785820092010c02d02ae008400080390e2e48b422880431512171c01b40438002010c4b88ad51766282c22785c702b601d460e4043805209cc0004039805a00be1608157230648b48f3850526f605ac0aa85090a360d4c2148427022202d40d5822f005e06940604037806600a40008b5316fa023c2f2852f0cda2d1a010c02d00520004159802102ae460c01b85c7056e2df4047822b168d00de0ab800115aa2a6c9168aa50a0a104c106402d800200b45af82b7157100b65af8c0b005209ac0198be10bca4c040164033a5f22d7c97c8c0b0052000442b8ab8805300a4588402d8002362c5fd4029800229e438b85c716022bdc1158b28804b000c16e4021902a0adc15c89a880030084000896708421734853800112ce173401084210bd20dc41b28389004a0df413d8147000600a4159816b169e0b1c19a846b02fe0152014c365004a0dc41be847107110096012835b08aa0e0a012d2f900430e241b8838d08b6008418d800112ce0e0c7ec855306660d143db87b30e56411c27183910eee0d6417e835b0bce055c8f381e70a220da4971840501f214f2010c371071a00847ec838280431ecc1c383650c36179438b835b07721f3c1fb4011896218ea005c5d30bba108a004c34f09ce1042003c1990121000e001817f000e400c01c822102e20b3c16982cb0012047c02683190a8a078c12e807d25f2071c001817f059605c400380390442002408f804d05a6078c167825d00fa107c97c9003063215140bd802901ea06dc18c8297052a0dcc19f82b0801326940b24003805a001c010822104be081416980f5119a078c1658045059e0024064800319de00946dd8dfd0066)) (q (ReplayFast.packedGroup 6 0x1ac4188057004e01048608b0680d7113c0be401d803a015e38b80170742005422780270dea452c0758451055a01aa013c015001a17a4013905f0f6e1ecc3b5865500ae005c8cb9053097216f4210835e80af46f400a802720be1edc3b58003001a17a429185cd08420d7c25c919711d2005c1ca83350039009e97c80150a4601045138ae1004e29d200ec0150082151c21b80d5003200540208ae1061e4a6a00ac091002a00bc0064015803a005402b84170a8e111c088932680af4be4048401d802a024497c82f2802b029400a852705f100560528ae50f6e1c8c04880570e2e1bd400b85fb0686003c00a87d30915005622d85dd011a0074128854715ca1edc3b5856103ae1ed4399861703ea4dd42868cdd1afe11e41fa801507e5015e04882f115ca1edc22d808d001a1c5c37a80170a22033c02b40a595ca1edc22d83e701220034052824b0e2e1bd400b851105e2033c0e640a595ca1edc3b5808d0a8e2ea42b24091808212b41b18091008211140528041089a177c83887b70ed60f3429082e0814b0104125806d05e90246020844d0bbe12b483887b50dd21edc3b5872b06c6120404685470c2e005c2fd852506ee02441388149232e033419081d7088a1e5c11d87710b363374912828c811b01041ce836307421c5c00b406b80e20b3465340698892005a020c0410a46413c22b844b014a005c0348adf0922171c54040698a4601b40908109037a289202bc2e30c8a0bc2020c04107e2003c1e385df08c64d1422087b70f661c8c3958fdb232a0be403680170a4a0e6c0868270808310b42a38617008216542c985df07d202ec1a490f10f6e1ecc261872b0ed6411c9ac8797002e1dc40368ba88083151c36787b90cb61ecc82387b70ed61c8c21686170082081403680170a4a0d1c2568541089204fc42d8a57232e0db4092848306d6025c1938599049a04dc04684a101a5010621684ad0a8e1b3c3d98fdb0f6e1dac5d4803f03f600e4251814b008204ec1e6843a80831ed43db85470c2e0ad42a884010c6100fe22b845f001e0b94157818b082100e625181272101003601f8039008201b40064041808200fc01c800c808f16340234041802e0e8429281b1007e00e420e80570a8e185c01b83d303f6020c9a583d700d2417c6c387b70dc61dc40b28402807306c402b85470c2e00fc01c82c1006e0a3c00183d10012020c9a587b70b8601ac3f1857308264be427c891d126a010461780d6807306c401c8003023602f201cc039002e0e84260820700ad00e60d8803f0e2e00e408a810f0596048c05e411b807e131425d41158362015c01f82b3086e009422b828f2252131416a82af056a154202bc03f07960d3c1f282930bb20dec0a6847c809b29749558abe807f054c02681b1007e015c14785470b7e04543f1841300e1015e02b8024822b00fc02692b1007e01342df81030626104c02684c5007e16fc2e9811b036204540f64153807e013402bc2b3078900fe0d8803f05660b04165804d130e1e8460187a7017a22a40a9815b135d00fe08784b700ae00fa0bec06d002d015e0d88025051e043c02685bf0a460adc0368017089e40dc3d387a10eb216dc55a92f9157e0704555404d809a05f42118057181e016c1ae8bda80af06c438b8057002d05f602d92f9009a303c4c0897d0a46112c31387a90f421eac395876b2076196c04d8bda80af17ec02b404d82fa148c0b18027056e043c160804c82fb148c0be80170e2e15c20bec05b04562d220adc759007e46540ad80b282f7274c007938f169902be05782ae82b74ad42e1815a82e7000c047805d249e329a0b6c01702cf076c0c7416586861bd20adc2670526176436f86e901d20a04145819f0511056614985d902ab06cc8364153849607d41019080827711041258338808302e40208c5f0669049e0fa81fb05f104864fe83a4822314d429d82bb05722a0a07ac469067901960328ca6817702ec22640d7873a005c2fd8d8703f102ee23183e8812f0e841cf8455096501861a285490a4618549ba872f011a089200dc3af06f6116400b8399068a012c04b8413022201841f2802b0726153c00d83b280c3005c1bd8399075e025c209811100963ecc3af847d02ae479c2888509075e0f2c2eb8413000601841a784b9129a090c089836705824dea04bc3af06f6005c1cc804b012e10541e585cd0176035c0ab91e7199200ac856839318320c1425c8f8706be03bc165817281af0ebc1bd8459002e0e6409384691f3d02ee1d78097082a0f2c2e6837b002e012c05d836108c20e4c04780f48177055c8f383530175025e00b837b07320ebc0258111012e055c8f3835305ce04141d3834f04d248b41f280bb0796170c43182930f2a141436e82b3050102ee7e88cc8812f0d3c0ab922d1f3a0f9404783cb0526093c16b8504809702ec00b92f906c2049c1d3837b047215b422a83a10c3611ec0fc874f08fe120c09b83b303f6025c39380d7049a012a08ac96908ce03ac1584111802e0d8409381e081770ebc1f2801707420e9c30d85250176055c08a8111079606c48f38415069e08e42fd834310c6361c3344115874e07ec1d94111875e02ec0ab801723ce0dec088839309aa3062088c3530a22179c1b481e702fa1014088856e8177005c1d083a70a4a0d8409384530eee0ee43c687430e56) (ReplayFast.packedGroup 6 0xb2400d401d8dea11a200dc00d00221084214800301b617340508001004a0a8c92785f902e6007c116806f0066032c08e816f02d6005c37a851907aa0f3c07d8179089e04b2008c0110b9a11b400d90a708d1006e006801108da329c2e680a1066e11a42f483c100ee024c03288b48023332437a8ca7066e464a005c52d00cd000600680010022005400584ad001213c400e80870036008c21a80b3002600fa011c00d00060b0401b80a301f203c49a5811f075900760068001002a13e427885530012002c25680030ab6018c31d87b50f661ba47ed802303f6134482a801d0566051c01b80a92696020c01d812f0232063c4a34023802a1074058845e803b465401c82a9086900060088015001612b430b84b10002007419c843b06a211041a490570f6e46c416a401d8002004400a84b1001612b42f68015007e128c00e80230bbe11dc05981bb2329008e00680150c761ed43d986e9105a3f6c1dc919505e602cc085865f05c5007600a81930aa2008c16f4001801a004400a86370e4a028400182c1006e038c15280a7016a02e40298001002e0e5442e8cb9253214ac1bc82c48023003400a800b095a0d8c1fe85530696004422685df20ae1ed43d986e91fb6465417a8085006e00d4222828f02aa0fe2008c4f700174be40068011002a185c005834d005e104422d833903ea00ac38b843b10da0cac00b855303bd002e00680150016000c0088717094a005c1a6843b02c6104420a8399068a054400980bd0f6e1ed43dc872b0eb2196c11e848505aa10c406685632636195c2db4011803a004400a84f10036117427c401b802a006c20e83d70047177c079401b802a174c2e18c952206117c15787b50526099c0cd86df0dd21d64141828b086644e2008c01d0e2e005c008800d002a11742a980030532117c82b87b70e56052417e80c70202006c0074011802a0fa42ef843f232a1ebc3dd8011094a108436182da803b003400a801d00464be417987170dea00ac00b82f10686267c1714023805e007600a801d025210d200ec00d015a005c1608085000602f400a8157006e02a4153808100f2330c0a0814509e213e4097840701ee346c64e8399119e250404e401b801a1edc3b982ab0972032c37a4015801a11f401880170a56008c04783cb0b820f942ec801b003a0b040018085069e0a4c00a822f032e400c0fe8393010e436c25c918c802b0034018801707ca0074011808f074e09ac30d83cb003611f40f782010766178c1c980dd06f60bf42ab8399068a00540838390806301b400e4023801a00741608003004602fc08f80c8804700341d98017003a0b040018085040a0f94244847b06f60e640118513010e09fc7f6811d0726346c0d9803100ba251c3af8319066202f43e08f3312823abc0eb81371ff900c600680891e51008e006801d000603e406c894702c1006e00e806d00350076006801d075e008c0478031051e1e22018c47d00620f941a7826706ce12e425b86be80630034011808f003a01dc1d74023803a0ebc23e84b7001a0f941e585d9069e0a4c133836700e61afc36d84b9097a1b941c980ab035e0a2200ec57908fa008c25b8031001a0f941b3834f079601cc36d8c030dc21b1c13382930d7e132c2e48487074e007430d81f5143a1ce4335821b02ee0eec04592430da100c623e834f06ce00c4020861b074d00c62e483e504ce0edc2e68255006101061f285e50b92099c243909d00631bf48ca83a6804700341f2834f0b92099c1b3852d090e18641dc866b0eaa1b6c31c82ef00460f2c04785cd096e0a143d2810509c9008e25b8072803b0d3c1d38367096e431a00ac45525f20d82006c015003a00341b087170095003600e8015069e00341b3806d0095003600e8015074e008c00a801d001a0ebc1dc85c9090e00c407e83e480631bf48ca400d8046007400a800d0b9a00c41d3834f04d201b421083c107be0d9c25b90a7020a0bbc13c4031803a00540254023803a005423e401d802a008c0208031003a09f45e6401d803a00540188023008209f402692af13d101360118015008200c413e8aaa808317142e38ac88063005400e9189107a20e400680230bda112c2be87a90f421eac395876b2076196c04d8a528047015c38b804d0f521dac02b801707420054291844f0062008c24387ab0cb61e8430f801d001a01042e6914b0dea0f0c2f381910dd617ec0bd845106863b447858503248e03b423f813704a5013600e8015096e27bc2ba804d089e005a02bc01d002a29744fd8abf255e3002026c717157d007600e806b0a460054018cac916de00c4530401d82fa1bac00e40418a4600540808a6500622b3a00ec04d00d642fc3d485c50a46145425c83a106ae1e9c36f8723003a00540068bbf169a010418b88af15562f2414782b70e3649c2026c06b217e1ea43b58a57048a17142918515098e1e8481d8723090e00741608615002a025c56580a700c22a145ac896916c901062f485cd084209bc858919d06bd0076035801d0a46189c3d08fc3207600340178523002a01b400b8777009a0312013c04d16c900762e285c7159200562a38041002a015c00e806b011a009c2ee8ae508b620c43db87b50f72163c3b587330cb6074c0368855002e0e84430919714ae07a423f4027811a015c01380411559023600a85c7003a))) (q (q (ReplayFast.packedGroup 5 0x2e424c4011801e1ecc32a80050566000c008801702ce10da008c00d0002023c227852f0255003e02c800e800b001400881430f4100460068001011e016c09c806b09e5003e0068001011e4dac5e286851495001600287a11f8601649b58afc800b00340688001011e04f2000c001002200640078005002616fc88187b50f661d6432a899321a2005c059800d000600dc05f828f003e0322002c00f0032000400880050a3d003e00c8011000a00040078b490aa6006c15982c100b6273c9a882f680370064007800516920004022936b0f661954003806b217e2daa007c001002200642df800f004a00dc15980432205003e00680010022006400d801700fa16fc001828f0042154c0a884430f6a12e437487590192017c05f800f010e040483c82c9008a01fc0ac8a868043003400080110032006c00b85bf0006008402291030f6a1d6408184b9019202fc090402185660b044e2853124c6003a00fc4b90205006e227852f0ec1006600c8045004a001425b934b0106003401280a9007600140c783ad0041006615982c10036274c0078001003216fc17b87a90e4614c445d8b4d117e000c05e8011048e07c48cc8b6502ae35ec00b844f037e42a456581370832239200dc00100320acc160801f00461ebc00d81fb1331008e2df87ad09e5007e1598001003216fc0fa82f70f42300c00dc2b310ca420200cc0051702000402d8163056e01141608a0f003e0bda008c0010032006c011845508a2011416080010592004400b873f13f6009e2988026804701141608aab13d22d346ff801f8f42300c8ca401b88a2001400d401988a2001400c801b88ba115c8a5891880330acc22880010032116422a801b003e0adc22a9387157d007e006800313a62d645b283c912d2055c28d811d022d006e00082b916b24be45b2401980022d3415b8aaa8023000c05e80010a5e113c002805b0c5e1e847e187a70eb21ba40088019001e006c1d18249042e2a3c43284330526027c11f833b09b63af200dcae90d0a2bb200cc2270b2e219497882028023016c059814313a62664432815e800b0034001801108420014073801d18790016006801f0b9a000c011807501961bd40a7800d0b9a007c01180750c12174400180cb0dea071403d8011084203fc00d82c1056600043af82eb0a32030c24c8543000a02f42bb8ee7026a003422589d9004e42bc00c830e800b001400186131f1a3d247708f611f6a04d41908050804700341ca80110842007c07f842900060004060880700de070c0728017089e008c8a585191bce388c7968f490dce3d82011c01b0002113c008852f0566104c22883ec803f) (ReplayFast.packedGroup 4 0x2c2788013002201b40344011801a0054000845721da1edc31b87450582023c0238011252a13e2008c015028e460c00b885b077a005442d8623077e103c0084013802a02bc21c4011802a155429586230dc6102404a400b801a005422b8001011e002427c8553069200443db87b50f661b7c3ac801900260a4c22f807f0166002c0c94013801a10c400a85d30002023c00483130836004c172840f08be0abc13387cf090e14b40cd83bf077a1dc414181f703e600a2009c0150946004c154803d0165006624b849f086a10e4841841c8023003400a85530002023c0a8863b0bbe0f5a007c00d000a000404784f6800b00140078bc9001e0014225800d0002023c5558b4d0d4619ba007c00500220064225800f001a1e9c36f8001011e016c00d8a2d14da288c027899900aa03a200dc44b08aa1e8481d900f0b3a165436587ff1006006a007c00d0002023c007401b86921ea43d084fd207616641df83bd087a025424c867280330034000808f00060814160805b02da0d2422a844b0a5e2de41cc905300921ea43d081370e4640ec565849b0879004600680050002023c52e8c0f162a16fc00889fb00d62d9417d82b7157d00460028026801f016c2be4005801a00141598001011e003c3d986550022115c22587630ea2005c0a3816b0256)) (q (ReplayFast.packedGroup 3 0x5a40ba81710262003c0c785190016001c7628e4b1cf230dc44b4007801a12a400082d1000a023c088843700fe001c225802d0011002e002851900020b4416683dd0266002a007c00d0002023c00282cd00e23ecc168801701320814008800f002900460068001011e004200ac00d00063d247b08ee103aa2762009d14b000a26940098017001a00041668005011e01c49ee83d501ea057499f4013801a044c00082cd000a023c001807d00e20f5421580e101bd0046035844909ed003e00280b7149220ec35183fb0029002e0068001011e001c00482a900b62a0454784ff1339001697c800d095200040478005001e) (ReplayFast.packedGroup 1 0x70012003400082cd000a01c4047800302d2044c9ee894d01de0072004c179000f000416882cd000a000c8a5801302de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26238 : (runProg 6 (evenMask 217) (s26238,get4 s26238 0) p26238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h90 h95 h96 h103 h106 h110 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4186 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R (R Z5182 u114 114) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2230,(R (R Z5827 u114 114) u127 127),Z2230,Z2230⟩,⟨Z3096,(R Z6958 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4328 u91 91) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1311,(R (R (R Z5329 u90 90) u93 93) u103 103),Z1311,Z1311⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6099 u64 64),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3388,Z7275,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R Z4538 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1773,(R (R Z5460 u91 91) u103 103),Z1773,Z1773⟩,⟨(R u53 Z2736 53),Z6374,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3595,(R Z7527 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4727 u127 127),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R Z1975 u110 110),(R (R Z5585 u93 93) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2907,(R Z6658 u110 110),Z2907,Z2907⟩,⟨Z3830,(R Z7812 u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4222 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5206 u87 87) u90 90),Z1114,Z1114⟩,⟨(R u106 Z2271 106),(R (R Z5862 u114 114) u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z213 65),(R Z4392 u93 93),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1420 u32 32),(R (R Z5362 u90 90) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2634,Z6160,Z2634,Z2634⟩,⟨Z3445,(R Z7387 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z532 79),Z4612,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u4 Z1828 4),(R Z5500 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),Z6450,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3671,(R Z7617 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z888,(R (R Z5077 u90 90) u103 103),Z888,Z888⟩,⟨(R u48 Z2044 48),(R Z5695 u114 114),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),(R Z6710 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3873,(R Z7838 u110 110),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4254 u90 90) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1153 u31 31),(R (R (R Z5234 u87 87) u93 93) u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2342 u110 110),Z5974,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7094 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4420 u93 93) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5403 u90 90) u114 114),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2674,(R Z6232 u64 64),Z2674,Z2674⟩,⟨Z3505,(R Z7448 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z586 68),(R Z4679 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1864 68),(R (R Z5534 u93 93) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2805 u114 114),Z6521,(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3737,Z7673,Z3737,Z3737⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5101 u91 91) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5726 u103 103) u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2948 57),Z6796,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4293 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z5302 u87 87) u114 114) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2413,Z6030,Z2413,Z2413⟩,⟨Z3351,Z7205,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z367 68),Z4503,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u1 Z1663 1),(R (R Z5423 u91 91) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2713 u114 114),(R Z6330 u80 80),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3568,(R (R Z7483 u80 80) u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z686 78),Z4704,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1939,(R Z5563 u93 93),Z1939,Z1939⟩,⟨(R Z2880 u64 64),Z6606,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3786,(R Z7727 u110 110),Z3786,Z3786⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5140 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2186 106),Z5792,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3013 57),(R Z6874 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4146 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4194 u87 87) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1081,Z5188,Z1081,Z1081⟩,⟨Z2237,Z5833,Z2237,Z2237⟩,⟨Z3100,(R Z6981 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4348 u91 91) u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1363 u31 31),(R (R Z5336 u90 90) u93 93),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6110 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R Z7282 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z464 u42 42),(R Z4545 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1789,(R Z5476 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6394,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3620,(R Z7551 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z4731 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1984,(R Z5658 u103 103),Z1984,Z1984⟩,⟨Z2911,(R Z6670 u64 64),Z2911,Z2911⟩,⟨Z3837,Z7824,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4234 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5218 u87 87) u91 91),Z1118,Z1118⟩,⟨(R u106 Z2284 106),Z5866,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),(R Z7035 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4402 u93 93),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1455,(R (R Z5371 u90 90) u103 103),Z1455,Z1455⟩,⟨Z2649,(R Z6174 u80 80),Z2649,Z2649⟩,⟨Z3471,(R (R Z7410 u64 64) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1836 4),(R (R Z5505 u91 91) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),Z6470,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3683,(R Z7622 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5084 u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2072,Z5699,Z2072,Z2072⟩,⟨(R u121 Z2934 121),Z6734,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3877,(R Z7842 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4259 u90 90) u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1185,(R (R Z5259 u87 87) u103 103),Z1185,Z1185⟩,⟨(R u48 Z2350 48),Z5989,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u96 Z3305 96),(R Z7127 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u4 Z335 4),Z4482,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2680,Z6270,Z2680,Z2680⟩,⟨Z3534,(R Z7463 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z619,(R Z4684 u114 114),Z619,Z619⟩,⟨(R u53 Z1885 53),(R (R Z5539 u93 93) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),Z6541,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3758,(R Z7682 u110 110),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z976 4),(R Z5107 u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2121 121),(R (R Z5731 u103 103) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),(R Z6817 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4302 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R (R Z5309 u87 87) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6050,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3357,(R Z7226 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z387,Z4507,Z387,Z387⟩,⟨(R u65 Z1698 65),(R (R Z5428 u91 91) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2717,(R Z6342 u80 80),Z2717,Z2717⟩,⟨Z3575,(R (R Z7488 u64 64) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4711,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1947,(R (R Z5573 u93 93) u114 114),Z1947,Z1947⟩,⟨Z2892,Z6622,Z2892,Z2892⟩,⟨Z3795,(R Z7753 u64 64),Z3795,Z3795⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5147 u103 103) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2198,(R Z5805 u114 114),Z2198,Z2198⟩,⟨(R u121 Z3028 121),(R Z6882 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4199 u87 87) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,(R Z5192 u127 127),Z1090,Z1090⟩,⟨Z2241,(R Z5837 u127 127),Z2241,Z2241⟩,⟨Z3104,(R Z7015 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z186 1),(R Z4363 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1396,(R (R Z5352 u90 90) u103 103),Z1396,Z1396⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R Z7291 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4550 u103 103) u127 127),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1814 u103 103),(R Z5484 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2744 117),Z6409,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3639,(R (R Z7563 u64 64) u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z845 65),(R Z5065 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1998,Z5677,Z1998,Z1998⟩,⟨(R u57 Z2918 57),(R Z6688 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3854,Z7830,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R Z4242 u87 87),Z35,Z35⟩,⟨Z1125,(R (R (R Z5224 u87 87) u93 93) u103 103),Z1125,Z1125⟩,⟨Z2302,(R Z5871 u127 127),Z2302,Z2302⟩,⟨(R Z3205 u110 110),(R Z7052 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4412 u93 93),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1473 u31 31),(R Z5387 u90 90),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2661,Z6206,Z2661,Z2661⟩,⟨Z3489,(R Z7428 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z560 4),Z4641,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1851 68),(R Z5523 u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),Z6486,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3691,(R Z7631 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z928,(R (R Z5088 u91 91) u93 93),Z928,Z928⟩,⟨(R (R Z2080 u103 103) u112 112),Z5703,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),(R Z6763 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3881,(R Z7847 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4270 u90 90) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1198,(R (R Z5266 u87 87) u103 103),Z1198,Z1198⟩,⟨Z2401,Z6006,Z2401,Z2401⟩,⟨Z3323,(R Z7151 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z345 4),(R Z4492 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u95 Z1639 95) 96),(R Z5412 u90 90),(R u96 (R u95 Z1639 95) 96),(R u96 (R u95 Z1639 95) 96)⟩,⟨Z2690,(R Z6302 u80 80),Z2690,Z2690⟩,⟨Z3545,(R (R Z7475 u80 80) u110 110),Z3545,Z3545⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4690 u114 114) u127 127),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u117 Z1907 117),(R Z5554 u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z6553 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3762,(R Z7711 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R u4 Z984 4),(R Z5113 u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2171 106),(R Z5745 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2999,(R Z6838 u64 64),Z2999,Z2999⟩,(R Z4125 u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4307 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1290,(R (R (R Z5313 u90 90) u91 91) u93 93),Z1290,Z1290⟩,⟨(R u48 Z2459 48),Z6070,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3375,(R Z7244 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4518 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,(R Z5445 u91 91),Z1724,Z1724⟩,⟨(R u53 Z2724 53),Z6350,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3582,Z7502,Z3582,Z3582⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4719 u127 127),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1957,(R Z5577 u93 93),Z1957,Z1957⟩,⟨Z2898,(R Z6638 u110 110),Z2898,Z2898⟩,⟨Z3805,(R Z7759 u110 110),Z3805,Z3805⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5166 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2209,Z5812,Z2209,Z2209⟩,⟨(R Z3073 u64 64),Z6914,(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4210 u87 87) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R Z5200 u87 87) u90 90),Z1100,Z1100⟩,⟨(R u48 Z2259 48),(R Z5857 u114 114),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7022,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4376 u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1410,(R Z5358 u90 90),Z1410,Z1410⟩,⟨Z2582,Z6142,Z2582,Z2582⟩,⟨Z3428,(R Z7331 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u15 15),Z4602,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1818,(R (R Z5495 u91 91) u114 114),Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R Z6434 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3645,Z7576,Z3645,Z3645⟩⟩,⟨⟨Z875,(R (R Z5072 u87 87) u127 127),Z875,Z875⟩,⟨(R u48 Z2032 48),Z5685,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2926 57),(R (R Z6700 u64 64) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3861,Z7834,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4249 u87 87) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R (R Z5230 u87 87) u93 93),Z1132,Z1132⟩,⟨Z2316,Z5958,Z2316,Z2316⟩,⟨(R Z3209 u110 110),Z7083,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4416 u93 93),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1509,(R Z5393 u90 90),Z1509,Z1509⟩,⟨Z2666,Z6222,Z2666,Z2666⟩,⟨Z3496,(R (R Z7433 u64 64) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z566 4),(R Z4673 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1859 68),(R Z5528 u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),Z6494,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3729,(R Z7648 u110 110),Z3729,Z3729⟩⟩,⟨⟨Z941,(R Z5094 u91 91),Z941,Z941⟩,⟨(R u57 Z2095 57),(R Z5707 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z6790 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3885,(R (R Z7851 u64 64) u110 110),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4284 u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1219 96),(R Z5289 u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2406 48),Z6020,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,(R (R Z7198 u80 80) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z352 4),Z4499,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1647 96),(R (R Z5416 u90 90) u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2700,(R Z6318 u80 80),Z2700,Z2700⟩,⟨Z3550,(R (R Z7479 u80 80) u110 110),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z632 78),Z4697,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1928,(R (R Z5558 u93 93) u127 127),Z1928,Z1928⟩,⟨(R u117 Z2833 117),Z6562,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3778,(R Z7719 u110 110),Z3778,Z3778⟩⟩,⟨⟨(R u4 Z990 4),Z5134,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2182 106),(R Z5750 u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3003 57),Z6860,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4133 u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4314 u91 91) u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1302,(R (R Z5323 u90 90) u91 91),Z1302,Z1302⟩,⟨(R u48 Z2467 48),(R Z6086 u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3382,Z7254,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4530 u103 103) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u106 Z1743 106),(R Z5451 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2728 53),Z6361,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3589,Z7520,Z3589,Z3589⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4723,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R Z1971 u110 110),(R Z5581 u93 93),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2903,(R Z6650 u64 64),Z2903,Z2903⟩,⟨Z3826,(R (R Z7765 u64 64) u110 110),Z3826,Z3826⟩⟩,⟨⟨(R u53 Z1036 53),Z5170,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2219,(R Z5816 u127 127),Z2219,Z2219⟩,⟨Z3088,(R Z6940 u80 80),Z3088,Z3088⟩,Z4181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4187 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1059 117),Z5183,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2233,Z5828,Z2233,Z2233⟩,⟨Z3097,Z6968,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z173 68),(R Z4336 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1312,(R (R Z5331 u90 90) u93 93),Z1312,Z1312⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6100 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3390,(R Z7277 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z436,(R Z4540 u103 103),Z436,Z436⟩,⟨Z1776,(R (R Z5462 u91 91) u103 103),Z1776,Z1776⟩,⟨(R u117 Z2737 117),Z6378,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3596,Z7528,Z3596,Z3596⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4728 u127 127),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1976 u110 110),(R (R Z5586 u93 93) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2908,Z6662,Z2908,Z2908⟩,⟨Z3832,(R Z7819 u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4224 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,(R (R (R Z5207 u87 87) u90 90) u127 127),Z1115,Z1115⟩,⟨Z2276,Z5863,Z2276,Z2276⟩,⟨Z3175,(R Z7031 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4397 u93 93) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1438 96),(R (R Z5365 u90 90) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2635,Z6162,Z2635,Z2635⟩,⟨Z3446,(R Z7391 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R Z543 u91 91),Z4616,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5501 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z6453,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3675,Z7618,Z3675,Z3675⟩⟩,⟨⟨Z890,(R Z5079 u90 90),Z890,Z890⟩,⟨Z2046,(R Z5696 u114 114),Z2046,Z2046⟩,⟨(R u121 Z2931 121),(R Z6716 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3874,(R (R Z7839 u64 64) u110 110),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4256 u90 90) u91 91),Z88,Z88⟩,⟨(R Z1155 u31 31),(R Z5253 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2344 u110 110),Z5978,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3237 u31 31),(R Z7106 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4470 u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1541 96),(R (R Z5404 u90 90) u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2675,(R Z6234 u80 80),Z2675,Z2675⟩,⟨Z3527,(R (R Z7449 u80 80) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z587 68),(R Z4680 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1871,(R (R (R Z5536 u93 93) u103 103) u114 114),Z1871,Z1871⟩,⟨Z2806,Z6526,Z2806,Z2806⟩,⟨Z3738,(R Z7674 u110 110),Z3738,Z3738⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5103 u93 93),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5728 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2950 57),Z6800,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4294 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1228 96),(R Z5305 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2415,Z6034,Z2415,Z2415⟩,⟨Z3352,Z7212,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z372 68),Z4504,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u1 Z1677 1),(R (R (R Z5425 u91 91) u93 93) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2714 u114 114),(R (R Z6334 u80 80) u110 110),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3570,(R (R Z7484 u80 80) u110 110),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z695 78),(R Z4705 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1940,(R Z5564 u93 93),Z1940,Z1940⟩,⟨(R Z2881 u64 64),Z6610,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3787,(R (R Z7729 u64 64) u110 110),Z3787,Z3787⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5142 u103 103) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5794,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3014 57),Z6875,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4196 u87 87) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1084,(R Z5189 u127 127),Z1084,Z1084⟩,⟨Z2238,(R Z5834 u127 127),Z2238,Z2238⟩,⟨Z3101,(R Z6991 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z180 1),(R Z4352 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1364 u31 31),(R (R Z5337 u90 90) u93 93),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6114,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R Z7286 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4546 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1799,(R Z5478 u91 91),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z6398 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3632,(R Z7553 u110 110),Z3632,Z3632⟩⟩,⟨⟨Z833,(R Z4732 u127 127),Z833,Z833⟩,⟨Z1986,(R Z5661 u103 103),Z1986,Z1986⟩,⟨(R u57 Z2914 57),(R Z6672 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3839,(R Z7826 u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z5220 u87 87) u91 91),Z1119,Z1119⟩,⟨(R Z2293 u112 112),(R Z5868 u127 127),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3181 u64 64),(R Z7036 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4406 u93 93),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1469 u31 31),(R (R (R Z5372 u90 90) u103 103) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2658,Z6190,Z2658,Z2658⟩,⟨Z3472,(R Z7417 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z554 4),Z4636,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1837 4),(R Z5506 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z6474,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3684,(R Z7626 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5085 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5700,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2935 121),Z6736,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3878,(R Z7843 u110 110),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4260 u90 90) u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R (R Z5260 u87 87) u103 103),Z1186,Z1186⟩,⟨(R u48 Z2351 48),Z5990,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u96 Z3308 96),Z7134,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u4 Z339 4),Z4484,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5408 u90 90),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2681,(R Z6278 u110 110),Z2681,Z2681⟩,⟨Z3538,(R (R Z7467 u64 64) u80 80),Z3538,Z3538⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4685 u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u53 Z1888 53),(R (R Z5540 u93 93) u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),Z6545,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3759,(R (R Z7684 u64 64) u110 110),Z3759,Z3759⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5109 u93 93) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2126 121),(R (R Z5741 u103 103) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2973 121),(R Z6825 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3962⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4303 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1248 57),(R Z5310 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2455 48),Z6054,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3359,Z7235,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R (R Z5429 u91 91) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2718 u114 114),(R (R Z6345 u64 64) u80 80),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3577,Z7494,Z3577,Z3577⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4714,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1948,(R (R Z5574 u93 93) u114 114),Z1948,Z1948⟩,⟨Z2893,(R Z6626 u64 64),Z2893,Z2893⟩,⟨Z3799,Z7754,Z3799,Z3799⟩⟩,⟨⟨(R u68 Z1015 68),Z5157,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2202,Z5807,Z2202,Z2202⟩,⟨(R u121 Z3039 121),(R Z6883 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4200 u87 87) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R (R Z5193 u87 87) u90 90) u91 91),Z1093,Z1093⟩,⟨Z2242,(R Z5853 u114 114),Z2242,Z2242⟩,⟨Z3105,(R Z7018 u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z187 1),(R Z4364 u91 91),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1398,(R Z5354 u90 90),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6129,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,(R Z7292 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4552 u103 103) u127 127),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1815,(R Z5486 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2745 117),Z6418,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3641,(R Z7565 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R Z5069 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2001,Z5678,Z2001,Z2001⟩,⟨(R u57 Z2920 57),(R Z6690 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3858,(R Z7831 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4244 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,(R (R Z5226 u87 87) u93 93),Z1126,Z1126⟩,⟨Z2304,(R Z5872 u127 127),Z2304,Z2304⟩,⟨Z3206,(R Z7071 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z263 78),(R Z4413 u93 93),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1500,(R Z5388 u90 90),Z1500,Z1500⟩,⟨Z2662,Z6210,Z2662,Z2662⟩,⟨Z3491,(R Z7429 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z561 4),Z4644,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1853 68),(R Z5524 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z6490 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3719,(R Z7632 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z935,(R Z5090 u91 91),Z935,Z935⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5704 u127 127),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),(R Z6778 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3882,(R Z7848 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4272 u90 90) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5267 u87 87) u103 103) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2402 48),Z6010,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7167 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z346 4),Z4493,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u95 Z1641 95) 96),(R Z5413 u90 90),(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨Z2691,(R Z6306 u80 80),Z2691,Z2691⟩,⟨Z3546,(R Z7476 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4692 u114 114) u127 127),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u117 Z1914 117),(R Z5555 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z6554 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3763,Z7715,Z3763,Z3763⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5114 u93 93) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2176 106),(R Z5747 u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),Z6842,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4126 u90 90)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4308 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1294,(R (R Z5315 u90 90) u91 91),Z1294,Z1294⟩,⟨(R u48 Z2461 48),Z6074,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3376,Z7245,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z401 1),(R Z4520 u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1734 u42 42),(R Z5446 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),Z6351,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3583,Z7509,Z3583,Z3583⟩⟩,⟨⟨(R u79 Z744 79),(R Z4720 u127 127),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1962,(R Z5578 u93 93),Z1962,Z1962⟩,⟨Z2900,Z6642,Z2900,Z2900⟩,⟨Z3806,Z7760,Z3806,Z3806⟩⟩,⟨⟨(R u53 Z1030 53),Z5167,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2210,(R Z5813 u127 127),Z2210,Z2210⟩,⟨(R Z3074 u64 64),(R Z6916 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4212 u87 87) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R (R Z5202 u87 87) u90 90) u114 114),Z1101,Z1101⟩,⟨(R u48 Z2261 48),(R Z5858 u114 114),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7023 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4378 u93 93) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1415 u32 32),(R Z5359 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2585,Z6146,Z2585,Z2585⟩,⟨Z3430,(R Z7342 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z517,Z4604,Z517,Z517⟩,⟨(R u4 Z1822 4),(R (R Z5496 u91 91) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z6442,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3647,Z7586,Z3647,Z3647⟩⟩,⟨⟨Z882,(R (R Z5073 u90 90) u91 91),Z882,Z882⟩,⟨Z2033,(R Z5686 u127 127),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z6702,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3862,Z7835,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4250 u87 87) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R Z5231 u87 87) u93 93),Z1135,Z1135⟩,⟨Z2318,Z5962,Z2318,Z2318⟩,⟨(R Z3232 u64 64),Z7087,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z277,(R (R Z4417 u93 93) u127 127),Z277,Z277⟩,⟨Z1518,(R Z5394 u90 90),Z1518,Z1518⟩,⟨Z2667,Z6224,Z2667,Z2667⟩,⟨Z3498,(R Z7438 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z574 68),(R Z4674 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1860 68),(R Z5529 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6502,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3732,Z7649,Z3732,Z3732⟩⟩,⟨⟨Z942,(R (R Z5096 u91 91) u114 114),Z942,Z942⟩,⟨(R u57 Z2099 57),(R Z5717 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2945 121),(R (R Z6792 u64 64) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4290 u90 90) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1221,(R Z5290 u87 87),Z1221,Z1221⟩,⟨(R u48 Z2407 48),Z6022,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R (R Z7201 u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z353 4),Z4500,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1650 96),(R (R Z5417 u90 90) u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2701,(R Z6322 u80 80),Z2701,Z2701⟩,⟨Z3563,(R Z7480 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z634 78),Z4700,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1931,(R (R Z5560 u93 93) u114 114),Z1931,Z1931⟩,⟨(R (R (R Z2857 u87 87) u103 103) u127 127),(R Z6565 u64 64),(R (R (R Z2857 u87 87) u103 103) u127 127),(R (R (R Z2857 u87 87) u103 103) u127 127)⟩,⟨Z3780,(R Z7722 u64 64),Z3780,Z3780⟩⟩,⟨⟨(R u68 Z999 68),Z5135,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5751 u103 103) u127 127),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z3010 57),(R Z6868 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4134 u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4316 u91 91) u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1303,(R (R Z5325 u90 90) u91 91),Z1303,Z1303⟩,⟨(R u48 Z2469 48),Z6094,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3384,(R Z7256 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4532 u103 103) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1761 u114 114),(R Z5452 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2729 53),Z6362,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3591,(R Z7521 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4724,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R Z1972 u110 110),(R Z5582 u93 93),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2904,(R Z6652 u64 64),Z2904,Z2904⟩,⟨Z3827,(R Z7767 u64 64),Z3827,Z3827⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5171 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2220,(R Z5824 u114 114),Z2220,Z2220⟩,⟨Z3090,(R Z6941 u80 80),Z3090,Z3090⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4188 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,Z5185,Z1076,Z1076⟩,⟨Z2235,Z5830,Z2235,Z2235⟩,⟨Z3098,(R Z6970 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z174 68),(R Z4340 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1313,(R (R Z5332 u90 90) u93 93),Z1313,Z1313⟩,⟨(R (R u48 Z2479 48) u64 64),Z6102,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3412,(R Z7279 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z440,(R Z4542 u103 103),Z440,Z440⟩,⟨Z1782,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6382,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3601,(R Z7530 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4729 u127 127),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1981,(R Z5655 u103 103),Z1981,Z1981⟩,⟨Z2909,Z6666,Z2909,Z2909⟩,⟨Z3833,Z7820,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4230 u87 87) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1116,Z1116⟩,⟨Z2278,Z5864,Z2278,Z2278⟩,⟨Z3177,(R (R Z7033 u64 64) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z225,(R (R Z4398 u93 93) u114 114),Z225,Z225⟩,⟨(R u96 Z1439 96),(R (R Z5369 u90 90) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2639,(R Z6166 u64 64),Z2639,Z2639⟩,⟨Z3469,(R Z7398 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z546,(R Z4618 u127 127),Z546,Z546⟩,⟨(R u4 Z1833 4),(R Z5503 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),Z6454,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3677,(R Z7619 u110 110),Z3677,Z3677⟩⟩,⟨⟨Z891,(R Z5080 u90 90),Z891,Z891⟩,⟨Z2053,(R (R Z5697 u114 114) u127 127),Z2053,Z2053⟩,⟨(R u121 Z2932 121),Z6719,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3875,Z7840,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4257 u90 90) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,(R Z5256 u87 87),Z1182,Z1182⟩,⟨(R Z2346 u110 110),Z5982,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3301,(R Z7117 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4472 u103 103),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5405 u90 90) u114 114),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2677,Z6253,Z2677,Z2677⟩,⟨Z3530,(R Z7450 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z592 68),(R Z4682 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u53 Z1874 53),(R (R Z5537 u93 93) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z6532 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3739,(R Z7678 u110 110),Z3739,Z3739⟩⟩,⟨⟨Z970,(R (R Z5104 u93 93) u103 103),Z970,Z970⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5729 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z6803,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z3930 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4296 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1231 u87 87),(R (R Z5306 u87 87) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2418,(R Z6042 u80 80),Z2418,Z2418⟩,⟨Z3353,(R Z7214 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z373 68),Z4505,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1689 65),(R (R Z5426 u91 91) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u114 114),(R Z6338 u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3572,(R (R (R Z7485 u64 64) u80 80) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4708 u127 127),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1942,(R (R Z5565 u93 93) u127 127),Z1942,Z1942⟩,⟨(R Z2883 u64 64),(R Z6614 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3789,(R Z7731 u64 64),Z3789,Z3789⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5145 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5795 u127 127),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z3015 57),(R Z6877 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4165 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4197 u87 87) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,Z5190,Z1087,Z1087⟩,⟨Z2239,Z5835,Z2239,Z2239⟩,⟨Z3102,(R Z6997 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z181 1),(R Z4360 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1367 u31 31),(R (R Z5338 u90 90) u93 93),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6118,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,(R (R Z7289 u64 64) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z467 78),(R Z4547 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1805,(R Z5479 u91 91),Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R Z6400 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3633,(R Z7556 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5057 u87 87) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1990,(R (R Z5662 u103 103) u127 127),Z1990,Z1990⟩,⟨(R u57 Z2916 57),(R Z6674 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3840,(R Z7827 u110 110),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4238 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R (R (R Z5221 u87 87) u91 91) u127 127),Z1123,Z1123⟩,⟨Z2295,Z5869,Z2295,Z2295⟩,⟨(R Z3182 u64 64),(R Z7038 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4408 u93 93),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1471 u31 31),(R Z5382 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2659,Z6193,Z2659,Z2659⟩,⟨Z3486,(R Z7418 u80 80),Z3486,Z3486⟩⟩,⟨⟨(R u4 Z555 4),Z4638,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1838 4),(R (R Z5508 u91 91) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R Z6478 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3686,(R Z7627 u110 110),Z3686,Z3686⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5086 u90 90),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5701 u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2936 121),(R Z6747 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3879,(R Z7844 u110 110),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4266 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1189,(R (R Z5264 u87 87) u103 103),Z1189,Z1189⟩,⟨Z2356,Z5998,Z2356,Z2356⟩,⟨(R (R Z3311 u112 112) u127 127),Z7135,(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4490 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u95 Z1636 95) 96),(R Z5410 u90 90),(R u96 (R u95 Z1636 95) 96),(R u96 (R u95 Z1636 95) 96)⟩,⟨Z2683,(R Z6294 u80 80),Z2683,Z2683⟩,⟨Z3540,(R (R Z7473 u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4686 u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u53 Z1891 53),(R (R (R Z5541 u93 93) u103 103) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z6546,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3760,(R Z7686 u64 64),Z3760,Z3760⟩⟩,⟨⟨(R u4 Z980 4),(R Z5111 u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2164 106),(R (R (R Z5742 u103 103) u114 114) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6826,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4305 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1254 57),(R (R Z5311 u87 87) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2456 48),Z6058,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,(R Z7237 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R (R Z6346 u64 64) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3579,(R Z7500 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4716,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1950,(R (R Z5575 u93 93) u114 114),Z1950,Z1950⟩,⟨Z2895,Z6630,Z2895,Z2895⟩,⟨Z3801,(R Z7755 u110 110),Z3801,Z3801⟩⟩,⟨⟨(R u68 Z1016 68),Z5163,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2204,Z5809,Z2204,Z2204⟩,⟨Z3052,(R Z6900 u64 64),Z3052,Z3052⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4206 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1094,(R (R (R Z5194 u87 87) u90 90) u93 93),Z1094,Z1094⟩,⟨(R u48 Z2248 48),(R Z5854 u114 114),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7019,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4368 u91 91) u127 127),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1403,(R Z5355 u90 90),Z1403,Z1403⟩,⟨Z2576,Z6130,Z2576,Z2576⟩,⟨Z3425,(R (R Z7306 u64 64) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z493,Z4590,Z493,Z493⟩,⟨(R Z1816 u103 103),(R (R Z5487 u91 91) u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2747 117),Z6422,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3642,(R Z7566 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R Z5070 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R Z5679 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z6694 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3859,(R Z7832 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4246 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,(R (R Z5227 u87 87) u93 93),Z1127,Z1127⟩,⟨Z2308,Z5914,Z2308,Z2308⟩,⟨(R Z3207 u110 110),(R (R Z7081 u64 64) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4414 u93 93),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1505,(R (R Z5389 u90 90) u127 127),Z1505,Z1505⟩,⟨Z2663,Z6214,Z2663,Z2663⟩,⟨Z3493,(R (R Z7430 u80 80) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z563 4),(R Z4646 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1854 68),(R (R Z5526 u93 93) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),(R Z6492 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3722,Z7641,Z3722,Z3722⟩⟩,⟨⟨Z938,(R (R Z5091 u91 91) u103 103),Z938,Z938⟩,⟨(R Z2082 u112 112),Z5705,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2942 121),(R Z6781 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3883,(R Z7849 u110 110),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4281 u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1207 u32 32),(R Z5277 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2403 48),(R Z6014 u110 110),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7187 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z347 4),Z4494,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1643 96),(R (R Z5414 u90 90) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2692,(R Z6309 u80 80),Z2692,Z2692⟩,⟨Z3547,(R Z7477 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4693,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u117 Z1917 117),(R Z5556 u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z6557,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3775,(R Z7717 u64 64),Z3775,Z3775⟩⟩,⟨⟨(R u4 Z987 4),Z5130,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2177 106),(R Z5748 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3001 57),Z6845,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4127 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4310 u90 90) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1299,(R (R Z5319 u90 90) u91 91),Z1299,Z1299⟩,⟨(R u48 Z2463 48),Z6078,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3378,(R Z7247 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R Z4522 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1736 u42 42),(R (R Z5448 u91 91) u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2726 53),Z6354,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3585,Z7510,Z3585,Z3585⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4721,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1963,(R Z5579 u93 93),Z1963,Z1963⟩,⟨Z2901,Z6646,Z2901,Z2901⟩,⟨Z3808,(R Z7762 u64 64),Z3808,Z3808⟩⟩,⟨⟨(R u53 Z1032 53),Z5168,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R Z3075 u64 64),(R Z6931 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4218 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R (R Z5204 u87 87) u90 90),Z1103,Z1103⟩,⟨(R Z2266 u42 42),(R (R Z5859 u114 114) u127 127),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4380 u93 93) u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1418,(R Z5360 u90 90),Z1418,Z1418⟩,⟨Z2613,(R Z6154 u110 110),Z2613,Z2613⟩,⟨Z3441,(R Z7352 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R Z518 u15 15),Z4606,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u4 Z1825 4),(R (R Z5497 u91 91) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z6446 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3649,(R Z7593 u110 110),Z3649,Z3649⟩⟩,⟨⟨Z885,(R (R Z5074 u90 90) u93 93),Z885,Z885⟩,⟨(R u48 Z2038 48),(R Z5693 u114 114),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2928 57),(R Z6706 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3866,(R Z7836 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4251 u87 87) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,(R (R Z5232 u87 87) u93 93),Z1141,Z1141⟩,⟨Z2319,Z5966,Z2319,Z2319⟩,⟨(R (R Z3233 u31 31) u64 64),Z7089,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z281,(R (R Z4418 u93 93) u127 127),Z281,Z281⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5395 u90 90),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2668,Z6226,Z2668,Z2668⟩,⟨Z3501,(R (R Z7443 u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z580 68),(R Z4676 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1862 68),(R Z5530 u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z6510,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3733,(R Z7651 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5098 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u57 Z2100 57),(R Z5723 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2946,Z6793,Z2946,Z2946⟩,(R Z3907 u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4291 u90 90) u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1222 96),(R (R Z5291 u87 87) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2409 48),(R Z6026 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,Z7202,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z361 68),Z4501,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R (R Z5419 u91 91) u93 93),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2709,(R Z6325 u80 80),Z2709,Z2709⟩,⟨Z3564,(R Z7481 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z683 78),Z4701,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1935,(R Z5561 u93 93),Z1935,Z1935⟩,⟨Z2859,(R Z6568 u64 64),Z2859,Z2859⟩,⟨Z3783,(R Z7723 u110 110),Z3783,Z3783⟩⟩,⟨⟨(R u68 Z1002 68),Z5136,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z5752 u103 103) u127 127),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z3011 57),Z6871,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4322 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1305,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1305,Z1305⟩,⟨(R u48 Z2472 48),(R Z6097 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3385,Z7269,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R Z4533 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1765,(R (R Z5456 u91 91) u103 103),Z1765,Z1765⟩,⟨(R u53 Z2731 53),Z6364,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3593,Z7523,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z749 79),(R Z4725 u127 127),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1973,(R (R Z5583 u93 93) u127 127),Z1973,Z1973⟩,⟨Z2905,Z6654,Z2905,Z2905⟩,⟨Z3828,(R Z7768 u64 64),Z3828,Z3828⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5180 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2222,(R Z5825 u114 114),Z2222,Z2222⟩,⟨Z3094,(R (R Z6945 u64 64) u80 80),Z3094,Z3094⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4190 u87 87) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,Z5187,Z1079,Z1079⟩,⟨Z2236,Z5832,Z2236,Z2236⟩,⟨Z3099,Z6979,Z3099,Z3099⟩⟩,⟨⟨Z175,(R (R Z4346 u91 91) u114 114),Z175,Z175⟩,⟨Z1349,(R (R (R Z5334 u90 90) u93 93) u114 114),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,Z7280,Z3413,Z3413⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4544 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1787,(R Z5473 u91 91),Z1787,Z1787⟩,⟨(R u117 Z2739 117),(R Z6386 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3613,(R Z7545 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z4730 u127 127),Z811,Z811⟩,⟨Z1982,(R (R Z5657 u103 103) u114 114),Z1982,Z1982⟩,⟨Z2910,(R Z6669 u64 64),Z2910,Z2910⟩,⟨Z3835,(R Z7822 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4233 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,(R (R Z5214 u87 87) u91 91),Z1117,Z1117⟩,⟨(R u106 Z2282 106),(R Z5865 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z7034,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z228,(R (R Z4400 u93 93) u114 114),Z228,Z228⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5370 u90 90) u103 103),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2645,(R Z6168 u64 64),Z2645,Z2645⟩,⟨Z3470,(R Z7399 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z548 4),(R Z4620 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1834 4),(R Z5504 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z6456,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3682,Z7620,Z3682,Z3682⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5082 u90 90) u114 114),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨(R u121 Z2933 121),(R Z6730 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3876,(R Z7841 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4258 u90 90) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1183,(R (R Z5257 u87 87) u127 127),Z1183,Z1183⟩,⟨Z2347,Z5986,Z2347,Z2347⟩,⟨(R u96 Z3303 96),Z7126,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨(R u78 Z1546 78),(R (R Z5406 u90 90) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2679,Z6262,Z2679,Z2679⟩,⟨Z3531,(R (R Z7452 u64 64) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z599,(R Z4683 u114 114),Z599,Z599⟩,⟨(R u53 Z1879 53),(R (R Z5538 u93 93) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),Z6537,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3756,Z7679,Z3756,Z3756⟩⟩,⟨⟨(R u4 Z973 4),(R Z5106 u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5730 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2953 57),(R Z6805 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z3950 u114 114)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4298 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1239 57),(R Z5308 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u79 Z2440 79),Z6046,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3355,Z7224,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z379 68),Z4506,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1692 65),(R (R Z5427 u91 91) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u114 114),(R Z6340 u80 80),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3574,(R (R Z7487 u64 64) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4709,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1945,(R (R Z5572 u93 93) u114 114),Z1945,Z1945⟩,⟨Z2891,Z6618,Z2891,Z2891⟩,⟨Z3794,(R Z7747 u64 64),Z3794,Z3794⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5146 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R Z5802 u114 114),Z2189,Z2189⟩,⟨(R u121 Z3027 121),(R Z6878 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4198 u87 87) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R Z5191 u127 127),Z1088,Z1088⟩,⟨Z2240,(R Z5836 u127 127),Z2240,Z2240⟩,⟨Z3103,(R Z7000 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u1 Z182 1),(R Z4362 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1394,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,Z7290,Z3420,Z3420⟩⟩,⟨⟨(R u106 Z470 106),(R Z4548 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1813 u103 103),(R (R Z5482 u91 91) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2743 117),Z6402,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3635,(R Z7561 u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5059 u87 87) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1995,(R Z5674 u114 114),Z1995,Z1995⟩,⟨(R u57 Z2917 57),Z6682,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3841,(R (R Z7829 u64 64) u110 110),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R (R Z5223 u87 87) u93 93),Z1124,Z1124⟩,⟨Z2299,(R Z5870 u127 127),Z2299,Z2299⟩,⟨Z3183,Z7042,Z3183,Z3183⟩⟩,⟨⟨(R Z254 u14 14),(R Z4410 u93 93),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1472,(R Z5386 u90 90),Z1472,Z1472⟩,⟨Z2660,Z6202,Z2660,Z2660⟩,⟨Z3488,(R (R Z7422 u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z557 4),Z4640,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1848 68),(R (R Z5521 u93 93) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),Z6484,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3689,(R (R Z7629 u64 64) u110 110),Z3689,Z3689⟩⟩,⟨⟨Z917,(R (R Z5087 u90 90) u127 127),Z917,Z917⟩,⟨(R Z2079 u103 103),Z5702,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2937 121),Z6761,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3880,(R (R Z7845 u64 64) u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4268 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1192,(R (R Z5265 u87 87) u103 103),Z1192,Z1192⟩,⟨(R u48 Z2362 48),Z6002,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R Z7136 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z341 4),(R Z4491 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z5411 u90 90) u127 127),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2684,(R Z6298 u80 80),Z2684,Z2684⟩,⟨Z3543,(R Z7474 u80 80),Z3543,Z3543⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4688 u114 114),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u117 Z1905 117),(R Z5551 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),Z6549,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3761,Z7695,Z3761,Z3761⟩⟩,⟨⟨(R u4 Z982 4),(R Z5112 u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2166 106),(R Z5743 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6828 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4306 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5312 u87 87) u127 127),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u48 Z2458 48),Z6061,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3373,Z7238,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z395 1),(R Z4512 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1712,(R (R Z5443 u91 91) u103 103),Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R (R Z6348 u64 64) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3581,Z7501,Z3581,Z3581⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4718 u127 127),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1954,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1954,Z1954⟩,⟨Z2897,Z6634,Z2897,Z2897⟩,⟨Z3803,(R Z7758 u64 64),Z3803,Z3803⟩⟩,⟨⟨Z1023,(R Z5164 u127 127),Z1023,Z1023⟩,⟨Z2207,Z5811,Z2207,Z2207⟩,⟨Z3072,(R Z6913 u110 110),Z3072,Z3072⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4208 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R (R Z5196 u87 87) u90 90),Z1098,Z1098⟩,⟨(R u48 Z2249 48),(R Z5855 u114 114),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4374 u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1404,(R (R Z5357 u90 90) u114 114),Z1404,Z1404⟩,⟨Z2581,Z6138,Z2581,Z2581⟩,⟨Z3427,(R Z7319 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u15 15),Z4592,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1817 u103 103),(R (R Z5494 u91 91) u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2748 117),Z6426,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3644,Z7567,Z3644,Z3644⟩⟩,⟨⟨Z864,(R Z5071 u87 87),Z864,Z864⟩,⟨Z2031,Z5684,Z2031,Z2031⟩,⟨(R u57 Z2922 57),(R (R Z6698 u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3860,(R Z7833 u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4248 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R (R (R Z5229 u87 87) u93 93) u114 114),Z1128,Z1128⟩,⟨Z2313,Z5954,Z2313,Z2313⟩,⟨(R Z3208 u110 110),Z7082,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4415 u93 93),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1507,(R (R Z5391 u90 90) u114 114),Z1507,Z1507⟩,⟨Z2665,(R Z6218 u110 110),Z2665,Z2665⟩,⟨Z3495,(R Z7431 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z564 4),(R Z4648 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1857 68),(R Z5527 u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),Z6493,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3727,(R Z7642 u64 64),Z3727,Z3727⟩⟩,⟨⟨Z940,(R Z5093 u91 91),Z940,Z940⟩,⟨Z2083,(R Z5706 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R (R Z6789 u80 80) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3884,(R (R Z7850 u64 64) u110 110),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4282 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1208 u32 32),(R Z5283 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2404 48),Z6018,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7191 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z351 4),Z4496,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1645 96),(R Z5415 u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2697,(R Z6310 u80 80),Z2697,Z2697⟩,⟨Z3548,(R (R Z7478 u64 64) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4695,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1924,(R Z5557 u93 93),Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z6561,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3776,Z7718,Z3776,Z3776⟩⟩,⟨⟨(R u4 Z989 4),(R Z5132 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2178 106),(R (R Z5749 u103 103) u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3002 57),(R Z6847 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4132 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4312 u90 90) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1300,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1300,Z1300⟩,⟨(R u48 Z2465 48),Z6082,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3380,(R Z7253 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1738 u42 42),(R Z5450 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2727 53),Z6358,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3586,(R Z7511 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z746 79),Z4722,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1969,(R (R Z5580 u93 93) u127 127),Z1969,Z1969⟩,⟨Z2902,(R Z6649 u64 64),Z2902,Z2902⟩,⟨Z3823,(R Z7763 u110 110),Z3823,Z3823⟩⟩,⟨⟨(R u53 Z1033 53),Z5169,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2215,(R Z5815 u127 127),Z2215,Z2215⟩,⟨Z3084,(R Z6934 u80 80),Z3084,Z3084⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4220 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R (R Z5205 u87 87) u90 90),Z1113,Z1113⟩,⟨(R u106 Z2270 106),(R Z5860 u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7028,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4388 u93 93),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1419 u32 32),(R Z5361 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2623,Z6158,Z2623,Z2623⟩,⟨Z3443,(R Z7358 u110 110),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z526 79),Z4608,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u4 Z1827 4),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z6448 u64 64),Z2753,Z2753⟩,⟨Z3651,(R Z7611 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z887,(R Z5076 u90 90),Z887,Z887⟩,⟨(R u48 Z2039 48),(R Z5694 u114 114),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2929 57),(R Z6708 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3868,(R Z7837 u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4252 u87 87) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z5233 u87 87) u93 93),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2321,(R Z5970 u80 80),Z2321,Z2321⟩,⟨(R (R Z3234 u31 31) u64 64),Z7093,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4419 u93 93) u127 127),Z291,Z291⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5396 u90 90) u127 127),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2671,(R Z6230 u64 64),Z2671,Z2671⟩,⟨Z3503,(R Z7447 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z581 68),(R Z4678 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1863 68),(R (R Z5531 u93 93) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z6518 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3735,(R Z7666 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R Z966 u87 87),(R Z5100 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 Z2102 57),(R (R Z5724 u103 103) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4292 u90 90) u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1223 96),(R (R Z5301 u87 87) u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2412,(R Z6028 u64 64),Z2412,Z2412⟩,⟨Z3341,Z7204,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z366 68),Z4502,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1659,(R (R (R Z5420 u91 91) u93 93) u103 103),Z1659,Z1659⟩,⟨Z2710,(R Z6326 u80 80),Z2710,Z2710⟩,⟨Z3566,(R (R Z7482 u64 64) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z684 78),Z4702,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1937,(R Z5562 u93 93),Z1937,Z1937⟩,⟨Z2878,Z6602,Z2878,Z2878⟩,⟨Z3784,(R Z7726 u64 64),Z3784,Z3784⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5137 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5790 u114 114),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z3012 57),(R Z6873 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4143⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4324 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1310,(R (R Z5328 u90 90) u93 93),Z1310,Z1310⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6098 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3386,(R Z7271 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R Z4536 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1771,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1771,Z1771⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3594,Z7525,Z3594,Z3594⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4726 u127 127),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R Z1974 u110 110),(R Z5584 u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2906,(R Z6657 u110 110),Z2906,Z2906⟩,⟨Z3829,Z7805,Z3829,Z3829⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5181 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2224,(R Z5826 u114 114),Z2224,Z2224⟩,⟨Z3095,Z6946,Z3095,Z3095⟩,(R Z4185 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26238 ok26238)
