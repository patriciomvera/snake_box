import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s14742 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1153011674090078222) (lf 548871) (lf 548871)) (lf 15637815465) (lf 53332690034775) (lf 819750798618968110)) (node (node (lf 1155085) (lf 6493992588950267789338) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 811051) (lf 1144037459580928096)) (node (lf 5973155865) (lf 105015642808479) (lf 141304358756543) (lf 14362001460)) (node (lf 122606218076311) (lf 1071978770662473870) (lf 3211591) (lf 119855089664084))) (node (node (node (lf 1597603) (lf 693636807732150292) (lf 1597603) (lf 1597603)) (lf 90673421238059478307651620) (lf 140202833862871) (lf 12483338298)) (node (node (lf 1140973581) (lf 1153025968949411872) (lf 1140973581) (lf 1140973581)) (lf 104465954168998) (lf 8389501005) (lf 1008893184392724510)) (node (lf 14698143899) (lf 109964384813188) (lf 3211535) (lf 123157516910646)) (node (lf 10625756950164884619280) (lf 1761367) (lf 3514795) (lf 738667307118788620))) (node (node (node (lf 1368199) (lf 140750105313300) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 53332690018337) (lf 1106044)) (node (node (lf 1543675923) (lf 1153024869840420902) (lf 1543675923) (lf 1543675923)) (lf 105016045559963) (lf 1974385) (lf 119858310889516)) (node (lf 18144022454295) (lf 1646791) (lf 3162395) (lf 15033172052)) (node (lf 92370051022980) (lf 53332287348809) (lf 3252619) (lf 8191201122429109239820))) (node (node (node (lf 1253521) (lf 1153012774138593302) (lf 1253521) (lf 1253521)) (lf 8781505959233624260750) (lf 57731273252903) (lf 139646903238740)) (node (node (lf 118209782145171) (lf 1153043562209460272) (lf 118209782145171) (lf 118209782145171)) (lf 34638576148527) (lf 1908953) (lf 11677630510)) (node (lf 34636696838159) (lf 42336231399437) (lf 3260721) (lf 126458870415456)) (node (lf 2751782949) (lf 122060489179290) (lf 8926167047) (lf 7010438366023221690382)))) (node (node (node (node (lf 548899) (lf 6936768483318561112078) (lf 548899) (lf 548899)) (lf 3959791659) (lf 53332690001951) (lf 963865986829303854)) (node (node (lf 13758734477) (lf 7010555466210603302938) (lf 13758734477) (lf 13758734477)) (lf 33538661720085) (lf 1941707) (lf 10603626526)) (node (lf 12416458905) (lf 1144019321196298398) (lf 140754602934462) (lf 17046683700)) (node (lf 105014031999119) (lf 1679505) (lf 3178841) (lf 9371927891819419615318))) (node (node (node (lf 172037) (lf 720660604922314772) (lf 172037) (lf 172037)) (lf 103915460059301) (lf 140202699612375) (lf 13691297868)) (node (node (lf 3288473613) (lf 7010555471708161441828) (lf 3288473613) (lf 3288473613)) (lf 1405154423445192728) (lf 1957999) (lf 9371909846634584522782)) (node (lf 120409073901723) (lf 12027736550504451858438) (lf 3178773) (lf 117660227125306)) (node (lf 15100813471) (lf 52232641372183) (lf 3457381) (lf 1153009474932572172))) (node (node (node (lf 204817) (lf 7010456384819777716246) (lf 204817) (lf 204817)) (lf 34637770711055) (lf 15101321377) (lf 1008918475643289676)) (node (node (lf 46732801155093) (lf 7969822198936891752496) (lf 46732801155093) (lf 46732801155093)) (lf 104466222637210) (lf 16175194289) (lf 139649520484396)) (node (lf 18144022421519) (lf 14564270277) (lf 3178785) (lf 17046683732)) (node (lf 88858040197222780681601030) (lf 12691792317210438467608) (lf 3375485) (lf 1153043559793541132))) (node (node (node (lf 1646745) (lf 7969786155846221561878) (lf 1646745) (lf 1646745)) (lf 62125695672337) (lf 130857454854310) (lf 117656670470230)) (node (node (lf 7896026202252887867526) (lf 1153025970828460092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 69823216705583) (lf 140753059381432) (lf 11677958190)) (node (lf 88521357615255) (lf 13758931085) (lf 3277113) (lf 15436054630)) (node (lf 3288670245) (lf 6510305357) (lf 981871586225405959) (lf 1153003977508569102)))) (node (node (node (node (lf 1597573) (lf 1153022669206519822) (lf 1597573) (lf 1597573)) (lf 12550791339) (lf 69825364451359) (lf 1089588)) (node (node (lf 9961376916589078724614) (lf 1153024869035114522) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 34638441930791) (lf 1663147) (lf 119857371365406)) (node (lf 50031738740763) (lf 13356277955) (lf 141304291786976) (lf 1008926169741606964)) (node (lf 8191075032088930599054) (lf 5839167571) (lf 3293529) (lf 8855446081551400173658))) (node (node (node (lf 1351813) (lf 792724797103849492) (lf 1351813) (lf 1351813)) (lf 130304007577741) (lf 140202699612319) (lf 14362386518)) (node (node (lf 11879456911) (lf 7010609514903689986084) (lf 11879456911) (lf 11879456911)) (lf 101717040758936) (lf 8523735087) (lf 1008893186271871006)) (node (lf 12684845197) (lf 1646665) (lf 3293461) (lf 139650460008506)) (node (lf 2617548835) (lf 119311441649815) (lf 3408241) (lf 1153011673955860492))) (node (node (node (lf 598057) (lf 1153006177068728342) (lf 598057) (lf 598057)) (lf 131404458762415) (lf 827491) (lf 119855693643860)) (node (node (lf 1237015) (lf 7969840213335401267248) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 13651140118577370775602) (lf 8265123224305089069100)) (node (lf 52229017165839) (lf 1679563) (lf 3260709) (lf 139652339056726)) (node (lf 127005875298467) (lf 14564384969) (lf 3473789) (lf 720654007852498958))) (node (node (node (lf 1006739467) (lf 1153025968278323222) (lf 1006739467) (lf 1006739467)) (lf 132503030849709) (lf 62129454243941) (lf 1008926172358901850)) (node (node (lf 2214797335) (lf 1153043563014766652) (lf 2214797335) (lf 2214797335)) (lf 69823216672799) (lf 1007675) (lf 981880384600621102)) (node (lf 88521357582479) (lf 1663119) (lf 3440955) (lf 981896874993287244)) (node (lf 11342766245) (lf 8389353549) (lf 1144001175831429150) (lf 7231817309306648477710)))) (node (node (node (node (lf 1335435) (lf 1153030365788028942) (lf 1335435) (lf 1335435)) (lf 33538393350181) (lf 12913288357932668993566) (lf 117656670355508)) (node (node (lf 11745222795) (lf 7010555469509138186272) (lf 11745222795) (lf 11745222795)) (lf 93696104730988573316399126) (lf 7584194637) (lf 8043699237328807100446)) (node (lf 10404369013426501148682) (lf 97926090784102505085681668) (lf 3260681) (lf 102266795671606)) (node (lf 1297054836638023696) (lf 46734814781461) (lf 3342685) (lf 140750239850558))) (node (node (node (lf 319495) (lf 855780690384781332) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 17114587295) (lf 1089636)) (node (node (lf 11879587985) (lf 6936768496512700645414) (lf 11879587985) (lf 11879587985)) (lf 94905178124558541550665754) (lf 16040911023) (lf 102266124582956)) (node (lf 12617777306) (lf 5973286981) (lf 3227927) (lf 123158993305676)) (node (lf 55528894341157) (lf 999917878962077846) (lf 3391859) (lf 8191147079233580695564))) (node (node (node (lf 1187973) (lf 7231844335302459260950) (lf 1187973) (lf 1187973)) (lf 7010555477762724118670) (lf 13134568226422340206628) (lf 8926298196)) (node (node (lf 84023517546404981246148614) (lf 1153029268558086192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 68723570810925) (lf 7986798679) (lf 8264961095818015064110)) (node (lf 52228882915351) (lf 1794251) (lf 3326247) (lf 131956025983066)) (node (lf 8486322021408760414342) (lf 6376087579) (lf 3408255) (lf 140747017977870))) (node (node (node (lf 10403029131) (lf 7010483408616565243930) (lf 10403029131) (lf 10403029131)) (lf 1080961229026295952) (lf 909421) (lf 119855828140122)) (node (node (lf 3825410069) (lf 1153049060707205182) (lf 3825410069) (lf 3825410069)) (lf 140200551866551) (lf 14093884496544902529086) (lf 1035927976698888244)) (node (lf 122606352326799) (lf 1958111) (lf 3195205) (lf 981896877275037772)) (node (lf 11879653541) (lf 8389304397) (lf 11543814188) (lf 7010483402019495477262))))) (node (node (node (node (node (lf 155659) (lf 6936723447322287325198) (lf 155659) (lf 155659)) (lf 15637881001) (lf 69825498701915) (lf 837765197128482862)) (node (node (lf 9887652990688889487364) (lf 6494001596149522546714) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 33538930286629) (lf 614443) (lf 1144037459715145824)) (node (lf 10805780631) (lf 140200551833775) (lf 140203773386943) (lf 14630469684)) (node (lf 105014032031887) (lf 1679561) (lf 3260743) (lf 1035951066443415636))) (node (node (node (lf 7158066364012550996100) (lf 720658405899026452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 90673421238057828838834188) (lf 123710025162911) (lf 918836587491065914)) (node (node (lf 2214731791) (lf 1153043561135718432) (lf 2214731791) (lf 2214731791)) (lf 104465886920854) (lf 8389500973) (lf 86869740781598)) (node (lf 12550627475) (lf 112163609419908) (lf 3244303) (lf 9371954895824997842998)) (node (lf 1297089471455625232) (lf 52232775721031) (lf 3375461) (lf 6493929530858903093260))) (node (node (node (lf 1630343) (lf 140752387293204) (lf 1630343) (lf 1630343)) (lf 34637904994343) (lf 6510288929) (lf 17046741118)) (node (node (lf 1812111379) (lf 1153025969352065062) (lf 1812111379) (lf 1812111379)) (lf 103916399583387) (lf 1657386792662171752) (lf 123156845821996)) (node (lf 18144022454287) (lf 14564270279) (lf 3195163) (lf 819284)) (node (lf 94569074278532) (lf 53332287332425) (lf 3449251) (lf 1153024868095590412))) (node (node (node (lf 1384593) (lf 6789194535126662774806) (lf 1384593) (lf 1384593)) (lf 1450033) (lf 128108608413863) (lf 981902375437156438)) (node (node (lf 118209782210711) (lf 1153049059767681072) (lf 118209782210711) (lf 118209782210711)) (lf 34638576148511) (lf 1908921) (lf 117659421818926)) (node (lf 52228882882575) (lf 5167947789) (lf 3424565) (lf 131956428636256)) (node (lf 3288670247) (lf 14698496154) (lf 10604290078) (lf 7231799294908138962958)))) (node (node (node (node (lf 1138821) (lf 7010555459613533536270) (lf 1138821) (lf 1138821)) (lf 3959808043) (lf 69825498701855) (lf 981880385204600878)) (node (node (lf 7527046280383705464964) (lf 7969786158045244817434) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11363464596172608782372) (lf 1941675) (lf 102265185058846)) (node (lf 14563942553) (lf 1144019321196232862) (lf 140203706269886) (lf 981902372551442484)) (node (lf 122606218043535) (lf 1974497) (lf 3211609) (lf 1008923972597448790))) (node (node (node (lf 303109) (lf 792718200033984532) (lf 303109) (lf 303109)) (lf 103915460059277) (lf 122610245099679) (lf 13691314252)) (node (node (lf 3288604689) (lf 7969786163542802956324) (lf 3288604689) (lf 3288604689)) (lf 1405154423310975000) (lf 8523751535) (lf 8265123216608507674654)) (node (lf 8043618172539877081226) (lf 15503777987) (lf 3195157) (lf 119859250413626)) (node (lf 15100813465) (lf 103367511432038939215151126) (lf 3228009) (lf 7010501415318493364236))) (node (node (node (lf 335889) (lf 7231817313704694988822) (lf 335889) (lf 335889)) (lf 97318524510351) (lf 17248821465) (lf 112159112331340)) (node (node (lf 10182836929063844724740) (lf 8191183127821809025072) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 855787295844155546) (lf 16175145137) (lf 981879282807242796)) (node (lf 34636831121431) (lf 1777865) (lf 3211553) (lf 119861129461846)) (node (lf 88859811084653856798556166) (lf 12691792317210304249880) (lf 3391869) (lf 1153049057351761932))) (node (node (node (lf 1646761) (lf 8191147084731138834454) (lf 1646761) (lf 1646761)) (lf 11215841098488869093392) (lf 127558852591782) (lf 117656670666838)) (node (node (lf 7896026205551489900678) (lf 1153029269363392572) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216705567) (lf 1024123) (lf 139649654702126)) (node (lf 88521357615247) (lf 15906480269) (lf 3309881) (lf 16107143280)) (node (lf 3825541157) (lf 8389402715) (lf 981871589245796382) (lf 5903651735997144842254)))) (node (node (node (node (lf 1138823) (lf 1153024868229808142) (lf 1138823) (lf 1138823)) (lf 12550758563) (lf 69825364418591) (lf 112159112134708)) (node (node (lf 9961448981879765196806) (lf 1153043560733065242) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 34638441930775) (lf 130857723052202) (lf 123155906297886)) (node (lf 10404224882845061103626) (lf 111063963566275) (lf 3416479) (lf 119855089664052)) (node (lf 8191210140627843072142) (lf 6107603027) (lf 3342681) (lf 1008926171620704346))) (node (node (node (lf 1613957) (lf 855775192826560532) (lf 1613957) (lf 1613957)) (lf 130304812884133) (lf 17114587351) (lf 14630821978)) (node (node (lf 1187983) (lf 7969840206738331500580) (lf 1187983) (lf 1187983)) (lf 1531963) (lf 1974511) (lf 9371954882630858309662)) (node (lf 12684894349) (lf 4899528773) (lf 3326229) (lf 9371954898024021098554)) (node (lf 11208532131) (lf 122609976533143) (lf 3457393) (lf 6789194529629104635916))) (node (node (node (lf 79791760605869320014184452) (lf 6493974572352735019030) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 131403519221903) (lf 843875) (lf 119855827861588)) (node (node (lf 47832447049751) (lf 8191201142220318539824) (lf 47832447049751) (lf 47832447049751)) (lf 33539064504365) (lf 8523800679) (lf 981879285088993324)) (node (lf 52231030448159) (lf 13758980291) (lf 3227943) (lf 123159932829786)) (node (lf 127005875364007) (lf 14564384921) (lf 3539325) (lf 747675606019375118))) (node (node (node (lf 1812045835) (lf 1153043560464629782) (lf 1812045835) (lf 1812045835)) (lf 132503030833321) (lf 62129454227529) (lf 119855693725786)) (node (node (lf 3825410071) (lf 1153049060572987452) (lf 3825410071) (lf 3825410071)) (lf 69823216607263) (lf 1711436586065690684) (lf 1008901982364893230)) (node (lf 105014166282391) (lf 1827015) (lf 3522875) (lf 1008918473160163404)) (node (lf 11879653543) (lf 6510256205) (lf 783720902088310828) (lf 7305604285601620901902)))) (node (node (node (node (lf 1597579) (lf 1153040261392826382) (lf 1597579) (lf 1597579)) (lf 26941055082509) (lf 123710025195735) (lf 6711312391)) (node (node (lf 11745353871) (lf 8191147090228696973344) (lf 11745353871) (lf 11745353871)) (lf 105015777091735) (lf 8389501029) (lf 8265060166213724373022)) (node (lf 10404369013426299748362) (lf 97926681079912863791333380) (lf 3195149) (lf 8264979114614571089974)) (node (lf 10625756950164884619280) (lf 5973385237) (lf 3162463) (lf 5903597691702104670220))) (node (node (node (lf 581639) (lf 999895880608120852) (lf 581639) (lf 581639)) (lf 8707709976289488486540) (lf 1843297) (lf 15436128358)) (node (node (lf 1319057) (lf 8191147093527231856678) (lf 1319057) (lf 1319057)) (lf 94905178124558541550600218) (lf 2089199) (lf 112161729380396)) (node (lf 12617728140) (lf 7047028805) (lf 3277079) (lf 131955086458956)) (node (lf 88253503491431971867082756) (lf 122060220711062) (lf 3424627) (lf 1153018271025725452))) (node (node (node (lf 1253509) (lf 8191075027137100775446) (lf 1253509) (lf 1253509)) (lf 8781505959783715651750) (lf 107598382910851810972958756) (lf 6711574535)) (node (node (lf 84023517546408279848181766) (lf 1153030368069730352) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 12685107373) (lf 7986667575) (lf 102266258800686)) (node (lf 34636696870927) (lf 1663115) (lf 3440941) (lf 14630748250)) (node (lf 8486322024707362447494) (lf 104576584825607806998102042) (lf 3441023) (lf 5682272792713718054926))) (node (node (node (lf 10403045515) (lf 7231844337501482516506) (lf 10403045515) (lf 10403045515)) (lf 1080961228892078224) (lf 892971) (lf 1144034161046044762)) (node (node (lf 5972893717) (lf 1153043563551637572) (lf 5972893717) (lf 5972893717)) (lf 105015911243935) (lf 14093884496544365527102) (lf 12482723892)) (node (lf 122608365609119) (lf 1826959) (lf 3260741) (lf 1008918475039309900)) (node (lf 12416524453) (lf 1567305452923551820) (lf 918828890909671468) (lf 7231844330904412749838))))) (node (node (node (node (node (lf 548875) (lf 7305658328797149446158) (lf 548875) (lf 548875)) (lf 1400875) (lf 53332690034719) (lf 11678031918)) (node (node (lf 9887797105876965343236) (lf 6789194537325686030362) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 33538930286613) (lf 109412288176133264657432618) (lf 94568603549726)) (node (lf 12416393367) (lf 140200551768223) (lf 140754603065566) (lf 15033172020)) (node (lf 122606218076303) (lf 1843405) (lf 3342663) (lf 123153624596564))) (node (node (node (lf 1089541) (lf 792716001010696212) (lf 1089541) (lf 1089541)) (lf 103915728511147) (lf 17114603743) (lf 963872583764852794)) (node (node (lf 3288473615) (lf 6789194542823244169252) (lf 3288473615) (lf 3288473615)) (lf 1515577) (lf 16175177901) (lf 8043744273325080887326)) (node (lf 12550627467) (lf 12027664485213765386246) (lf 3260687) (lf 112162668904506)) (node (lf 10805829785) (lf 52232775720983) (lf 3391845) (lf 6493947545257412608012))) (node (node (node (lf 204807) (lf 5903651740395191353366) (lf 204807) (lf 204807)) (lf 26941189316623) (lf 15101321433) (lf 963882479369502796)) (node (node (lf 1812127763) (lf 1153049059096592422) (lf 1812127763) (lf 1812127763)) (lf 105015911211163) (lf 13577312605488510992432) (lf 126455380754476)) (node (lf 34636831121435) (lf 15638012103) (lf 3244315) (lf 16107044948)) (node (lf 94569275629700) (lf 103971162662587912732344344) (lf 3187075) (lf 1153025967607234572))) (node (node (node (lf 1646737) (lf 6936768487716607623190) (lf 1646737) (lf 1646737)) (lf 62125695688749) (lf 131407143297191) (lf 981902375571374166)) (node (node (lf 6715326495144419672198) (lf 1153024871048380472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216705591) (lf 1777849) (lf 119858445107246)) (node (lf 52231030431767) (lf 13758980237) (lf 3522871) (lf 15033401440)) (node (lf 3825541159) (lf 122060489179290) (lf 963857190736281630) (lf 7305586271203111387150)))) (node (node (node (node (lf 1204357) (lf 8191147080333092323342) (lf 1204357) (lf 1204357)) (lf 11745468587) (lf 69825364451415) (lf 95666437914670)) (node (node (lf 1171471) (lf 8191147086930162090010) (lf 1171471) (lf 1171471)) (lf 11363464594523139899412) (lf 1958091) (lf 112160789856286)) (node (lf 14564139161) (lf 1597507) (lf 17249067249) (lf 1008923970718318644)) (node (lf 122608365592719) (lf 15101173961) (lf 3227993) (lf 9371954913417183887446))) (node (node (node (lf 565253) (lf 828750296124751892) (lf 565253) (lf 565253)) (lf 97318390243469) (lf 17114587355) (lf 1089620)) (node (node (lf 9731956877) (lf 8191147092427720228900) (lf 9731956877) (lf 9731956877)) (lf 12416639145) (lf 7584210991) (lf 981871588507598878)) (node (lf 10805797005) (lf 15503909063) (lf 3227925) (lf 123157785346106)) (node (lf 15100813457) (lf 122610110881991) (lf 3359083) (lf 7969732107153134878732))) (node (node (node (lf 598033) (lf 7305604289999667413014) (lf 598033) (lf 598033)) (lf 105015240155303) (lf 15101272225) (lf 1144026464464650316)) (node (node (lf 10182981044251920580612) (lf 1153022671488221232) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 103366643761306) (lf 9445818464107210014896) (lf 1008900880974118956)) (node (lf 52229017165847) (lf 1908937) (lf 3244321) (lf 123159664394326)) (node (lf 100617059377319) (lf 123709622509769) (lf 3416479) (lf 675618010907705358))) (node (node (node (lf 7379454317793767374980) (lf 1153018271696814102) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 97318524526761) (lf 130857387475110) (lf 1144031962157006934)) (node (node (lf 7896026205551422750854) (lf 1153030368875036732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307647519) (lf 1040507) (lf 95664223191086)) (node (lf 105014166282395) (lf 1062962225558880396) (lf 3359035) (lf 139654083887216)) (node (lf 3825606697) (lf 6107603021) (lf 1008893187010068510) (lf 6493947546356924235790)))) (node (node (node (node (lf 1204359) (lf 1153025967741452302) (lf 1204359) (lf 1204359)) (lf 12550758539) (lf 12913153249393756520478) (lf 8926167092)) (node (node (lf 9961448981879698046982) (lf 1153012774809681952) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 31339772698647) (lf 7584194661) (lf 10604216350)) (node (lf 10404368998033136959498) (lf 1613893) (lf 3178761) (lf 1144034160575987764)) (node (lf 8191210140077751713934) (lf 6107619411) (lf 3440987) (lf 9371954915616207143002))) (node (node (node (lf 122887) (lf 828759092217905172) (lf 122887) (lf 122887)) (lf 130304812884109) (lf 14967038111) (lf 15033475168)) (node (node (lf 10805715085) (lf 8191201135623248773156) (lf 10805715085) (lf 10805715085)) (lf 34638710399003) (lf 17114718439) (lf 11543150636)) (node (lf 103364831690892) (lf 5973286983) (lf 3162391) (lf 13690896460)) (node (lf 11476983971) (lf 122060287959238) (lf 3482023) (lf 7010555458514021908492))) (node (node (node (lf 1384583) (lf 6789122477532624715798) (lf 1384583) (lf 1384583)) (lf 105015105904783) (lf 57731139018789) (lf 123154228576340)) (node (node (lf 84022336846697872777953286) (lf 1153024870511509552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570860085) (lf 8523800663) (lf 1008900882853265452)) (node (lf 17044242358287) (lf 14698520779) (lf 3260711) (lf 14630551642)) (node (lf 6715398561535624495238) (lf 1008925627905540248) (lf 3359103) (lf 792711602964168718))) (node (node (node (lf 1812062219) (lf 1153049058022850582) (lf 1812062219) (lf 1812062219)) (lf 1080961229026328744) (lf 13282160193960214593576) (lf 1035947769988956250)) (node (node (lf 5972893719) (lf 1153040264614051902) (lf 5972893719) (lf 5972893719)) (lf 105015911309487) (lf 2089087) (lf 9371954891426951331886)) (node (lf 122606352326807) (lf 1958087) (lf 3350935) (lf 112158508220492)) (node (lf 12416524455) (lf 8389402709) (lf 94566925893676) (lf 8191048001141289992206)))) (node (node (node (node (lf 1335443) (lf 1153043559927758862) (lf 1335443) (lf 1335443)) (lf 33538393350157) (lf 15101321435) (lf 837769595174993974)) (node (node (lf 6420178585566483398790) (lf 1153018272367902752) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 101717107859607) (lf 7315693645) (lf 918821193724297246)) (node (lf 10671579283) (lf 97926681115941660810297348) (lf 3260685) (lf 12214501430)) (node (lf 1297089471455674392) (lf 48933972254741) (lf 3318163) (lf 6493893502061884063756))) (node (node (node (lf 1171591) (lf 140749299908628) (lf 1171591) (lf 1171591)) (lf 8707709974640019669132) (lf 6510338137) (lf 16107217008)) (node (node (lf 1450129) (lf 1153018272770555942) (lf 1450129) (lf 1450129)) (lf 94905178124557991190806554) (lf 17114718383) (lf 11543412780)) (node (lf 12617777292) (lf 7047159881) (lf 3293463) (lf 13691224140)) (node (lf 88255274414891845003001860) (lf 1777753) (lf 3506547) (lf 7010609501709550452748))) (node (node (node (lf 1384581) (lf 1153009475603660822) (lf 1384581) (lf 1384581)) (lf 8781505959783715651726) (lf 13134568224772871192612) (lf 131950321729620)) (node (node (lf 100615985488019) (lf 8191327243009885143088) (lf 100615985488019) (lf 100615985488019)) (lf 12685099180) (lf 2105577) (lf 8264979110216524578862)) (node (lf 52228882915343) (lf 14698504387) (lf 3457325) (lf 139652607492186)) (node (lf 8486322024707295297670) (lf 14899962058) (lf 3473791) (lf 5903633721598635327502))) (node (node (node (lf 11476787339) (lf 8191075029336124031002) (lf 11476787339) (lf 11476787339)) (lf 3691421747) (lf 909355) (lf 1144034161180262490)) (node (node (lf 3825475609) (lf 1153043563685855302) (lf 3825475609) (lf 3825475609)) (lf 140200551866543) (lf 115457101795695841518534718) (lf 13690830900)) (node (lf 87421577519247) (lf 1958031) (lf 3342661) (lf 1008926169741606996)) (node (lf 15637749925) (lf 1567320846489043028) (lf 963864887183458348) (lf 8191075022739054264334))))) (node (node (node (node (node (lf 286739) (lf 1153012773601722382) (lf 286739) (lf 286739)) (lf 3154485291) (lf 69825498701911) (lf 95666437783598)) (node (node (lf 9887797121270329483268) (lf 6936768489915630878746) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 31339638464533) (lf 1958125) (lf 95668115193886)) (node (lf 14563877015) (lf 1144019321196298414) (lf 140754603065534) (lf 1015860)) (node (lf 122608365592731) (lf 1974477) (lf 3490135) (lf 8265123247394833252438))) (node (node (node (lf 106501) (lf 828744798566531092) (lf 106501) (lf 106501)) (lf 97318390292621) (lf 14967070935) (lf 102263507681338)) (node (node (lf 2214731789) (lf 6936768495413189017636) (lf 2214731789) (lf 2214731789)) (lf 11511025036863824265240) (lf 15906480301) (lf 8265105202209998159902)) (node (lf 14698373275) (lf 12027736542807803314182) (lf 3326223) (lf 12482936890)) (node (lf 10805829777) (lf 48934106488855) (lf 3424613) (lf 6493974566855176880140))) (node (node (node (lf 598023) (lf 6493947550754970746902) (lf 598023) (lf 598023)) (lf 34637904994319) (lf 123710025179297) (lf 981896877879017548)) (node (node (lf 10403111059) (lf 6936804530807277813808) (lf 10403111059) (lf 10403111059)) (lf 104466222637226) (lf 1657386792662171696) (lf 11543740460)) (node (lf 52229017165851) (lf 1646789) (lf 3277083) (lf 1015892)) (node (lf 56628540203047) (lf 12691760790363645214744) (lf 3219847) (lf 1153030365653811212))) (node (node (node (lf 1384601) (lf 7010555464011580047382) (lf 1384601) (lf 1384601)) (lf 62125695672361) (lf 130857454854342) (lf 1008923973201428566)) (node (node (lf 7895918115861830975622) (lf 1153043562746331192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576082975) (lf 15638143161) (lf 123156980039726)) (node (lf 52231030431759) (lf 15906480325) (lf 3227961) (lf 139653010145376)) (node (lf 7046766631) (lf 6510305365) (lf 981871586225405957) (lf 8191029986742780477454)))) (node (node (node (node (lf 1335429) (lf 1153018271159943182) (lf 1335429) (lf 1335429)) (lf 12550774955) (lf 52232909938719) (lf 102263507337268)) (node (node (lf 81604190059559036492267526) (lf 1153018271965249562) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1499191) (lf 1958059) (lf 10603888670)) (node (lf 1269787) (lf 4765294659) (lf 17249067233) (lf 1144031961552699444)) (node (lf 7010483411371519295630) (lf 1080987069563076752) (lf 3277145) (lf 8486511200076538052698))) (node (node (node (lf 1155205) (lf 792723697592205332) (lf 1155205) (lf 1155205)) (lf 130304812916909) (lf 14967070879) (lf 1106004)) (node (node (lf 10805715087) (lf 1153018272636338212) (lf 10805715087) (lf 10805715087)) (lf 12416639129) (lf 8523735143) (lf 9371927861033094037534)) (node (lf 12684894363) (lf 8486466154191170060422) (lf 3277077) (lf 12483264570)) (node (lf 1008894837821472912) (lf 122610110881943) (lf 3285391) (lf 8191093036038052151308))) (node (node (node (lf 335897) (lf 8191048005539336503318) (lf 335897) (lf 335897)) (lf 105015240155279) (lf 1153045214564909216) (lf 117656670355540)) (node (node (lf 10182981059645284720644) (lf 7010609521500759752752) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 104466155389082) (lf 974899) (lf 94566322176044)) (node (lf 34636831121423) (lf 15638143177) (lf 3277089) (lf 14362312790)) (node (lf 127005338443943) (lf 15101272279) (lf 3441021) (lf 693632409685622798))) (node (node (node (lf 1138699) (lf 1153024868766679062) (lf 1138699) (lf 1138699)) (lf 97318524526737) (lf 1908841) (lf 1008926172224684122)) (node (node (lf 1677910037) (lf 1153040264479834172) (lf 1677910037) (lf 1677910037)) (lf 69823216672815) (lf 1007707) (lf 8265123225404600696878)) (node (lf 122606352326811) (lf 1663175) (lf 3391803) (lf 17046683772)) (node (lf 7046897705) (lf 8389353557) (lf 1144001175697211422) (lf 7010456380421731205134)))) (node (node (node (node (lf 1204363) (lf 1153029266276384782) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 12913288357932669026334) (lf 5637570567)) (node (node (lf 10671480971) (lf 6936768493214165762080) (lf 10671480971) (lf 10671480971)) (lf 34638307581975) (lf 8389533805) (lf 918821191039942686)) (node (lf 10404369013426501148690) (lf 55531042086981) (lf 3227913) (lf 1144037459110920244)) (node (lf 1318945) (lf 5973385299) (lf 3539291) (lf 972859989528608790))) (node (node (node (lf 188423) (lf 846773490995822612) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 140202699579551) (lf 15033491552)) (node (node (lf 1187981) (lf 1153024869706203172) (lf 1187981) (lf 1187981)) (lf 94905178124558541550665770) (lf 1958119) (lf 100067101294636)) (node (lf 10738679948) (lf 7047028807) (lf 3211543) (lf 119860458373196)) (node (lf 1351717) (lf 122060287959190) (lf 3359091) (lf 7969786150348663422988))) (node (node (node (lf 1646727) (lf 7010483406417541988374) (lf 1646727) (lf 1646727)) (lf 105015105872015) (lf 13134568226422340206660) (lf 123154362794068)) (node (node (lf 84023517438318590189256710) (lf 1153025970023153712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860077) (lf 8523800631) (lf 100067235512366)) (node (lf 34636696870935) (lf 1663171) (lf 3309863) (lf 126458467762266)) (node (lf 8486285992611741450374) (lf 1794139) (lf 3383707) (lf 855761998686879758))) (node (node (node (lf 9597722763) (lf 6493974574551758274586) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328720) (lf 15638257833) (lf 1080983766262743130)) (node (node (lf 2214797333) (lf 1153043563148984382) (lf 2214797333) (lf 2214797333)) (lf 105015911309471) (lf 14093884496544902529118) (lf 1008906378532012084)) (node (lf 105014166282383) (lf 1630351) (lf 3547567) (lf 8265123241897275113548)) (node (lf 15637749927) (lf 8389402701) (lf 837764097616855084) (lf 6493974567954688507918)))) (node (node (node (node (lf 1597587) (lf 1153049057485979662) (lf 1597587) (lf 1597587)) (lf 33538124849165) (lf 140202833862875) (lf 12214902838)) (node (node (lf 1187857) (lf 1153024869437767712) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 7315693613) (lf 981871586225848350)) (node (lf 12550660251) (lf 918844288368394372) (lf 3162383) (lf 119858981978166)) (node (lf 1297089471455674384) (lf 5704818709) (lf 3342687) (lf 1152999579327774732))) (node (node (node (lf 1237127) (lf 140749836845076) (lf 1237127) (lf 1237127)) (lf 8707709976289488437388) (lf 6510338081) (lf 1089660)) (node (node (lf 1204243) (lf 1153022670817132582) (lf 1204243) (lf 1204243)) (lf 105016045559979) (lf 1958063) (lf 117659287601196)) (node (lf 1302559) (lf 13490512069) (lf 3326231) (lf 14630469716)) (node (lf 774711505958748292) (lf 53332287348821) (lf 3539315) (lf 7969840193544191967244))) (node (node (node (lf 1646725) (lf 7010510428015306260502) (lf 1646725) (lf 1646725)) (lf 8781505959783715618958) (lf 1892455) (lf 9060712532)) (node (node (lf 118208171532435) (lf 1153040263674527792) (lf 118208171532435) (lf 118208171532435)) (lf 1564735) (lf 2105561) (lf 112161863598126)) (node (lf 52231030431771) (lf 1679437) (lf 3522861) (lf 15033204832)) (node (lf 1384489) (lf 14899962010) (lf 95666437472263) (lf 6493929531958414721038))) (node (node (node (lf 13624270987) (lf 1153009475872096282) (lf 13624270987) (lf 13624270987)) (lf 3959857203) (lf 811083) (lf 123154363023456)) (node (lf 5972959257) (lf 140200551866527) (lf 141304358887615) (lf 688180)) (node (lf 105014032031895) (lf 14966907023) (lf 3162439) (lf 1035947767908483156)) (node (lf 12416589993) (lf 1826911) (lf 95666437521454) (lf 1153009475066789902))))))
set_option maxRecDepth 524288 in
private def p14742 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2424c2c39b0199260e14d80ea9303128c27945758aea14fa4bfc1b1037525f608180ea92f7032c4bcc52b0a6d1fe60aa87f892eb018413c495b85ea084416742a383a60a8a4a7c0c701cd16b610782db058d13e625b84f888b306e422c45ab85aa16aa2b2c4bd0b590a661068492838f071c14c44d18aca13424a3c947059114564a78198875714541d5495180c20e3a2e3c2db0b8d08ce11984929263040c0724911824e2542484c1271225216625f84928b0f0d541ee4579926613ca28ac5870a290c6e2c08579063516e60fb81d489df13b4175827f09de16e42ec477b842209822ebc07b0139173608280e48b8f083c16645c583ce145a24ec211058d0ae613f82b8862f127418b45c3897a14122e0c4bb084a14122dfc7ff02961fa22b4c1ed0ad116f606380e48837106c1ee4317862e115a2dbc4bb0a0916d601e89748b6721644ad45af89e224422d5c4f11211169601b877a857713c415d45a1894e24c222bc45108ad032e01480ca837b00ac0de41bb805606ea18dc02d06350c660168318863b00b418e4083804e020a042c0270109021e013808681b300dc06c40d7806e035a06dc03701b5035601b80d4811f00d40474091806a024204ac0350129024e01a8092839700e40e541c980720722067c029019d033601480cc864f00ec193432580760c92194c03b0651167e2e685a489fb175c27e457b8b5e15ea2aac5af0aa915462d785508a3b16bc28e45618b5e1582292c5af0a49160e2d785828aef17042d545538b82154a29cc5c10a7114b62e0852c8acb15dc2b2455f8aee157a2c3c5a10b0d16762da85b28ac7170c2b145758aea167a2ccc5750b3115f62ba857c8b2715d42c945858aea16122abc59d0aad15e62e385788a87171c2a1459b8b8a166a268c5bf09a114562de84d089fb16dc26840538a2a014a15bc4f1056d0af627882bc857313c415c44ef89da13f21edc4ef07b51166228845888b7114422d451b807e146a4a4c4a7129125de2168958926f12fc49b4947807e251a1a2c1f70689075602081d483af01040eb41d9808207620eec04103b90cbe021832e83b701040ed40e7807e039a074c03f01d103b601f80ec81d700fc075409d807a0272045c02f0115039601f80e4837f00c40df41c5806207120e0c0310381070e01881c2863f00cc18f432180660c82191c03306452436275890c84e312941384905806624123d8c21d04321ec24bac09d00fa01fc24949738ed61ba413286c68443127c0dc82209187010c1dc42af902a091446142ad855e0ab243dc10d05610ab6156806c90b300fc02082a28ff71fec42c815510f5082e105897185d212c4267c4eb099d25be24d84f389d613ca2aec5b50ab925b645b8841050e23924b2c3f90c5924261058908925b089424944cf89e624b426745a7805e00c44b24271805e00c4138820d0471156e2d385c30ab515c62b884d092cb083c4b240c9819215a24b2c2db047916a62da85a88f270e2c324451f806a171428f80908a2f170428b80528df7169c2e185ce8a6b171429a45b98b9a16e426846b98df61ae416a86b48df70b5c16c86fa8a331464029478592ca14e23c0c58b0a57171c295458d8b1a17043bec54d03451dce1f587728eef1df41fc87768ee70fc41f787728ef7030406b47798ea60fbc3a047758ef21dd43bd83ed0f091dd61f383e90ee91de63c9877907e61e0228dc10701c9046608c851a8b77170c2dd84d092d717042c649698b8a147a4b3c58d12cb17042a649638b8e146a05cc10b017201b22fac2d705aa17d24b0c0bb00d9146628c80cd0b5e14ba4afc0b300d92576086806c8577082416b82ba92b70a8c15080c7020a039a4acc4bb0a15255e08f82cb85b60b2a49ec4bd12790a6626d8298925f02e40d745d5817a01b22b9c5770ae515b627882e5125d13e61968466899f17542b684ed09f2133c15b4955923217224a9c4c504c6096a27bc4d3095e13da14cc0d3053125464a682cc8a8317142a0494f8a9e24ae4958052929b12441f1494b8a9a159e2e085668ad716742b545cb895613da289c5130b950bf617e84bd0a15252610782db011208ea27dc4ed09f524061968900928f031c076494585b609d213bc12907c909d613b806304e9217e06982ed038e217a4a1c0e305450d6e25884ed09ae0bbc27c435786b60d5c011494189da134c25784f8927f12dc196846c924b0d44492493d85fa141a2d6c3030a0d121624285c90bae16b2492c4a7124924ee255893989da13e249bc09b04220bec12e493584220972499c92d0ba924c6044823c925f0a0415b44f789da13da496c5d70b9115a615480530ad224ae2d78518925300c40f881b30381249e29581198b8e152a08bc1190006045a2bfc0a703310d1623183450afd249610784928aff01042bf4923808207d40364921841a129c1aa84928aff0764010832e871b04240d741ad8b8a15fa0d5c44f035606b41c6806c923f0d3403645718b76170c2b8490f883a243a48ec06107a9246e25f83809233175c2b6491781c6065222ec451093e117248ac5390b82148a489c35507c5244608882bc884f109c487c35907b9243625182d909e5242e2ec856f8b9a15ba484c27f056d11760dc845c8597083c165490786b20f92482c311067e0c82481c5d70ba9240625c81d308d923fe030806704f5) (q (ReplayFast.packedGroup 6 0xc0415144c38b3e130a26cc121135d120626c85ba857b13c42ca85970b7615cc24082bc847b1224248823c860712f4181850a93eb007c09549f3913621dc0ac88528537031c14d49f182a21f7a262c59f09890d261a48320893b0bd424e49ef84f6097228dc51b077527b608f895a85ef0bdc16745c384220bec16744218842170a4a9c35d07b924e61aa8089116b129c1b6477f897226640e9846f12a5174e25388b50efe08ea2afc2d9040e099448682210abe174a2bcc579127116ae36689550b551b5613f82d30da9268605b89a08f03125c3c0499381ee264a400c0ff1001270607889c0878f03ec1e346c781ee1b1a2c2c3410b090ca619b832884bf055412f49d5887e2752155c0f1055516e625a85b8935b12ac4d64101867a04024ddc0f913d9258601f8960902303e4408432786760c9a40bc0f5102d09ce2528272837707ac0dd4367869a0d9a4c1c1fd038125fe22289ba83b307dc0ec41e183c225fa369c1051305169607785a483e307c43694001806a00023c1c4bf013609823c0c5791359069e07d8780834b069c0d2806c88f311e423d878292bb07fc4ae43b9879e0ee24c2c0c301f62612080c1010795123e2478491070127b614380ce93270e7c3634087810e085c4c9408792c607f40268331010e0d7c0e08021063d15862b0854e8cb7080432d49db817604f228fc51f03352586081896084bf259c06289da84b3097c247825893d710a41ee49e988560f724f3c1150a8214a2056c0c10159265607789948537041414d80e493cb11340d749e3937e0cba4f0c071014202124efc3d9022927760d881c8933b26742a4411982320212155c141033508fe14382aa846f08dc245823e93b7245406a43c7878e262c2c541d988c607624ecc30f0649275e4e180ca867f0c4419f831e93ab03dc0a689c093a710cc4ac49d1840601b24e7c809015e06ba4e6c2a90a7b15ac29e40ad81de2634056478f81421e3a4e5c1f5056127260b4894e938f05bc0d749c580e20284048494b8332252c15449c38a56152c0cc49c181821b1a2f8c17d0eed147e28f85488bdf17c42f7806c933700ec4cd4015801a005403640138016004c03649bd830226f2266c14d099926fe25b8468931f03dc4c749bd875e1dda4ddc34b020e0ebc1ea49b78492023a4dac1f1136926ce045801b063d259e0aa89868a3300a428c4327861e1184193492b8306175a48fc22f04e91dde083894e8eeb0dc41be849288970d2c225838e8ee710cc2db47718ee61dd43bb83f507ee1dc23b9c7730ee9247621783dc8633030c1cf8318903706044a74817874e035a408c0c3050e032a400c4430736066c4b383c48fb3030c07d839b0f0303343c083c48ec3031c28d406580ca24720dec1e1036206f2363c19b124e033232dc0bd123d186e01683391255185e3af84710ec1178605186c68b1f0a1407c80ca8af703bc056c0c101a901de0568077013913a6039808289c714ec06b41198232066a266c0f101ad11961a3831e84e709cc10184cc868b0d1c05b8369071d0c7628b89b6808f12ec21c850a800300dc00087e8808b041c1d880e8800300e44038001053a204401d88190fb2011440d890509c2205c494861b103d01163ec8039100e000414e8811008e0e740228816808f00e44038617050e24a440040458076241440c4001807620640008905102d00063ec8045007620641a283b110360ecc40e83a10072201c1ce85e10c2e011c000892910021154143881f09c62042023c03f08821ffc08180bb00da248c0f88811050e2002022c03b06822062000c001008a011c1e2831d0af6163a1a2c039100e00ec40c8345103e26ec40d84e900d201ac074801d08ca0762274c9bb103600ec40c8039100e0d1440f865b09d203a232dc03b1032007c00e832f08cb1f6401d88190072201c23289051366205c400839d08aa196a4ddc03b103200e44038345103e241427287d9102e2044494861b90020a1c22a861a937306842a5852b019526de2a681a089d3041427449b5836606fa45cc249117111ae0f9820108d526ce0e0892903fa11a2163c213058d16e623685b908cd22d6253823c8f831f0445a821b11a526c605785d6935f0d541f049ad89ae24e24d5c5250a8d26a608180e6934f0184072477d8a2e1df24d2c31f06220ed220fc41f0a09264e0fe81c48dab082415b46d3836607522cfc59f0b611b4608586cf817606ba366c2d509e51b2e36686d10d960fac36746d187ce0fd436946cd8d9a1b441f786d48b0b264c18f457d849207220ddc28703750a661a884bf0531149e19285850a4d156608383b101cd0c66199830f019a15f418c432988c2072c19485850ab10d9e1b3831e809f0144027804b0b1a0f124d1c0bd071d26864cb838e92eb019c4ba499f81aa001c0e44299894e0a622bec57d0a65267603a851e93370cdc28b49998972074c234499786ca0dac2494769815a1da24cac0c10199264e1c283d493230e841ea498f818603324c6c537131714ac066478f80e21e3a290c9630a412626065897901ad1e3e048878f0a41242e062811501ae14e42a2478f92c602123c1c93912160ada3bfc1f903811b1e0a480f1130e0314291853901ad1ae635c87070d8e0b4c397476980ee022a37dc7690df61e0c1f5877e8df70fd41f7878e88af1bec22b498780ea) (ReplayFast.packedGroup 6 0x216a069c7fd02b21f72006c8790ff2215a005c6430326002c006842d05fa1882006c305097a002c08889fb085a107c159805b00be034c02d800d01ca143402c83b70b0e112a088c2b300b60c1425e800b083e017c2b2842901a70f54069400b860a016c02c800d0016067449e812b022210ec17b4111833a24f42b283050c6a10842f186330c3e18840888630833b143c31a83f50c7d034e02d800d01d2188430f86310bc618d40698409077e1e5c1d5419380be016c02e80590c59020e03880a10106170a008c3ff06060984036819d0cc2098403683b903260044318840d0c65097604d84bf0602097412c849103a6283a008c09b060200441ff8983065e26640e9841283270ee404d819d0602098403683ff01c6245c0c98121035219442018654833b0ee413d80e306020ffc04d8193035209ec1ff83b9033a09840368303062e0d644f482d286b319341f98680862f0d64169864d07da19ea169c63308060fb4324419d84f6098403683b901c60c041ff84bf01360e1c48b8193006204bc0ce84b513dd09ee1dc826100da0ffc1818317091a09ec1c3864d080e1e4a13dc26100da0ee418b848d060200441ff830304f61934325840d0c8e260c04d832f1332074c237878304b20814106821104c6184c2fd82d30c4509ee1dc830104c201b400883ff01360d4450781d304f5123618086450cd212344cc81d308de1e0c04d8205041a084412c86190bfa189413182d388b20b4c2ad448d80220ffc1a88a0e84f71e0c12c820d04f50c5e1dc830104c201b400883ff0606123419784cb0bca12fc04d848f04ba098c2f58407081a19bc3398675071612bc18b86768bd70fb433145e587fe098403683b9091a004419789828997004419783ff07da260c33d448d860226640e9809b08271e0c12c820d099609ea1dcc26100da178c130806d077217ac1ac841b0826098403685e50bde1232209c26100da0ee42f5838507fe0c0c32684130bda19122f7c41307f219aa2f6c3b906b20984036841b0bd717ac24645e584c201b41ff83030cc20ee4130806d0bca17ae209840b084e199a2f2c3ff0606098403683b906b21984209841b0c9d12361ff83030c850ee6130806d07fe0c0c31986430822178a130c3ff060600fc01e80430bca246c1ac82610cfa0c042f7840f080a19b41dc868284c3010401e8491091a09822f2c043008200f401f83ff097e246c1ac848f04c20c042f286650bd6100c1dc85ec8ccb0ffc021803f0822102c1dc86708bcb179420984110cc917962f2840d0bd5289621387708aeb10fc1ec83a90aea035a4f2c98f0a56152c0244915922a15ea058c0b1144927261208092815b0a4c056448381de120a485c10b017604fc4f2476d87b20ea4485452182062722041c5210105067e29a819e8d3f0fc434f46ad87da0fe435645678a6a1db211fc54d0ace03e40f5823e944b093c49541af82e206ba23ec0930bb6148a135c0fd015611f41354a238c7211642fc4a2192d21db62a481988d931b243b64a1f82ee0e322d1c4590b461b5224fc76f093e1cc20ebc1f703ad1bae0318067035d1b2637582650d912876200875c862f11c418b4a1b814e286607b819892bf0d2c4af4a178dca0994360441f8a1e107a50ac4bb06a20e02507ca0f0ac118b6316862f00d9147e038851e942703d4485419d8922122c0ce4a11820a206a1e5c96b0795283e1a0832e890b114424d848512dd283617289ac89e7125c279495584260b3a499c86f0292204a010c02100d60c8215dc2d7057625544b7445591b21154457471985d20bbc38c44fb926613ea171c2d705c5044626d81108a37146c1da43ab87220efc278828101a6136c1d5492f92ea24ba4ebc0f713ad282e1a1832e93a301ec095499f869a27424c4c81d029221ca4c1c3590ac125c621c85b69287101c2e5c4d50b951c26071843501360c040c980bb0e1207341db885982160d2c03647098602250a2edc5390aa6267a2e1c071011d0e7646f883d073a23622d7c11f0b8515c61088858893f0b543844459893e11622b6c3f50e79158604d891a88ff01d423f4483818226221f1c35907c511fe0aa890a88fb15840cc44798366260a1edc48d06d90e5e19e851687270cb41dd42e385020b9423c84f305c611e42bc42e38b9211f448c856c833f15240244111881e04420cec033005e0db2024c19d0092067a15ec5db072e16ea088c2e3050213c41c98111057a0f6c241847f0ae216ba15ec2e30502044415e455b8ab608822d1c9190b45128e16b8209094625c2353c40d0d4d260616b8980941312ec2834a0785ce16aa2bac575082928161ac842f07c110ae215890685ef06bc17b4a03825e064a48bc301122d2806209878693ff049c4d749fd9026054444f49eb86aa27aa4fdc42d0605248625e89208a0b10b42db4429885214124fcc8f11026058c4374431886213624fbc3470645063e0c785010321165606080ef0b290c161828046847b08f41b649b9821606ba25ac20d0b41119e25a846685ff0bfc4ab497b86021dfa493c4b708cd1206275839109010bde0178136825304a417b446d8082010c23645558aaa14ea2cfc2db1221165e09383de823301cc05381188b2b25ec06a45738186032a262c0c301ee26e224cc927033512062298480883b0d6420e83e0862f126426283168547))) (q (ReplayFast.packedGroup 6 0x1d425045c18fe20524425446f82a21f6a006c00d08de1fac0b088448b7f211c0a3886a898f03dc26345b3942e25cc1f5847c8b57118437c45a7808207cc03641af815e040c0d745658aca22240b088468b0b203c447815510d915960ad815510cd158e4e289870f49157e40d888e89fb2274407814910d90b4e16988151142052443844af89fa12ba2aec15700b101ee03d81830255156e12480828a7b03e407b80ef10a91436020806c89fb13f40a181410f9913f641181550fa111ce2378473029e052c3ed42a7852a0a9a27dc1590ed913b6407878f0f7512d625a87f701421e9a1fdc3d907f5138e43f87ff02aa2172265c149029a2032263c0fd01e2209a25ec7f710a6058c44d44b5814e028c3ce43f187e21d4a130c261071d115e22b896e89630fdc1b0c3610d7512be3e7882902922082252c143138902a605280a90f35036606080d8893303dc24c80ce894721d40a4881e89432884048447d8d860994373415d82ba11f2074c0c701d1123612182470fa5112e05b838e8853112c21444858b4a25e44ca447d80ea04520f1c8bf03c6233223dc997011511ce424887902921fba237c46f02b605140ab87dc88df00340a181410fc1044606981110282051c3f340d388de0444069446f8fd621140b1887c865b091c14b832c85e707ac0f688ae802300443d882f288db0d1c1c74207889e00f608480bb040d002e01e800a88bb07bc01480f91335104606084cc881f042c1ea411182860442205c40b08221acc3c6840f0f29116602081f700d9112e2258403080e1c2a225c711081a1c32214c7170e2a1004387441188222804355441188221a9a0cec7c1033a086410f87b8833b06743d7442384361efa205c4230816102420287888847108c35784010d51108e20384030d490b8621187330e460b8437a442388461b74177871a88470ba417286d88843213c0a487f4883f01ac03383d484ab09541b884928827108c22743bf88e211621dcc06912a10bee17d83ef07f21cda1d5c0f5066a0e9c1e441a1852606843c282d084470b5411143998e321b5c17286da872703140aa811486c31cec13286de865b078c23e430582960a4c06d40e189f224fc0fb81d1065a12dc23683b507260384083830500160e021a9c35306250ac60fd82b086b71c9416a86fc86b303140ab81128017002c4af41a5801606921abc00b0e110d3e0058858865f002c4b043298016257218bc00b0cb50ab600582ac8173002c05c430580160d5a181c00b124506ae00581aa8047002c011406d801601b217dc73f05ef0fc439a42f38f86086c45b42e389f613ca16bc00b06961752169c5bf02c2053c42e42d181e6035215bc06b06d20c8a0e3c2ed038d0aa60578a1e84cf03bc133429b8186163a146c33313b1016e1a1805a83a70bd40e9428b82d626c213dc3110b0909c60f3832884d3002c1a782010171099e06080ca84c70a742e6423d82c603bc06083a903d2138a0b3c23d1142228c0b387fe847b08f447b814f103908f60a981511029088e289856f04fe1b3423d82b6844308841f583e70cbd088632983f50cf1084606389a70bad0826057838c840f002c4cf41e98a4a160c0488005064906e60f4824313b9064e0a8819a8253026c25f82fb0ef50326154853d01b5017e0bf829a80bb03d406b405b8762011400f832e80b30a4c2bd40338faa20c41248838805f207c47c82491189002e005802f0c8500c624b8a06805f18fc012805b00b2017402f863507ea18b2012c50f0b81004646a87bb043e22ba005c00b0c7d003e143883c8017084400884ab0016099424b84c704f616c2005c011098204a400581930bf1002e00884970016084400782710bed003e0088497042200940078620804b04a425382110022125c01780310066183c10582d10479003e16a820a8017003c14780110016009410385df0c0e180c16b8209130217442e785a90aba158c2ff827f0442099c134860d03721164239828b01920a32110c00b04421832103c0110946183c2af8626801f00441118263001e128c13282070c39003e13182230016180c007860084c704a4005803304c6181c2f983ef1272182a131c61f002212ac017803105de081c3c0826305a208dc2fc42238252004426081930bf2004410882650c3e081e008849709560d6c17b85dc8327002c02c802f00620174253820f04f208e2094c9650c51004600881930cb9004610881290bf2064c32c801105b21842008c207096200440c984ed12de12142e885a904460d8422e8614844725bc2e8855d0022081c250822303721842138c5f5041504a600884a10252084413885ab0c2109c6138862082530044005812905d21812094c4a5001604a42d3860282530bbc1798621041e187c2f1812907e218ca008c0110c7909c625285a68327064c31e4211801618120c9c3f900230e1c314400f89ae0b8a005c611001e18e431f85f9037211440c9800b00b6016402e805f05b225bc2e885cf0b9216a42b189031446117423782710c3e00444cc821084e313b426b827d09fa0e64146400f801600bc0078031041a09c431e863905a618a425385d304720b44131863f092a12ac4b785d105ef167426342d392ca18fa13dc513121a1842108c4f70c75074e108895b1202074c3c185b284c30d441b6419d843a22b2088c15d02aa) (q (ReplayFast.packedGroup 6 0xc5c23084a2806b1844157402f8982003c1a589a3005e04cc21a80bd03e60d4430685a306da04a448f402f8982003c1a589a3086a18440c88131058202b2013c4c1001e0d2c0ab80bd020e169c01f832907620ebc4d18351004e1b440178275097e246c04c824b08f60a843b08136805f009c36884c1001e0d2c4d18351075e0f740ab89d30a2208bc112877502ce17f2013c4c1001e0d2c4d18351075e0f740ab89d30a22041c01f82d7076211ac05e85a7062e04fc2b08275042e02240138171005e1bec23886170bf61d0a013c00f09820d2c4d1835107620ebc2b0827505b60894044822f042e038c09f815713a61444083803f05ae07e40ef80bd0b4e0c5c194835f0eea00d4017850704de0b8c0138425066e10fc18e82e1014e1f120abc3b1075e1304007834b13460d442ee827502ae1dcc27f84c282af177413a82db02ae0c2a136c2dd04da0c2a0abc0e30ac2251418341498aca055a0a0c7850821044608887f302922132088c14302821f92069c11101a610840a6846e860b16940f4853a85c71f1c3c7881885870fc41bd84e2855f119c25a89888327028c0c9425b89560b8a0c7c0f7031d08e622385de83e707cc2f24111821e0442109c49b08ad08460788304839b051402440d981de03620dbc17d0421063e053851e82bf235c447815f11c1055e40587df02ae1fb2054c28f0ba9020e44a88610292201a023c55b11ad00be40f87cb005e020a007c4e5001d006e21f8692801f0f4c1e8804709821b3c26f801b068a112c1b2813106d602241af8427094e15c4054800f0762063a007c3a1001e0eec0e183750426124a054c3ad031d003e1f8857108e6003a00dca25008e0f4c367813709be109c1c4801b05b6048c09282c3058202a4005837b06ee1dd404e851b039a096a054c42706be02a40b3860e8153109c1d7837905a624d42d980a88037006c1a4400f915e178c00788cc815b18342d1404789ca02b4099804712e20fa421583d1008e02b42608345089606dc1bb809b06be02240c7c5b3031d06de26083d1015a10d4225804707d210ac0c883b106ca15841af84c1068a04fc26580890726063e44e84250a79011e26080ad0696112c1b281b702660fa41f38047031e0ddc0c483ba831f12ec0c783b1070106de26084370a2102b61f48435026e02b40b88610815b0fa426f84c1098e04dc05d85ff06a210d43b9842b027e065407183b1091e0e0448d84b7098202ec2ff83db062a12a4243835f09da16cc37d82db047206dc494845b015a0e6415740ad815a1bb222dc49508b5131e1f484c702ee04da263c4df07d21dcc21a842b027e130409b80bb02e617fc1af826f09da18342638393126e168a110c2210cae19fc1f7867087d30fa40c2817d0c230ddc1dd43e9824204bc09884df086a04fc1f4860f8a0e09bc21f87790ec9183648283ba8bef235c43682931199178e436848310790f9e260851087330b841cc874907ce1d721c9c4c108fa1b242018a16825701d41c940ad815a0f9c1fa86f0815b1bbc1f786f2815304ac05487bb101e227427680ad07e6147a056c8cd107a235c056886c8b6b07b42ea45a3898e0b7229ec88f107a236c18c88d88a0f1ffc3c787a88997224c42188e711fa03e418c826f068a23ea137c81d0f1e1f2212dc4870916096a136c26f04da01b21f8c3f110fe21740ac88a2897b02cc2eb43f187e205040a38872896b05440a687e8810b029c042446790ba228c0b187fe84ab09542da4439887212f2054c0a9096910e626589f110d5109607b80fd107d0fc6428814d1125019603284df0b6d0b1629e89f2857724cc44f428385060fc2032c42500ca138426084df08720d2c21684bb0a0e0b7c2258373021e119c4d082c501121b2c2d182df0bf60aea2e0c0a3014e1e7a032c4df0982019425d842d12e217fc21c85e3003617041a4c2dd0692131a2f1c507058217064ed85e28b47185c38285a30ebd12be35086b107f21a6a21cc42509be0d2c4bf840f12e214141bd843909820d142fb84af0b820e7c305c7410c031d1c1f5873e8b6713042d945ef8c1a238a141c5ef106a0a0c41744398c0210e409b8389137102a605580a8894f182c09c423b894e08ea306c8bd08c2236a305c13701120b721edc48707b5181e36182d90e090bee17d87470e7a0fb43ad45a38b461cb2300c4250c0117063fd85c1028605043f14605907a0e7c46c46038c061a8c34f86968c071ab434c86ad07de1a7222ac45511c5180626080650bff0d2c1c742bb8e4e1d1c35e82bb0e8517f634786930bf70fd41f3875a8bf322640ab88768bef1a3c34a83ef0d2117d60bf8776811701e404545f391a6225c0a688648bdf0fc41448285114915b62f587390ada1cd22f5c5eb0bdb1d941fc87408bd70fcc1fb87468bcb093413c45e3827a04ec2efc10b138d1776127891a8b7f041c074453d8b7e05340a0888c80af015c20744c3845e24b222dc4710986116a263c351116908ce49482a08453089c11884928257131c29e4015845208ca009c015002604aa1f8c8a7118e0a1c41b43e9869e0fdc1f4875a869f0fc43b2405780d6015c1a745d581fa252a01ac03b007200d4402453d8a7a208c079882c8b87170c0a2814110cd170e444814b108d009e014802b004e1e8200dc01b13e911ce34382650d090036239800c8943) (ReplayFast.packedGroup 6 0x90425e880e8203238c19e80bb009221b421d8521111e261406183d90fb214a41d1854111b60d04080813f02e2045403a880e820304144d4801f04dd033e1cd88cd02022614447815d019e0a1409788d482bb0e6c1de843b113a113c073838107760f2c2a64101877a10ec295854b0202227422780e70775040646681bd0f760e6c21d85330b260404471852f0aa201244368103016a05741a6832f08b2077c0fe88bd115e00e4143861b03c2236410b83691365057646681bd0f760124436839b087614cc2c9810111c6166429785510a521504026835d0742148444780c3016a0124436810308760d34224832f08b223840fe88bd07b20fec457835f0376057440741bd873610ec2998593020214ac2a585990a5e154428e81bd009a029c050835d113a203c224837711c20e8c46d41bd91c60d34040804910da10ec1dd889d0206112405d832f0772116447081fd111e22f41ec88af07f613a41fe8287037a0d8c10f8212877700040cd43b9869a040c05d832f08b207f445e88af050e0784097801087570e842af4141814e028c3dd8769101d01260a08048871b04cc46a42af825a1eea0a0c44911c2113446f83a5028220f407a81630719050622488e1089a237c21d88db066a20f41d2839b055d012644e80010092111446f837311b620f41d380f48093227447083ab101e0eb421d8049028220f21d6c3a904f50eae0788001040215244b48395073327143dd439581e208042a485350146000441e89d50b4a18141d481db11b50e4e1158138871b0ddc407438987b201cc509419791be000441e8389101e028c0cb4389830a05f4470829f90da0e9407a419791be047c14f883d073604c446a84430002065c4e0886d0302113c088429f91be110c07f80010f76029c0cd854912d20a7c4e2880e853f15344b5817d10da0eac13dc37711b50126000804884a303c4000883d04a2238421f89d5033618142a4853508220e841d4827b11b509461a58001088a286411fc5490a6a26442d241a38146021e005880e8003065c00084fd10da0534128404f86fe236a000c087000220f446f88e10882065c227839b0e81000604388df0886021c46f80010766236c41e802901ce0cd401d8379009e1df2073c0a302a1013e0438001074220f446f839b009d00061bd808711be0e0409f81a301ce041441e80ed0002203c051814f11ae0a7c0f18443047d0e0619a82f586e6236a11fc02906f21df20d1c0c70345021e04389bd0347223c0a1815186f6203a043c38111ae0e24083813f11c205440a3880f111e031c2de894f0ab20a7c0d187bb014e021a0d1c077084e0bd44e84087907a078c47088cd0f7600a446d803b06f210fc0d1877d0a9608fc19b8333115e238c04388d887130e0446b813f0da6017c1d7888f028e23821c0c14502a6223c4de88e086f303dc41e436b887e2382191c36913ed080621f819283ef0d7c1008203119a07f445781f7117a0c8c46c83630f7606ec2a8852f107a18144dd41bb8ed2085c0d881bb10790c8e1af806b064509461bd88e0817b0a142ca4089924a0b6c04482c71292094416d820f017a168213cc1230b8d022604482db041e174a05ec1f9099202f413c435d87360f121acc04d03350d4615a835881ab031414b80d48693058414b8915136d0cb650a83b8865703041cf80cc865300fc4614027924e010c0134315870a0cfa183c5fd1226059a07ac0f5018216941cd898c838f0e540e342d785ae1caa17bc2e90dc9071e26d845309a2071a177c6e505de1c7a178c35d07c90bb617889ac85cb0fe439d42a78dc20bb438e414b81e2052a135c0f3054d073e22686d0834312e40e7414b829606820f6c1ed04d50b8e05585b482cf059c25742a783ca0a9a157c0c1034d08de05e834b0651004e1e7801283c70abc0f141c1838208da121c5c30bf2214a007c00f00c908d611a82e283bb029419641db86d20cfa0ebc46303ad00860ee802103b508d612182e4819303cc064422b845608d424940c985260322172c24710050b8e45c880885c304341ea42d9942e1d62013c927137e0cac01341cf839e11dc23442d785ca1c7a169c8ef10de0e9447842d189b60a042dd42c388fa1d8a12fc0a104bd0abe0f281ed11790a863a7872905aa1c0208dc5290a82046a137c30313c509b605d838c832b0e1c2324167832a059a0c7c151031d091606189e70ae5055e0a18156845f028409589ab12cd089614982d084431a2434a82d50d1507460e888b3084623420f9c0f1033107460e887b7043e22aa0e8c21d04321eb20cac3f507ee1a5a0c8c4071439059e34e83f30d45055e05184a082531c0c16c86c082231d9439682d50e0902b62468833048a1f5a04cc5fb0c01020e1c3876909660e02013c1d10045004e2138013004e1cfc3a3838705ed009e009802701060fd43ad4083870e01561f783ed0e7900d6175872e805f182c2fd80278eca0fbc3a94013884e003c3b58745001e0fbc1fa8790801f004c36884c1001e274c2888027084e00d41bd802e806b004c368800f004e184421389d309821444017c2d30bf9004e0078027086a18445018194801f1304007834b1346137c00988ff053225d2009c027005e1b44260800f06961dcc21380bd03e624fc2fe8035075a0dec04180990582004c02a826c81330b0c08882210df6)))) (q (q (ReplayFast.packedGroup 6 0x107c1d080130202120a024c52b130a20f2023c86d01e60a9446b85f7139a0892015c02b06ee00b2015c02b113a004407e880f02ae2272015c011027e00fc0ae886d008e203c0bc817711ae089429b852b0a8600ac3dd813311aa0a6c41e402b82ba043c0154047802200fc43680f3054a01d402387bb009223840bd85f704bd012601f886d07b208ba023c03f10da03cc152813f0266235441e82850b2a09142fb83d902f62382016c02d000e1dc4502802d000e04843b8402d91b600440ef813f06be011c01f889d01fa0124447817d0302203c47080a3087e1e3c01687bb06d22362024c03f113a004407e835f03be0124035843f088623844bf88de80d700fc44e813f02321eec016805386462362016c03b005a0ccc18e4049821e00fc44e8007014e039c3dd88e106ca10fc1ec83e10ea5011e46d8011027e21b40798047113a012444780c500a615d44704053913a0124447815110da1784436800707420e9c20f88de809322744368011054a077c09f804911c206140c3880f0bee028c2ea4049913a065c00880f3027e10fc1d48049101e060c46b819f04210126033806b000e080411f883c808f004443680f311b60a9409f8047101e0124447816d02de17dc47083a901b614ec29289c5055d0126023880f10da0d7c46d8011027e031403a804902f6235c112853712c6150c4f08351071a1eea024c80f00ea004443680f302bd011e008886d01e60d7c46d82a5027e05e40bb816b11c217dc44783a9018a036c29b854300561eec19188d9063220f2015c88f00e603a2008c8cd03f6080c023832308aa23640248011113a238c031806b00ce0c0c45e813f000e014c1c7835f0056236c187831b064d00ae4668203008e07ec0358063027e004444e8049115e00ac0338303117a00e40ef837306ee2384407843f01460de418e405383f6080c22a804900c6238c0ef84c1070e12cc139808b02821da4447880f130e148c2bb84748093238c003833b066e236446d834506220652023c8cd002222740fd88af0056018c0358067060622f401c820311c61eec023804900e223840c3818d111e203c029833705e9014e05381df00a625a42524071919a004444e87bb014e07ec457802b00c601ac0338303117a00e410188e303be04fc03888df026e011c008889d0f76029c033817f04a221b2023c011113a1eec0fd88af0056018c0358067060622f40d8820311c6077c09f88d7008e203c08a83790119045619b827a811b029c45e80390a2901c607f833d08820c72023c0a7117a00e44718071049226dc29185530afa072c147829708be17bc436805b11be03fc1cb401180c601ac0338303117a07ec09f808d02d604b40b6812f101e1eec0088046811b057401f886d00c601ac0338303117a04fc447812b026620f43dd80ef00e606bc470808d07b2203c08a81770a8a235c29c80d4835f00fc436817902f6203c46b80a1069104ae447803f10da07ec457806300d6019c18188bd027e235441e82890b2a099c14b852911ae15040bd817711c2203c1ec812a82bf13ec470415d807e21b4060883c81f720f4198834b068e0d0446f88d9073a236c07d830f07460c94089c98b0b01040614288d481d3223c470815f13bd00fe0818007007e05cc367403f800e06bc407883d0206235c01f815d027e05a40ba888f11c2030c03a808d11aa0ad408985450a8e14b4292829b119a01d404a8249139622f206ec1030d9d02364478075018604fc09987bb01420f6408a85470a4a158a01fc103000e00fc0b486ce807f023446b803f000e223c0ad810101d20b244aa82cf0916124410a815d02ea037413b8023091e0c44099836d0ee105760818117800e1b3a080c103000e1b3c46b800702ea038c470850902021d343b3840d140a1d4a080c1010ea21004483875c8203100c20382e90e961b8c178825c81d3001c345872d02ea038c47085090e52101c39840cf85de1d72024c3791139001e0038049113a20f407d80ce80930de4003c04910da10ec00388df020e040444e8001022e223c4de88e102ba203c05181930a92152c4b4852b037605fc46b81bd01d2024c4e2809104921eec00188bd02620a7441e88d50b1e23320dec04910da045c44781bb02fe235c080889d023e001c46f89bd11c210ec000815d101e064c2a4859b12d2028c1d080e301261c6420c41bb809221b400388df022e223c4de88e10202227421d800102ba203c0c985490b3625a40d680c7020e253c2ac83a111b6271414684150f7623641eb83690c0505760be83710be2106c1c28602822f040444e8001009221b400388df0876043c22288e107b20414407815d0312235c20e809b03760eec2a485410b36045c17b84168377227405387bb009221b40c488d7021e10741c2837106fa05044ab822b11aa0ad4395415d800e237c024886d020e10ec080889d000211144708105101e002c0ef83d9021e0dc420e838506ee0df42f385e90d32236c0fb88e3066e0c74053814107261eea082c0a3133a064a080c007019f113446f4007907a0ef4024886d08760e6c0678105000e2274227800101ce0e04363880101860eaa003c0cf07360ef4024886d007e10ec22488e1040e238c19e810107421f641ae888f0b22162c063805f02d2155c29585cd04c6235c14788bd03ce033400381c90afa) (q (ReplayFast.packedGroup 6 0x28c3e188d5102608b403c8253049611ea06ac24101fa0354460829503ca176c2a681f30156028c46a80b11025035612089b5049a085c0f6800081a323940f281ef118211e447940c981460dec40940c5827e05dc0b588e911220a5c06a8555037102f619a833911da0c44475404f83f2013a05cc34b089a103a043c31106ea0d9c0ec81b5010d02ce2958984815316341ae400782d2001a04ac4bb12490236467850111a5022e1ff80e10815021e1b78492810302cc12a407181c60a8a036c275000101160228236807b011401e406b808a09a202ec04506ad014e022831680a30114156404f808a02e2025c0450355008e0228022809301b4022c0490c6e011432040498c5e19041fc83850c55011e161897307d60b62022c3f50c5d010e27084f8808300942b68431005d00b6016890f022100b601680410d7210ec021876b0e0e011c2138299007e0a8437482210e8e0b9c25684090722012421680448093088424f8511061613543cc84ee808f10ec2b6404592720e0c4a98320808700b41c3873d07e61d1a020c02d0e5d00fe21784d8805b006c16a802d06b60e14088803987ea1c9a016c01b05aa0fe4393401b8dfe1c1c00d838507ea044200dc6ff0e0e0fe41ad40139132202c0a18888801705840ee4007818e24c2001c0390b890006000889d007e21b40018007111e0564470837b0b09001e000889d007e21b4001801311c2058c40780af107a001c005801b073626e446f401b8002227401f886d0006004c4708163101e20f4060800702ca235c15488cd0516095c45e829501e603342948535075a0362009c001113a20f4009837311b600fc436800b039e237c19a83a707360f1a009c00102ba2272001c001113a00fc436800311be006c1d388db0026010a00dc83d0002227400188df007e03d44364013907a000c46f8001113a00fc14f400380022274085800b022d0006009843f11c20dec40780030f7600043c780010016001c1af81668007002c0018001000e0dec00d88e0800720f440780a306f2000401688e1040210fc2a489690122000c36383230c0900b6020888f107a00b446f89bd10da203c051837900020c8c46c89c306550106087800b0002001c183402d8002002c00384430d2500ae29389868027001c000800b0d25004629f85350b2615241ac83c8801700ac44e800b0022065c44740118026203c015889d00221eec053800b11be00b443680f1027e03141bb88db0ace205a008c011008214fc2c9800b11be00ac44e802d10da03c419188d90672110c1e44041805a21b409f8046802300b4436800b11be004c40783a5074e013c470400b808200ac44e802d10da03c4009880f002204fc005810d107a233402288d700b214dc29a852b0a92286c3dd832306562362022c013101e00ac44e818d06d50106016886d0026203c008813f0016043441e88cd0082016446b83770b4a063446d83a911c10106016886d107a0304466802b113a14dc29a852b0a92163c46a8041014e1eec1918131111e18144c74041805a21b40608013101e00ac44e814b0556235c0c1888e805b20f4009880f031623840c488d702fa223c015889d008200b402288df08820732022c02b113a004408381a2805b0104015802d11390106009880f02fa223c2a5852b0082261446f40418026203c00881070015004e015889d0082223c009817f10da061c470839500562274020888f0026061c470817f10da03c4100854912d204fc1cc401380562274020888f002621b40c088e1107a011446a811f000e10fc088404582621eec21f818e802700ac44e813f01e2028c0cc85490a6a03440098011107a15ec147887b0bed004e020888f0056004a020c83d0056227407b8156805b04fc50c402b827e00fc436802b11c205ec46b802d117a0a5c02085230a7215ec41e4041827e00ac470817902de223c0bd88d7005a22f4407824900ea0252016c02d11be0104008834b034900b6016803f10da0e9c46d802b00870dcc470402d805623840bd88d702f2203c0228043008200b2021c04300220692021c13f007e21b401588e102de223c062804311be017429d8583068e0d0446c828d11b50116015843511c1010e01588e102f6235c0bc880f0022042c1a580bb00da143445e8259049210d4304402b802200ac46f810b010e00ac46f803f10da004402283a911b6010c1a181a4808b00ac46f834b0022069401f886d027e010c46d80450a76011e2d2883c808b14942c189c5051a014c3dd402b807e21b41d2802b027e223c062805d009214da015c03f10da0e9409f816b101e00ac0258051008a042441e88cd03c6169411e81ef05e614ec46d88e3036614944e481d6805700fc43683a500562334084804582da235c0b5880f007e21b41d283bd07fe004441e80c1017603ec036850d065200b645e825904921822015c16d11ae00fc436813f01910046008803f008d0046015888f0022004e0cb889c802300ac447802d002204fc0038121008a1eec098883d11aa0a14009886d02fe06041d8850908522382023c86d0056223c00882a5027e05b409785f7107a02f446a404581020114023886c808b00ac447811d005a00440ef813f007e05f4022889d0b8202a2023c02b111e00440ef813f01a201ac0b6815d008d01ae033889d014e0942009c007107a) (ReplayFast.packedGroup 6 0x21bc42080ef0182002c4778009000a227c04f80c911e20b4c266814d0021001600588ef000621bc0138009000621bc014802b102602840aa80050f8500ae004804d001623bc001886f108203041cd803b034d00a600588ef000621bc07a88408013002c4778841073600f4001800b11de21bc00488ed074e204c4208045060a0aec05d80c101de00dc28c802b11d6044c14640098052002c47783730011011601e8029001623bc420800310de0f0419a83c311da12141b989f8807b002c477802900770dec004402b868e077c0688109009100a600588ef108200a41cd800b11de000c4378841018203bc0d380cd090a0ce419e8335017a14a409f88eb11e623b41b3853506ea0364147808711820a5c14a88e911ca020401e82ba8053002c477800310de009e16983a70165002e014800b004e227c02b843b000621bc42080c101de066c2a485350b4a111447883a9132623b418a88ea805300ac013c44d0017009c09c81cf004e2244001886f108203bc00588e902ee05ec40988f107b211fc1d080b880170d2c05d810b0092000c437884101de00a4022805106060ac400088c1116e002c06288128053077c001886f108203bc472855d05262732013c029025a1f0c01383a1000621bc42080c101de28941af890b01ae14dc4b189e1102605ac1bd85870bf900a601383a11082000c437889f0056121401d80290f860da40294029800621bc42080c101de00a406b403b944a009a015c89f000621bc15d814d00f1009e013802b017608e2015c89f01920dec00182bb06960b84472800310de210406089d703e625b402c85490a6a15ec147829503e22302014c5350a92286a013c8f1000621bc01488ed0752009a014c0b91082000c437889f027a053421f80291382028c015402990820e7c0ed88ea804f23c4420800310de02e444f814d087e1214349878b02420fbc3c34009887a23c2003c1590711001609688908007001400380a9089e00240018740800b00240018005000e227c01480270b7e21044f2889080570ddc409402789ca00a40048003000a001c44f87411082015c24c86c712da030c11985f51121000e003889f015223c421f8005007623bc083800306960f52001c03b11de138401d88ef000e227c02b8003009e00a442080f7033615242a589690a5600ac013831100a70e7c47540278ab200a40028a0b004e01bc04b8091102500ae003889f108203dc1a18005003e02fc4f1802b0195013e0148005000e227c2df805b1082224427089bf098a00ae272892912d9000e4768007113e015c01d88ef00521384479833700d6000a014c005000e227c05488f1027e051c3bb8890800700ec4778005000e227c0cd854d000616fc0154003820e001c44f828f0006139c02988e505c60002001c8f3108200a422e800311ca0a74460403b87362102002c03b11de001c44f80ff074202a44788441009e23ac19c83c912d6153400288ed06ee064c409404f800e013c1b4813c809f001419f88ec800b001c44f803b11de03fc05488f108820e8419a83c90b12162c0d68963051a0c94475830d000a0d1c18f889f06be0da404287c28077001c44f80a911e201ac21f807500f60ec44768007113e02a4478803b027e017c44881051026013c05580a711aa1f0c1b8837d013608a40418274809f01d41d888ed00f6013c01d405f80ea0ec4476807b0076001c44f817d1026028c027403b8076001c44f80a911e21a4c4fe8153028e23a444884e10162017c3b088f3000223941478337015615a203dc029108101d600380a9089e001c44f805708760e8405488f107620f34476804f0056031c3b0807513fa054c1b884bd11d2106c24e807a80eb001c44f884101ee041c02b843b033604f42a480b7035a012414682b711d5013e08383b111da0e84027806b800e036c44f40578156029c05188d50f86204c1c280d4809f04fc003889f015223c40cd85490a9e25a42cd841507b222440bf817d11d2204c0f48093066e091c070402b800e04e2004c007113e02a421f88f0800f001c06e8009000e05a406e4007809e001c47780a900562244420812d07361f0c1c2873506c623ac1a389a4805702a4478800711de2104087802a809f001c47780a911e21484448884100570f7c1cd83d90e7d0026448800711de02a4478813f02e2204c03a88911082030c4c283d913cd001e2268057000e037c0e7400786960cbc05a80071122015c1d883a1020603940b8817311d221044098075027e02ec1a588ed0056000412380a5011e002429183370a5a23cc01e81fd11ca204445b402b91da07fc03585a7009e11ac47288f3118225b414885aa801300a4409807503be00ec048802b0a46002428b80f911ca080c0ff81f511e608d413888c0816b015c07181ce80af148409d80b500ad038646a805311e502a6054817508920372054c89f0152038422188ee81c326f409c40a9815202ce1b988ec815325fc4778335113e03fc01d80a9019221040708a111122039c0cd80b30a95039e09f81450da623a2070c8410052227c47780ff0efa034647281eb01a222da054c3af11de0ecc476889f0192110c42088ef066a227c07f83a10151036e07b884081ab1da411382310ee9027e0518813087e01e61bd88f080b3239407e896d01aa23a402c85350a9207cc2bf809f0156))) (q (ReplayFast.packedGroup 6 0x1b34381400980ba00a41c287528007001c013875d0956004c00b849700120bac02482f700161c0c001827f0d9a08342e885cf0b921674481873f12f61d5c27b848107fe1d2c07183b68013002401380070eba004c00b84eb0f3223d439f80190e3e135c50682810579006600b80270026001c3ae80090956125c00c8703041615e426782230dca134c10285b10efe1d5a004c0270026001c3ae82df00421d2c255801f002e125c00480190416096c2bc86e507fe134c1808757011606840254009800e0c24004802e8043009c00b84d51276006e2ec82230e05001e0128007002e007c218800b0026125c01686ff09e6281c2e486e11232248435e80210da9001e00f89eb121e004c00b801b000e0fd43a6401b802e243c24b83f50d9a1c12003c017121e004c2e783f500361c84003875e8037007c218800b121e005c38289fb0035004e013872b002e243c0094027803e00c401383850e8100c61f58016804f0fbc00b4025805e0e1400fc01f05f5008e1fa874880430b7c4bb40178046005c029801c802f005c011802e802f0084011801706aa1d3c3b78765128617642b7891d07c62424005810f006a009a011c025004500ae487875b07da0e1400e40218042109c3ad40278e5e1c1c01682b8804300843b28025870a01543a3402187ae026200bc025005e243c27a80210a0a25dc00b85868047243c3ad40218ede00942b6401f921e15b200ec01f003a15b200fc73d07de1cd200ec90f0e6d006e39680310dcd006616a801a802f14041f34015870a0f9a009c0390e59000626080008023130401b400f898200f2006c38700d500161c5806a80030004012800d0dce1ba400283f70dbd003603780250ee20016002842d13fd0016012802e8003090400080050b5a09d2000c241000a09d400680010a1e049c27f8046801b00141208975009e09d417f827901ca0004287892f05b60b2c280802b00be04d2002c00d0002143c120800505fe1bac00882db0a02009c09682ca800b01ac0028015001e000400289770a0226bc00940158482000428785b2801f01ac00282410002143c09385b2801b01ac00280010a1e09040068501001e0b0c00a89ff0b6500561b083f712e5004e000850f048225cc25882c2801f000400684ff124a143c2cf8770801b00340028041001e013c4e98946801f25dc03580010a1e0904007400d808a004c00b800c802709044ac806b000a0994027801312aa0b2c4b986b50d6e13ac13e842d06fe10cc36085b90d7e071c3624013809e0004120813f00ee01ac00282650a1e175c1bf843300c6004c16380270b72075435f86b710be1b12009c12700d6003e16d85b2800b011409f80010a1e003c06e82410002143c0098501008a04fc00786eb09fe013c159890b003e0b04099801d0042058c0ac80190fda20ac10480af013a001400a828711010086412884710d21e8c061898507b201cc08d4019827e058c0ac87ed041202bc04e8005003207540ac888b110610f414a86f6803b04fc435888d1076237400e8209015e02744c280050032005429881d5115a15ac45d828704d5007e00080450026003c120850f0a0204fc00886eb003e01641368911038a0a0c01084050046007403b813a80472444096819d0d9500860948712803f140416f850f10ca0144046816302b20184404892b110d0076435888d02aa2032007c00100261404022813f0482003c1628439058201dc09e400f809e011409f8241001e01dc0db8136801f011409f804f0002004c27f85010a1e01ac010800f05820afc00e83b50682268409b401d8a1e090407580ed09ba01a4033801f003a07544f1832c804304e400bc1270045004e02280010a1e008400b805b0025005e010804f008a04fc1208017097a090a011c0010a1e00ba00bc9d301d603b403080168043011409f824100420a2c1bd803a8043015c0278045027e00840a489d312f90086000850f009e04bc0968123024a0b1c0118045048201ac05d806d08da0c4404a8a150b7210cc0e1802100ca00cc365804d03a20e6c153406d817601b424384890a160dcc189406d84c20d041a9877080a304fc46988650be6058c4e74001804a16dc0008241085a01b402883eb007901b62168a090a06011e49287708003000412080470b8e0b0a023c24100da282428189250e7210b41a74001848201d40008127008e02243b8407584ea02240938770806702b4019406f885a0bf2035c06b0e8900de0278511006d01ae3b583f50ec60e14172876a80230b6c008405f849e01da00bc0170139014e3a383f30ec900464978010802b006403f8015037d001e2288006806f014401e827500a60002009c013006e01ac43b404f80be0be4012804f005d01ae009803702b61fda02fc02500b7049c01740598c0e1d9202bc127009d014e1f582c280a325cc036404f929a0b3a026c04d009e1ed410c87aa809f087c10e88a8809b22c4467821b0f79001e1c8800680930b5c3ae40458082002a01ec27505b2000201dc2fd015e027403e82ce806f053c0a287ec800b221446487b311960014431402b81a6002a014c1910e96100c3a8400b8d1e002c34783850d260fd434a4027858e0702008c20f059a04b42cb820f04760bea005c69507f21a32004c1a90825000e16e86b90005001e27882d0800b0e9400340038006) (q (ReplayFast.packedGroup 3 0xac2f54003801a0072000c01f000624240018007001200040138017092e1d74255800b0e3e135c09485790b5e033a005c003000e002400f89ed070a0042004c0030002007c00a8003003e242400580070006000401380170eba1b04381800f121a17442e485a912060bb438f81d30eae0efc3aa40078006022400f4003800e007c0018013002e00fc00582eb0b0e0ffc016825a800f001c00487670046005a004c90f0007001c00f8015000e009c00980170006002400d80270eba24ec4a084d50eae010c3a54009800e009c3ae8013003e005c24b82eb00920bdc0058009003213dc2e5875700e21d2a00cc5d90a26) (ReplayFast.packedGroup 1 0x1000a0024003800107ee000a003c0070e8d0026000800d0bda0072003c0010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14742 : (runProg 6 (evenMask 217) (s14742,get4 s14742 0) p14742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s14742 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6958 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u68 Z1015 68),Z2402,Z4194⟩,⟨⟨Z228,Z7308,Z228,Z228⟩,(R u57 Z1248 57),(R u53 Z2732 53),Z4670⟩,⟨(R u4 Z566 4),Z1596,Z3247,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩,⟨Z744,(R u103 Z2029 103),Z3644,(R (R Z5766 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7037 u74 74),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1098,Z2433,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z335 4),(R Z7460 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1389 u89 89) u123 123),(R u53 Z2761 53),(R Z5014 u106 106)⟩,⟨(R u78 Z629 78),(R (R Z1762 u106 106) u114 114),Z3384,(R (R Z5436 u32 32) u96 96)⟩,⟨(R Z783 u32 32),Z2189,Z3763,(R Z6734 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7136 u64 64) u74 74),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1129,Z2461,(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u1 Z389 1),(R Z7596 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1476,Z2859,(R (R Z5119 u32 32) u96 96)⟩,⟨Z706,(R u104 (R u68 Z1851 68) 104),Z3441,(R (R (R Z5610 u32 32) u96 96) u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),Z2247,Z3854,Z6845⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7226 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1181,Z2623,(R Z4586 u106 106)⟩,⟨⟨Z535,(R Z7686 u64 64),Z535,Z535⟩,Z1564,(R u124 (R u122 Z3092 122) 124),(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨Z722,Z1931,Z3548,(R (R Z5633 u32 32) u96 96)⟩,⟨(R u4 Z973 4),(R (R Z2345 u110 110) u125 125),(R Z3935 u106 106),Z6908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6972,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u53 Z1032 53),Z2408,Z4220⟩,⟨⟨(R u78 Z274 78),Z7334,(R u78 Z274 78),(R u78 Z274 78)⟩,Z1305,(R u117 Z2740 117),(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨(R u68 Z589 68),(R Z1602 u96 96),(R (R Z3260 u123 123) u125 125),(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨Z748,(R u104 (R u103 Z2060 103) 104),Z3725,Z5795⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7053 u74 74),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1107,Z2439,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z346 4),Z7503,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R Z1419 u32 32) u60 60),Z2806,Z5028⟩,⟨Z641,(R Z1790 u39 39),Z3412,(R (R Z5512 u32 32) u96 96)⟩,⟨(R u78 Z788 78),Z2207,Z3780,(R Z6792 u64 64)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z7179,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1146,(R u104 Z2489 104),Z4486⟩,⟨⟨Z456,Z7638,Z456,Z456⟩,(R (R Z1496 u89 89) u125 125),(R u104 Z2895 104),(R (R Z5126 u32 32) u96 96)⟩,⟨Z710,(R u68 Z1859 68),Z3469,(R (R (R Z5616 u32 32) u96 96) u106 106)⟩,⟨Z938,(R Z2267 u60 60),Z3873,(R Z6882 u64 64)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7233,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1198,(R (R Z2661 u113 113) u123 123),(R Z4598 u114 114)⟩,⟨⟨Z543,(R Z7740 u64 64),Z543,Z543⟩,Z1568,(R u124 (R Z3103 u123 123) 124),(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨Z732,(R u104 Z1963 104),Z3585,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z982 4),(R u46 Z2350 46),Z4091,(R Z6916 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6991 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u117 Z1064 117),Z2417,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z303 u39 39),(R Z7361 u64 64),(R Z303 u39 39),(R Z303 u39 39)⟩,Z1346,(R u117 Z2751 117),(R (R Z4983 u32 32) u96 96)⟩,⟨Z615,(R u65 Z1689 65),(R (R Z3314 u96 96) u126 126),(R Z5390 u90 90)⟩,⟨Z753,(R u57 Z2086 57),Z3730,Z5819⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7095 u74 74),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1118,Z2443,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u68 Z366 68),Z7522,(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R Z1441 u90 90) u96 96),(R u53 Z2821 53),(R Z5040 u126 126)⟩,⟨(R u78 Z686 78),Z1818,Z3418,(R (R Z5520 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2224,Z3827,(R Z6805 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z7187 u64 64),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1164,(R u57 (R u53 Z2512 53) 57),(R Z4558 u106 106)⟩,⟨⟨Z493,Z7647,Z493,Z493⟩,Z1500,(R (R u57 Z2929 57) u58 58),Z5165⟩,⟨Z714,(R u117 (R u103 Z1900 103) 117),Z3493,(R (R Z5624 u32 32) u96 96)⟩,⟨Z958,(R u124 Z2276 124),Z3877,(R Z6886 u74 74)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7264 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1212,Z2667,Z4624⟩,⟨⟨(R u4 Z551 4),(R Z7767 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1572,(R u57 (R u53 Z3123 53) 57),(R Z5290 u126 126)⟩,⟨Z736,(R u104 (R u103 Z2007 103) 104),Z3593,(R Z5664 u106 106)⟩,⟨(R u68 Z999 68),(R u46 Z2356 46),Z4120,Z6924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7021 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1087,(R Z2426 u39 39),(R Z4278 u90 90)⟩,⟨⟨(R u103 Z323 103),Z7425,(R u103 Z323 103),(R u103 Z323 103)⟩,Z1367,(R u53 Z2756 53),Z4994⟩,⟨(R Z623 u14 14),Z1734,Z3355,(R (R Z5418 u32 32) u96 96)⟩,⟨(R (R Z779 u14 14) u32 32),Z2145,Z3749,(R Z6597 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7109 u74 74),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1125,(R u103 Z2447 103),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R u68 Z377 68),Z7568,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1470,(R u117 Z2845 117),(R (R Z5102 u32 32) u96 96)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R u4 Z1833 4),Z3425,(R (R Z5591 u32 32) u96 96)⟩,⟨Z882,(R Z2240 u123 123),Z3835,Z6826⟩⟩,⟨⟨⟨(R u68 Z164 68),Z7194,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1176,(R Z2582 u58 58),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨Z517,(R Z7666 u64 64),Z517,Z517⟩,Z1518,(R u57 Z3013 57),Z5215⟩,⟨Z718,(R u117 (R u103 Z1911 103) 117),Z3506,(R (R Z5628 u32 32) u96 96)⟩,⟨Z967,(R u46 Z2299 46),Z3882,(R (R Z6900 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7298,(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1233 u96 96),(R u53 Z2721 53),(R Z4644 u126 126)⟩,⟨⟨(R u4 Z560 4),(R Z7796 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1592,(R Z3233 u64 64),(R Z5322 u90 90)⟩,⟨Z740,(R u104 (R u103 Z2011 103) 104),Z3633,(R Z5685 u126 126)⟩,⟨(R u68 Z1008 68),(R u46 Z2365 46),(R (R Z4138 u32 32) u96 96),Z6937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6961,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u68 Z1016 68),Z2404,Z4198⟩,⟨⟨(R Z249 u14 14),Z7320,(R Z249 u14 14),(R Z249 u14 14)⟩,Z1299,(R u53 Z2735 53),Z4672⟩,⟨(R u68 Z577 68),Z1597,Z3257,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨Z745,(R u104 (R u103 Z2057 103) 104),Z3647,(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7038 u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1101,Z2434,Z4374⟩,⟨⟨(R u4 Z339 4),(R Z7487 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R Z1393 u89 89) u123 123),(R u53 Z2762 53),(R (R Z5019 u106 106) u126 126)⟩,⟨(R u78 Z631 78),(R (R Z1764 u106 106) u114 114),Z3385,Z5493⟩,⟨(R (R Z784 u14 14) u32 32),Z2194,Z3775,Z6752⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7171 u64 64) u74 74),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1134,(R u46 Z2467 46),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u1 Z392 1),(R Z7604 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1481,(R (R Z2880 u40 40) u64 64),(R (R Z5120 u32 32) u96 96)⟩,⟨Z707,(R u68 Z1853 68),Z3443,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114)⟩,⟨(R (R Z915 u90 90) u114 114),Z2253,Z3861,(R Z6847 u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z7227,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1182,Z2649,Z4590⟩,⟨⟨Z538,(R Z7687 u64 64),Z538,Z538⟩,Z1565,(R u124 (R u122 Z3093 122) 124),(R (R Z5238 u32 32) u96 96)⟩,⟨Z723,(R u46 Z1942 46),Z3566,(R (R Z5634 u32 32) u96 96)⟩,⟨(R u4 Z976 4),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z4070 u32 32) u96 96),Z6909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6973,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u53 Z1038 53),Z2411,Z4222⟩,⟨⟨Z277,Z7338,Z277,Z277⟩,(R Z1310 u58 58),(R u117 Z2741 117),(R (R Z4966 u32 32) u96 96)⟩,⟨(R u68 Z590 68),(R Z1603 u96 96),(R (R Z3263 u123 123) u125 125),(R Z5382 u90 90)⟩,⟨Z749,(R u104 (R u103 Z2064 103) 104),Z3726,(R Z5800 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7056 u74 74),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1110,Z2440,(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u4 Z351 4),Z7507,(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R Z1420 u32 32) u60 60),(R u53 Z2808 53),Z5029⟩,⟨Z651,(R u103 Z1803 103),Z3413,(R (R Z5513 u32 32) u96 96)⟩,⟨(R u78 Z797 78),Z2212,Z3795,Z6797⟩⟩,⟨⟨⟨(R u4 Z153 4),Z7180,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1158,(R u104 Z2497 104),(R Z4490 u114 114)⟩,⟨⟨(R Z461 u14 14),Z7640,(R Z461 u14 14),(R Z461 u14 14)⟩,(R Z1497 u125 125),(R u104 Z2904 104),(R Z5149 u106 106)⟩,⟨Z711,(R u104 (R u68 Z1862 68) 104),Z3470,(R (R Z5617 u32 32) u96 96)⟩,⟨Z940,(R Z2268 u60 60),Z3874,(R Z6883 u64 64)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7235,(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1203 u32 32),(R (R Z2663 u113 113) u123 123),(R Z4614 u126 126)⟩,⟨⟨Z544,(R Z7747 u64 64),Z544,Z544⟩,Z1569,(R u57 (R u53 Z3110 53) 57),(R (R Z5246 u32 32) u96 96)⟩,⟨Z733,(R u104 Z1966 104),Z3586,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z984 4),(R u46 Z2351 46),Z4092,Z6917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7000 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u117 Z1067 117),Z2420,(R Z4266 u90 90)⟩,⟨⟨(R Z306 u39 39),(R Z7396 u64 64),(R Z306 u39 39),(R Z306 u39 39)⟩,Z1347,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4984 u32 32) u96 96)⟩,⟨(R Z620 u14 14),(R (R Z1706 u105 105) u113 113),Z3331,(R (R Z5395 u90 90) u126 126)⟩,⟨Z756,(R u57 Z2089 57),Z3732,(R Z5821 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7098 u74 74),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1120,(R u103 Z2444 103),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z7526,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,Z1447,(R u117 (R u103 Z2835 103) 117),Z5041⟩,⟨(R u78 Z692 78),(R u4 Z1822 4),Z3420,Z5571⟩,⟨(R u65 Z840 65),Z2233,Z3829,Z6818⟩⟩,⟨⟨⟨(R u4 Z158 4),Z7190,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1165,(R u57 (R u53 Z2518 53) 57),(R Z4560 u106 106)⟩,⟨⟨Z512,Z7649,Z512,Z512⟩,Z1505,(R u57 Z3010 57),(R Z5170 u126 126)⟩,⟨Z715,(R u117 Z1903 117),Z3501,(R (R Z5625 u32 32) u96 96)⟩,⟨Z961,(R u124 Z2278 124),Z3879,(R Z6888 u74 74)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7291 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1221,Z2678,(R Z4626 u114 114)⟩,⟨⟨(R u4 Z554 4),(R Z7768 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1573,(R (R Z3180 u58 58) u64 64),(R Z5296 u126 126)⟩,⟨Z737,(R u104 (R u103 Z2008 103) 104),Z3596,(R Z5665 u106 106)⟩,⟨(R u68 Z1002 68),(R u46 Z2359 46),Z4122,Z6925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7030 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1088,Z2428,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u103 Z327 103),Z7431,(R u103 Z327 103),(R u103 Z327 103)⟩,Z1373,(R u53 Z2758 53),Z4995⟩,⟨(R Z624 u14 14),Z1735,Z3373,Z5424⟩,⟨(R Z780 u14 14),(R u46 Z2149 46),Z3750,Z6716⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7115 u74 74),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1126,Z2454,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z7575,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,Z1471,(R u117 (R u103 Z2846 103) 117),(R (R Z5115 u32 32) u96 96)⟩,⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R u4 Z1834 4),Z3427,(R (R Z5594 u32 32) u96 96)⟩,⟨Z885,(R (R Z2241 u105 105) u123 123),Z3837,(R Z6828 u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z7199,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1177,Z2583,(R (R Z4567 u106 106) u114 114)⟩,⟨⟨Z518,(R Z7672 u64 64),Z518,Z518⟩,(R u78 Z1534 78),(R u57 Z3015 57),(R (R Z5222 u32 32) u96 96)⟩,⟨Z719,(R u117 (R u103 Z1913 103) 117),Z3530,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩,⟨Z968,Z2321,Z3883,Z6901⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7299,(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1234 u96 96),(R u53 Z2725 53),Z4646⟩,⟨⟨(R u4 Z561 4),(R Z7816 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1593,(R Z3235 u64 64),(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨Z741,(R u104 (R u103 Z2012 103) 104),Z3637,(R Z5691 u126 126)⟩,⟨(R u68 Z1010 68),(R u46 (R Z2370 u14 14) 46),Z4142,Z6938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6964,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1023,Z2405,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R Z250 u14 14),Z7332,(R Z250 u14 14),(R Z250 u14 14)⟩,Z1300,(R u53 Z2736 53),(R (R Z4908 u32 32) u96 96)⟩,⟨(R u68 Z580 68),Z1599,(R (R Z3258 u123 123) u125 125),(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨Z746,(R u104 (R u103 Z2058 103) 104),Z3651,(R (R Z5772 u106 106) u126 126)⟩⟩,⟨⟨⟨Z35,(R Z7041 u74 74),Z35,Z35⟩,Z1104,(R u103 Z2435 103),Z4386⟩,⟨⟨(R u4 Z340 4),Z7501,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1394,(R u117 Z2783 117),Z5021⟩,⟨(R u78 Z633 78),(R Z1787 u39 39),Z3386,(R (R Z5509 u32 32) u96 96)⟩,⟨(R u78 Z785 78),Z2196,Z3776,Z6767⟩⟩,⟨⟨⟨(R u4 Z145 4),Z7173,(R u4 Z145 4),(R u4 Z145 4)⟩,Z1135,(R u104 Z2485 104),Z4478⟩,⟨⟨(R u1 Z398 1),(R Z7632 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1487,(R Z2881 u64 64),(R (R Z5122 u32 32) u96 96)⟩,⟨Z708,(R u68 Z1854 68),Z3445,(R (R (R Z5613 u32 32) u96 96) u106 106)⟩,⟨(R (R Z916 u90 90) u114 114),Z2264,Z3866,(R Z6855 u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7228,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1186,Z2658,Z4592⟩,⟨⟨Z540,(R Z7696 u64 64),Z540,Z540⟩,Z1566,(R u124 (R u122 Z3094 122) 124),(R (R Z5239 u32 32) u96 96)⟩,⟨Z724,(R u104 Z1954 104),Z3579,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z978 4),(R (R Z2347 u105 105) u125 125),Z4088,Z6910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u117 Z1053 117),Z2413,(R Z4230 u114 114)⟩,⟨⟨Z281,Z7340,Z281,Z281⟩,(R Z1313 u58 58),(R u117 Z2744 117),(R (R Z4979 u32 32) u96 96)⟩,⟨(R u68 Z592 68),Z1659,(R u124 Z3295 124),(R Z5383 u90 90)⟩,⟨Z751,(R u104 Z2067 104),Z3727,Z5801⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7071 u74 74),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1114,(R u103 Z2441 103),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u68 Z361 68),Z7509,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u124 Z1429 124),(R u53 Z2810 53),(R Z5034 u126 126)⟩,⟨(R u78 Z680 78),(R u103 Z1808 103),Z3415,(R (R Z5514 u32 32) u96 96)⟩,⟨(R u78 Z799 78),Z2220,Z3801,Z6801⟩⟩,⟨⟨⟨(R u4 Z154 4),Z7181,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1160,(R u104 Z2498 104),Z4510⟩,⟨⟨(R Z462 u14 14),(R Z7642 u64 64),(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R Z1498 u89 89) u125 125),Z2907,(R Z5150 u106 106)⟩,⟨Z712,(R u104 (R u68 Z1863 68) 104),Z3471,(R (R Z5618 u32 32) u96 96)⟩,⟨Z948,Z2273,Z3875,(R Z6884 u74 74)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7237 u64 64),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1209,(R (R Z2665 u113 113) u123 123),Z4620⟩,⟨⟨Z545,(R Z7753 u64 64),Z545,Z545⟩,Z1570,(R u57 (R u53 Z3116 53) 57),(R (R Z5271 u106 106) u114 114)⟩,⟨Z734,(R Z1975 u110 110),Z3589,(R (R Z5649 u32 32) u96 96)⟩,⟨(R u4 Z987 4),(R u46 Z2353 46),Z4096,Z6920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7008 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1069 117),(R Z2423 u39 39),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R Z307 u39 39),(R Z7422 u64 64),(R Z307 u39 39),(R Z307 u39 39)⟩,Z1349,(R u53 Z2754 53),(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨(R Z621 u14 14),Z1712,Z3351,(R Z5396 u90 90)⟩,⟨Z757,(R u57 Z2095 57),Z3737,Z5822⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7107 u74 74),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1122,(R u103 Z2445 103),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u68 Z371 68),Z7528,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1450,(R u117 Z2843 117),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨(R u78 (R Z699 u74 74) 78),(R u4 Z1827 4),Z3422,(R (R (R Z5588 u32 32) u96 96) u106 106)⟩,⟨(R u65 Z849 65),(R (R Z2236 u105 105) u123 123),Z3830,Z6820⟩⟩,⟨⟨⟨(R u68 Z162 68),Z7191,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1169,Z2576,(R Z4562 u106 106)⟩,⟨⟨Z514,(R Z7651 u64 64),Z514,Z514⟩,Z1507,(R u57 Z3011 57),(R Z5176 u126 126)⟩,⟨Z716,(R u117 Z1905 117),Z3503,(R (R (R Z5626 u32 32) u96 96) u114 114)⟩,⟨Z964,(R Z2290 u106 106),Z3880,(R Z6889 u74 74)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z7292 u64 64),(R u1 Z186 1),(R u1 Z186 1)⟩,(R Z1230 u96 96),(R Z2692 u60 60),Z4630⟩,⟨⟨(R u4 Z555 4),(R Z7790 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1590,Z3211,Z5297⟩,⟨Z738,(R u104 (R u103 Z2009 103) 104),Z3613,(R (R Z5670 u106 106) u126 126)⟩,⟨(R u68 Z1004 68),(R u46 Z2360 46),(R Z4126 u90 90),Z6929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7035 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1090,(R u103 Z2429 103),Z4314⟩,⟨⟨Z328,(R Z7433 u64 64),Z328,Z328⟩,Z1375,(R u53 Z2759 53),(R Z5000 u126 126)⟩,⟨(R u78 Z626 78),Z1736,Z3376,(R (R (R Z5433 u32 32) u96 96) u106 106)⟩,⟨(R (R Z781 u14 14) u32 32),Z2151,Z3756,Z6719⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7117 u64 64) u74 74),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1127,(R u46 Z2455 46),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z7577 u64 64),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,Z1473,(R u117 Z2847 117),(R (R (R Z5117 u32 32) u96 96) u106 106)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R u4 Z1838 4),Z3428,(R (R (R Z5596 u32 32) u96 96) u126 126)⟩,⟨Z888,Z2242,Z3840,Z6839⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z7201 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1179,(R Z2585 u58 58),(R Z4574 u106 106)⟩,⟨⟨Z531,Z7679,Z531,Z531⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u124 (R u122 Z3089 122) 124),Z5228⟩,⟨Z720,(R u117 Z1914 117),Z3531,(R (R Z5631 u32 32) u96 96)⟩,⟨Z969,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3884,Z6902⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7304,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u57 Z1239 57),(R u53 Z2729 53),Z4648⟩,⟨⟨(R u4 Z563 4),(R Z7831 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1594,Z3237,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩,⟨Z742,(R u104 (R u103 Z2013 103) 104),Z3641,(R Z5761 u106 106)⟩,⟨(R u68 Z1012 68),(R u46 (R Z2371 u14 14) 46),Z4154,Z6943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6970 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u53 Z1027 53),Z2407,(R Z4214 u106 106)⟩,⟨⟨(R Z254 u14 14),Z7333,(R Z254 u14 14),(R Z254 u14 14)⟩,Z1302,(R u117 Z2737 117),(R (R Z4924 u32 32) u96 96)⟩,⟨(R u68 Z581 68),(R Z1601 u96 96),(R (R Z3259 u123 123) u125 125),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨Z747,(R u104 (R u103 Z2059 103) 104),Z3722,Z5789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7042 u74 74),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1105,(R u103 Z2438 103),(R Z4398 u114 114)⟩,⟨⟨(R u4 Z345 4),Z7502,(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1418 u60 60),(R u117 Z2789 117),Z5022⟩,⟨(R u78 Z635 78),(R Z1788 u39 39),Z3390,(R (R (R Z5511 u32 32) u96 96) u106 106)⟩,⟨(R u78 Z786 78),Z2198,Z3778,Z6781⟩⟩,⟨⟨⟨(R u4 Z147 4),Z7176,(R u4 Z147 4),(R u4 Z147 4)⟩,Z1137,Z2487,Z4482⟩,⟨⟨(R u65 Z424 65),Z7633,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2883 u40 40) u64 64),(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨Z709,(R u104 (R u68 Z1857 68) 104),Z3446,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126)⟩,⟨Z935,(R Z2266 u60 60),Z3868,(R Z6868 u64 64)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7229,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1195,(R (R Z2660 u113 113) u123 123),Z4594⟩,⟨⟨Z541,(R Z7731 u64 64),Z541,Z541⟩,Z1567,(R u124 Z3098 124),(R (R Z5240 u32 32) u96 96)⟩,⟨Z725,(R u104 Z1962 104),Z3583,(R (R Z5637 u32 32) u96 96)⟩,⟨(R u4 Z980 4),(R u46 Z2349 46),Z4089,Z6914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6981 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u117 Z1058 117),Z2414,(R Z4258 u90 90)⟩,⟨⟨Z302,(R Z7342 u64 64),Z302,Z302⟩,Z1341,(R u117 Z2745 117),(R (R (R Z4981 u32 32) u96 96) u106 106)⟩,⟨Z599,(R u1 Z1663 1),(R u124 Z3296 124),(R Z5389 u90 90)⟩,⟨Z752,(R u104 Z2082 104),Z3729,Z5818⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7083 u74 74),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1117,(R u103 Z2442 103),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u68 Z365 68),(R Z7511 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u124 Z1430 124),(R u53 Z2817 53),Z5035⟩,⟨(R u78 Z681 78),Z1815,Z3417,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨(R Z809 u96 96),Z2222,Z3823,Z6803⟩⟩,⟨⟨⟨(R u4 Z155 4),Z7185,(R u4 Z155 4),(R u4 Z155 4)⟩,Z1163,(R Z2503 u110 110),(R Z4554 u106 106)⟩,⟨⟨(R Z466 u14 14),Z7643,(R Z466 u14 14),(R Z466 u14 14)⟩,(R (R Z1499 u89 89) u125 125),(R u57 Z2922 57),(R (R Z5155 u106 106) u126 126)⟩,⟨Z713,(R u68 Z1864 68),Z3472,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩,⟨Z950,(R u124 Z2274 124),Z3876,(R Z6885 u74 74)⟩⟩,⟨⟨⟨Z175,(R Z7256 u64 64),Z175,Z175⟩,Z1211,Z2666,Z4622⟩,⟨⟨(R u4 Z548 4),(R Z7762 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1571,(R u57 (R u53 Z3122 53) 57),Z5285⟩,⟨Z735,(R u104 (R u103 Z2004 103) 104),Z3591,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z990 4),(R u46 Z2354 46),Z4118,Z6923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7015 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R Z2425 u39 39),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u103 Z322 103),Z7424,(R u103 Z322 103),(R u103 Z322 103)⟩,Z1358,(R u53 Z2755 53),(R Z4992 u106 106)⟩,⟨(R Z622 u14 14),Z1729,Z3353,(R Z5402 u90 90)⟩,⟨Z758,(R u46 Z2137 46),Z3741,Z6213⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7108 u74 74),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1123,Z2446,(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z7530 u64 64),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,Z1469,(R u117 (R u103 Z2844 103) 117),(R (R Z5089 u32 32) u96 96)⟩,⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R u4 Z1828 4),Z3424,(R (R Z5590 u32 32) u96 96)⟩,⟨Z864,(R (R Z2238 u105 105) u123 123),Z3833,Z6824⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7193,(R u68 Z163 68),(R u68 Z163 68)⟩,Z1172,(R Z2581 u58 58),(R Z4564 u106 106)⟩,⟨⟨Z515,(R Z7659 u64 64),Z515,Z515⟩,Z1509,(R u57 Z3012 57),(R (R Z5209 u32 32) u96 96)⟩,⟨Z717,(R u117 (R u103 Z1909 103) 117),Z3505,(R (R Z5627 u32 32) u96 96)⟩,⟨Z966,Z2295,Z3881,(R Z6892 u74 74)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7295,(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1232 u96 96),(R u124 Z2701 124),Z4634⟩,⟨⟨(R u4 Z557 4),(R Z7795 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1591,(R Z3232 u64 64),(R Z5320 u90 90)⟩,⟨Z739,(R u104 (R u103 Z2010 103) 104),Z3620,Z5680⟩,⟨(R u68 Z1006 68),(R u46 Z2362 46),Z4134,Z6934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7036 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1093,Z2430,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z334,(R Z7452 u64 64),Z334,Z334⟩,Z1384,(R u53 Z2760 53),(R Z5013 u106 106)⟩,⟨(R u78 Z628 78),(R Z1760 u106 106),Z3382,(R (R Z5435 u32 32) u96 96)⟩,⟨(R (R Z782 u14 14) u32 32),(R u46 Z2154 46),Z3757,(R Z6730 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7127 u64 64) u74 74),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1128,(R u46 Z2458 46),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z387,(R Z7587 u64 64),Z387,Z387⟩,Z1475,(R u117 (R u103 Z2848 103) 117),(R (R Z5118 u32 32) u96 96)⟩,⟨Z705,(R u68 Z1848 68),Z3430,(R (R (R Z5609 u32 32) u96 96) u106 106)⟩,⟨(R Z911 u90 90),Z2243,Z3841,Z6843⟩⟩,⟨⟨⟨(R u68 Z167 68),Z7218,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1180,Z2613,(R (R Z4584 u106 106) u126 126)⟩,⟨⟨Z532,(R Z7681 u64 64),Z532,Z532⟩,Z1553,(R u124 (R u122 Z3090 122) 124),(R (R Z5235 u32 32) u96 96)⟩,⟨Z721,Z1924,Z3534,(R (R (R Z5632 u32 32) u96 96) u114 114)⟩,⟨Z970,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3907,Z6905⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7306 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u57 Z1242 57),(R u53 Z2731 53),(R Z4668 u126 126)⟩,⟨(R u4 Z564 4),Z1595,Z3246,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩,⟨Z743,(R u103 Z2021 103),Z3642,(R Z5763 u106 106)⟩,⟨(R u68 Z1013 68),Z2401,(R Z4190 u90 90),(R Z6945 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14742 ok14742)
