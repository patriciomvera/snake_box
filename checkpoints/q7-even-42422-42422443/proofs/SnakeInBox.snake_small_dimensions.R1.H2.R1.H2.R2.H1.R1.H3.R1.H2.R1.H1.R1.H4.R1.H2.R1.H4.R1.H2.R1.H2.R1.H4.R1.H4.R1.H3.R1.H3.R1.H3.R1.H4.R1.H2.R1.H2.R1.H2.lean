import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s14250 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 720652911562194956) (lf 548899) (lf 548899)) (lf 93091568025198314593337364) (lf 8121131109) (lf 102258474057756)) (node (node (lf 5435957263) (lf 675621313334919188) (lf 5435957263) (lf 5435957263)) (lf 11732696719070832541726) (lf 3195157) (lf 86869740519454)) (node (node (lf 50031738740763) (lf 8191201127926667378710) (lf 50031738740763) (lf 50031738740763)) (lf 14430134419) (lf 3359079) (lf 819750794793762862)) (node (node (lf 1319065) (lf 8191201135623248773156) (lf 1319065) (lf 1319065)) (lf 69825364418591) (lf 8926494764) (lf 1144031961552699468))) (node (node (node (lf 1155205) (lf 972854491231944716) (lf 1155205) (lf 1155205)) (lf 1107986675685179542) (lf 16712130743) (lf 102258474123292)) (node (node (lf 10403094675) (lf 7305631310497920057364) (lf 10403094675) (lf 10403094675)) (lf 1630279) (lf 3178801) (lf 86869740716062)) (node (node (lf 33537051025421) (lf 846761396367917082) (lf 33537051025421) (lf 33537051025421)) (lf 1761367) (lf 3449251) (lf 1144009971320455214)) (node (node (lf 127005338427555) (lf 103359462228028) (lf 127005338427555) (lf 127005338427555)) (lf 14899970264) (lf 136348502523956) (lf 119855089746010))) (node (node (node (lf 1187973) (lf 990868890010124300) (lf 1187973) (lf 1187973)) (lf 94905178124558541550665754) (lf 1024123) (lf 8322121756)) (node (node (lf 118209782161559) (lf 8117450179329202356244) (lf 118209782161559) (lf 118209782161559)) (lf 14564270279) (lf 3506491) (lf 95661001654316)) (node (node (lf 34636831121435) (lf 8117450182627737239578) (lf 34636831121435) (lf 34636831121435)) (lf 1549287205854838808) (lf 3539327) (lf 119855089664052)) (node (lf 1384613) (lf 2040039) (lf 136348368306252) (lf 5903624713299868942348))) (node (node (node (lf 81000833945388945089052676) (lf 693632412101591054) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 68723570860061) (lf 2089182) (lf 1144050653250650140)) (node (node (lf 5972959257) (lf 720658407912374294) (lf 5972959257) (lf 5972959257)) (lf 14966907023) (lf 3227993) (lf 119852807847980)) (node (node (lf 52231030431767) (lf 882793492458749984) (lf 52231030431767) (lf 52231030431767)) (lf 122610245066907) (lf 86870344433694) (lf 9150548930943806783542)) (node (lf 11745411214) (lf 958547) (lf 139647037456484) (lf 8191029985643268849676)))) (node (node (node (node (lf 1204359) (lf 6789140486433576091660) (lf 1204359) (lf 1204359)) (lf 31339772698647) (lf 7852564533) (lf 139646432804892)) (node (node (lf 3288604689) (lf 5903651739295679725588) (lf 3288604689) (lf 3288604689)) (lf 1540256) (lf 3293463) (lf 7896026205547059920926)) (node (node (lf 837756402512576650) (lf 8117540252421261557782) (lf 837756402512576650) (lf 837756402512576650)) (lf 14832836757) (lf 3391851) (lf 963865983540887598)) (node (node (lf 12013854883) (lf 103358254252080) (lf 12013854883) (lf 12013854883)) (lf 1827031) (lf 95666437718062) (lf 119855089664076))) (node (node (node (lf 122887) (lf 8191183108030599725068) (lf 122887) (lf 122887)) (lf 11511025036863824265240) (lf 16577781975) (lf 139646432870428)) (node (node (lf 12013723795) (lf 8191075026037589147668) (lf 12013723795) (lf 12013723795)) (lf 14430052551) (lf 3473717) (lf 963857189998084126)) (node (node (lf 33537319477269) (lf 6936804518712649908250) (lf 33537319477269) (lf 33537319477269)) (lf 135804250415303) (lf 3391869) (lf 1116994970222805044)) (node (node (lf 8486322021408760414342) (lf 990899676335603774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14765719712) (lf 963870384741597238) (lf 9371981937213971415130))) (node (node (node (lf 1253521) (lf 5903624714399380570126) (lf 1253521) (lf 1253521)) (lf 103916399648923) (lf 8389566557) (lf 1117010363385823260)) (node (node (lf 7895918115861830975622) (lf 8191345242015231868948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6107537483) (lf 3547567) (lf 1144009971319816236)) (node (node (lf 52229017165847) (lf 8117540254620284813338) (lf 52229017165847) (lf 52229017165847)) (lf 1777879) (lf 95666437472284) (lf 1117019159478976564)) (node (lf 3959808043) (lf 2039977) (lf 117656670470230) (lf 6936642381429482881036))) (node (node (node (lf 9664831620) (lf 720654009865863182) (lf 9664831620) (lf 9664831620)) (lf 68723570745373) (lf 25770819704) (lf 86869740453918)) (node (node (lf 12416393367) (lf 8191075027137100775446) (lf 12416393367) (lf 12416393367)) (lf 14899789966) (lf 3391835) (lf 117656066375724)) (node (node (lf 88521357615247) (lf 999887084515213344) (lf 88521357615247) (lf 88521357615247)) (lf 120960977617050) (lf 981871589111578654) (lf 9371927874227233570870)) (node (lf 1466419) (lf 811059) (lf 139646903238780) (lf 6936669403027247153164)))) (node (node (node (node (lf 1335443) (lf 7969732107153134878732) (lf 1335443) (lf 1335443)) (lf 101717107957927) (lf 8523800679) (lf 95662612267036)) (node (node (lf 10805715087) (lf 693635710636474388) (lf 10805715087) (lf 10805715087)) (lf 5033746499) (lf 3244321) (lf 9371765731446508404766)) (node (node (lf 981886983751221386) (lf 6789122479731647971354) (lf 981886983751221386) (lf 981886983751221386)) (lf 16443482309) (lf 3285391) (lf 963865986091106350)) (node (node (lf 92370051022980) (lf 972880879511109680) (lf 92370051022980) (lf 92370051022980)) (lf 14967070935) (lf 95666438111278) (lf 139646433460300))) (node (node (node (lf 1171591) (lf 8191201122429109239820) (lf 1171591) (lf 1171591)) (lf 12416639129) (lf 8120901689) (lf 100063880069148)) (node (node (lf 1220629) (lf 6936804515414115024916) (lf 1220629) (lf 1220629)) (lf 1646665) (lf 3424567) (lf 9371927861033094037534)) (node (node (lf 51131384602653) (lf 846761396502233114) (lf 51131384602653) (lf 51131384602653)) (lf 135804653068439) (lf 3506557) (lf 136347495530548)) (node (node (lf 3288670247) (lf 118753162035262) (lf 3288670247) (lf 3288670247)) (lf 1603345245797105700) (lf 1116992772072472630) (lf 1144040757645852772))) (node (node (node (lf 1006739467) (lf 5682272792713718054926) (lf 1006739467) (lf 1006739467)) (lf 103366643826842) (lf 2089087) (lf 1117012562409111580)) (node (node (lf 1253401) (lf 6936669408524805292054) (lf 1253401) (lf 1253401)) (lf 42336231399437) (lf 3227975) (lf 136347495333932)) (node (node (lf 17044242358287) (lf 8117315077937450762272) (lf 17044242358287) (lf 17044242358287)) (lf 2040025) (lf 100064484048924) (lf 139646433460276)) (node (lf 33538124849165) (lf 909355) (lf 119855693725786) (lf 7969660049559096819724))) (node (node (node (lf 11745239183) (lf 846754799298150414) (lf 11745239183) (lf 11745239183)) (lf 69823216705591) (lf 3178761) (lf 7895990176750040891422)) (node (node (lf 14563877013) (lf 846759197344661526) (lf 14563877013) (lf 14563877013)) (lf 6107619411) (lf 3539291) (lf 1144034160575987756)) (node (node (lf 122606218076303) (lf 6936723459416915230756) (lf 122606218076303) (lf 122606218076303)) (lf 51133398229021) (lf 95666437472300) (lf 9150548933142830039098)) (node (lf 12550856883) (lf 2007251) (lf 837756396002066460) (lf 8191048000041778364428)))) (node (node (node (node (lf 106501) (lf 8117315066942334484492) (lf 106501) (lf 106501)) (lf 135802102669463) (lf 7986667575) (lf 1035923578652311580)) (node (node (lf 1543675923) (lf 6125039689778361270292) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 3440941) (lf 963857187447865374)) (node (node (lf 51129505521691) (lf 8117288053041151606810) (lf 51129505521691) (lf 51129505521691)) (lf 1098999269854691476) (lf 3424627) (lf 9371927869829187059758)) (node (node (lf 56628540203047) (lf 122052099424304) (lf 56628540203047) (lf 56628540203047)) (lf 14967087321) (lf 117656670355508) (lf 1144031961552814166))) (node (node (node (lf 335889) (lf 990868890009976844) (lf 335889) (lf 335889)) (lf 1116994424628641944) (lf 16712114361) (lf 102262903357468)) (node (node (lf 1237015) (lf 81369229672468) (lf 1237015) (lf 1237015)) (lf 5436416069) (lf 3359035) (lf 1035914784036143134)) (node (node (lf 51131384569869) (lf 84667764555802) (lf 51131384569869) (lf 51131384569869)) (lf 9076770979996205891734) (lf 3408255) (lf 1117010363385823284)) (node (node (lf 3825606697) (lf 891820483728162884) (lf 3825606697) (lf 3825606697)) (lf 108203214782563297027211302) (lf 102263507877946) (lf 5903597691702104670220))) (node (node (node (lf 10403045515) (lf 675618013592076302) (lf 10403045515) (lf 10403045515)) (lf 33539064504349) (lf 8523604031) (lf 8322318364)) (node (node (lf 5972893719) (lf 8117261029244364079126) (lf 5972893719) (lf 5972893719)) (lf 51132727140365) (lf 3244369) (lf 100063880069164)) (node (node (lf 52228882915343) (lf 990879885126139936) (lf 52228882915343) (lf 52228882915343)) (lf 104576584825608357357895706) (lf 126452763508764) (lf 981884780365316150)) (node (lf 61027123601455) (lf 13355992208999971373098) (lf 1144034161046044762) (lf 5903633720499123699724))) (node (node (node (lf 6420178585566483398790) (lf 999877188910563342) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 34638307647519) (lf 3162383) (lf 819741997224329246)) (node (node (lf 1269787) (lf 8191183113528157863958) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 3391845) (lf 95664222928942)) (node (node (lf 10625473221738958618640) (lf 972867685371478052) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1826911) (lf 8926101548) (lf 1144016568390221882)) (node (lf 12550824083) (lf 1728691) (lf 1116979577059786780) (lf 6789122472035066576908))))) (node (node (node (node (node (lf 1138821) (lf 7969714092754625363980) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 8121131061) (lf 5100634140)) (node (node (lf 2214731789) (lf 7969669061156398088212) (lf 2214731789) (lf 2214731789)) (lf 12685090977) (lf 3277077) (lf 1144001175226843166)) (node (node (lf 102815008776331) (lf 82468741300246) (lf 102815008776331) (lf 102815008776331)) (lf 14832836819) (lf 3408231) (lf 8043600166933097791534)) (node (node (lf 1319057) (lf 891802890870964260) (lf 1319057) (lf 1319057)) (lf 14967070935) (lf 139646903238700) (lf 119853479051340))) (node (node (node (lf 1220741) (lf 990868890009862156) (lf 1220741) (lf 1220741)) (lf 1107986125593821334) (lf 17114783975) (lf 6711312412)) (node (node (lf 12013707411) (lf 720657309608706068) (lf 12013707411) (lf 12013707411)) (lf 12027664485213765386246) (lf 3244337) (lf 1144001175227039774)) (node (node (lf 51129237069837) (lf 84666556481562) (lf 51129237069837) (lf 51129237069837)) (lf 52232775720983) (lf 3187075) (lf 1116992771199516724)) (node (node (lf 127005875364007) (lf 972880879511126076) (lf 127005875364007) (lf 127005875364007)) (lf 122060556402848) (lf 8926494772) (lf 1144034160576069722))) (node (node (node (lf 1253509) (lf 8117540246923703418892) (lf 1253509) (lf 1253509)) (lf 94905178124558541550600218) (lf 1040507) (lf 139646433067036)) (node (node (lf 118209782145171) (lf 8117459186528457113620) (lf 118209782145171) (lf 118209782145171)) (lf 1646791) (lf 3522875) (lf 95662612267052)) (node (node (lf 52229017165851) (lf 8117459189826991996954) (lf 52229017165851) (lf 52229017165851)) (lf 12691900403601495359512) (lf 3309953) (lf 1144034160575987764)) (node (lf 1515689) (lf 1892553) (lf 8926494796) (lf 6124985642184786214924))) (node (node (node (lf 79174300680324) (lf 8117261024846317568014) (lf 79174300680324) (lf 79174300680324)) (lf 33538661785629) (lf 17114775774) (lf 139646433460252)) (node (node (lf 5973155865) (lf 720658409120333846) (lf 5973155865) (lf 5973155865)) (lf 1818822) (lf 3277145) (lf 8322121772)) (node (node (lf 52231030431759) (lf 87966299439136) (lf 52231030431759) (lf 52231030431759)) (lf 122060556427474) (lf 86870344499230) (lf 963870384137617462)) (node (lf 1369121227842879504) (lf 958515) (lf 1144040758115811430) (lf 5903651734897633214476)))) (node (node (node (node (lf 1204363) (lf 6936714439023520940044) (lf 1204363) (lf 1204363)) (lf 34638307581975) (lf 2040053) (lf 95661001654300)) (node (node (lf 5436088337) (lf 6125012668180596998164) (lf 5436088337) (lf 5436088337)) (lf 1507488) (lf 3326231) (lf 8043600158137004769310)) (node (node (lf 981871590588432522) (lf 8191327228716233981974) (lf 981871590588432522) (lf 981871590588432522)) (lf 16443449541) (lf 3441003) (lf 981880382318805038)) (node (node (lf 55528894341157) (lf 882808885621522480) (lf 55528894341157) (lf 55528894341157)) (lf 14967038111) (lf 963865986695086126) (lf 1144034160575987788))) (node (node (node (lf 188423) (lf 7305757406889440149516) (lf 188423) (lf 188423)) (lf 94300641405253634983526424) (lf 16577781943) (lf 837769590141796380)) (node (node (lf 14161207443) (lf 846758097833033748) (lf 14161207443) (lf 14161207443)) (lf 14430036163) (lf 3522869) (lf 9371909846634584522782)) (node (node (lf 51129505521685) (lf 828746997992718362) (lf 51129505521685) (lf 51129505521685)) (lf 119311441649815) (lf 3416479) (lf 102262903357492)) (node (node (lf 8486322024707362447494) (lf 999906875724562494) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 827491) (lf 981884783251111990) (lf 1117012562677792858))) (node (node (node (lf 1384593) (lf 666610814337318926) (lf 1384593) (lf 1384593)) (lf 12617998514) (lf 8389566525) (lf 117656066375708)) (node (node (lf 7896026202252887867526) (lf 5903651740395191353366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 6107521091) (lf 3195205) (lf 102258474123308)) (node (node (lf 34636831121423) (lf 8191327230915257237530) (lf 34636831121423) (lf 34636831121423)) (lf 16711885015) (lf 95666571690012) (lf 126452159529012)) (node (lf 33538393350181) (lf 136354878521512) (lf 1117010364258517078) (lf 666609714825691148))) (node (node (node (lf 81604190059559036492267526) (lf 720654011073822734) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1548474) (lf 3416479) (lf 1144001175226777630)) (node (node (lf 14563877015) (lf 6936714444521079078934) (lf 14563877015) (lf 14563877015)) (lf 184723389874192) (lf 3440987) (lf 1144031961552699436)) (node (node (lf 88521357582479) (lf 8117459193125526880288) (lf 88521357582479) (lf 88521357582479)) (lf 122060489244826) (lf 1144001175697211422) (lf 100063880446006)) (node (lf 3691421747) (lf 679987) (lf 783713199668314140) (lf 693631312589963276)))) (node (node (node (node (lf 1597587) (lf 8117306059743079727116) (lf 1597587) (lf 1597587)) (lf 101717107957911) (lf 8523800663) (lf 963865983540641820)) (node (node (lf 10805715085) (lf 7969687075554907602964) (lf 10805715085) (lf 10805715085)) (lf 13356277955) (lf 3277089) (lf 9150422816960100646942)) (node (node (lf 18143888236565) (lf 6936696432321592819738) (lf 18143888236565) (lf 18143888236565)) (lf 14832672917) (lf 3482023) (lf 8486484154289517969454)) (node (node (lf 11074289796) (lf 990895278289027120) (lf 11074289796) (lf 11074289796)) (lf 140202699612319) (lf 1144009971790233646) (lf 9150566962934502342742))) (node (node (node (lf 1237127) (lf 882782497342472204) (lf 1237127) (lf 1237127)) (lf 16711622839) (lf 13872496543863466033208) (lf 1144014369366392860)) (node (node (lf 10182728842672787832836) (lf 8117396136133673811988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4899528773) (lf 3227961) (lf 1116979577060360222)) (node (node (lf 33537050976269) (lf 846761397710192666) (lf 33537050976269) (lf 33537050976269)) (lf 9076798002144061571270) (lf 3539325) (lf 8322121780)) (node (node (lf 3825541159) (lf 120952453726270) (lf 3825541159) (lf 3825541159)) (lf 13134604253569890156580) (lf 100064484622390) (lf 139646433460324))) (node (node (node (lf 1812045835) (lf 5903633721598635327502) (lf 1812045835) (lf 1812045835)) (lf 12550815898) (lf 8523800639) (lf 119855089664028)) (node (node (lf 1677910037) (lf 693636810148102166) (lf 1677910037) (lf 1677910037)) (lf 51132458688525) (lf 3375437) (lf 8321925164)) (node (node (lf 34636696870935) (lf 846764694902800416) (lf 34636696870935) (lf 34636696870935)) (lf 1777817) (lf 8926101532) (lf 8043618185729653817398)) (node (lf 11068316684945203691532) (lf 811083) (lf 119855827943514) (lf 8117234002149041668108))) (node (node (node (lf 10671480971) (lf 78069486714894) (lf 10671480971) (lf 10671480971)) (lf 34638576082975) (lf 3227913) (lf 8043564129339985739806)) (node (node (lf 12416458905) (lf 82467533226006) (lf 12416458905) (lf 12416458905)) (lf 6107586627) (lf 3318163) (lf 126452159529004)) (node (node (lf 999887088878043286) (lf 747687702258040868) (lf 999887088878043286) (lf 999887088878043286)) (lf 68725718605853) (lf 8925904940) (lf 9150566947541339553850)) (node (lf 12282388643) (lf 2007219) (lf 963857187447488540) (lf 6051252709085342334988)))) (node (node (node (node (lf 172037) (lf 846753699786522636) (lf 172037) (lf 172037)) (lf 828762948696850582) (lf 17114800375) (lf 1116988373152940060)) (node (node (lf 1812111379) (lf 720657307461222420) (lf 1812111379) (lf 1812111379)) (lf 11953832472922519257092) (lf 3457325) (lf 981871586225782814)) (node (node (lf 15944730714125) (lf 8191075029336124031002) (lf 15944730714125) (lf 15944730714125)) (lf 1098997070428668052) (lf 3252619) (lf 1116988373153382446)) (node (node (lf 100616656707747) (lf 999900278654746680) (lf 100616656707747) (lf 100616656707747)) (lf 14967087265) (lf 119855693643828) (lf 1117010363654537302))) (node (node (node (lf 335897) (lf 999876089398935564) (lf 335897) (lf 335897)) (lf 1531963) (lf 136905641107641) (lf 1144016568389681180)) (node (node (lf 47832447049751) (lf 972858889278570516) (lf 47832447049751) (lf 47832447049751)) (lf 5973286981) (lf 3391803) (lf 1116979577328959518)) (node (node (lf 1302559) (lf 972862187813453850) (lf 1302559) (lf 1302559)) (lf 9076798002144061472918) (lf 3441023) (lf 117656066375732)) (node (lf 11342766245) (lf 16577781959) (lf 117656804573260) (lf 639588118269378572))) (node (node (node (lf 1155085) (lf 8117243010447808053262) (lf 1155085) (lf 1155085)) (lf 68723570860085) (lf 115457101795695841518534718) (lf 139646433263644)) (node (node (lf 2214797333) (lf 8191048005539336503318) (lf 2214797333) (lf 2214797333)) (lf 51132458639373) (lf 3260753) (lf 1144014369366392876)) (node (node (lf 52231030431771) (lf 8117396142730743578656) (lf 52231030431771) (lf 52231030431771)) (lf 104576584816600607743361050) (lf 136348368306204) (lf 100063880249398)) (node (lf 91277957943849737030778894) (lf 8523735143) (lf 136348368306276) (lf 6936651388628737638412))) (node (node (node (lf 1187857) (lf 5682272796012252938260) (lf 1187857) (lf 1187857)) (lf 69823216672815) (lf 3211535) (lf 86866519293982)) (node (node (lf 32437673631771) (lf 846759197478977558) (lf 32437673631771) (lf 32437673631771)) (lf 1728659) (lf 3424613) (lf 1116988373152989230)) (node (node (lf 1297054836638023696) (lf 6936804524210208047140) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 69825364451415) (lf 117656670355500) (lf 1035945568885194828)) (node (lf 837769598262853778) (lf 135256306499762) (lf 86869740339228) (lf 6936696424625011425292))))) (node (node (node (node (node (lf 1204357) (lf 8117288045344570212364) (lf 1204357) (lf 1204357)) (lf 34638441930791) (lf 8389566565) (lf 136347495268380)) (node (node (lf 3288473613) (lf 8117243013746342936596) (lf 3288473613) (lf 3288473613)) (lf 1540280) (lf 3293461) (lf 6863008537417445982238)) (node (node (lf 120409073901723) (lf 990874387568115734) (lf 120409073901723) (lf 120409073901723)) (lf 14832787653) (lf 3457383) (lf 9150404811357684154414)) (node (node (lf 2617548835) (lf 846767993437683750) (lf 2617548835) (lf 2617548835)) (lf 1827035) (lf 95666437521454) (lf 1035947767908483148))) (node (node (node (lf 1351813) (lf 6936804511016068513804) (lf 1351813) (lf 1351813)) (lf 1515577) (lf 17114783959) (lf 136347495333916)) (node (node (lf 14161191059) (lf 7969714097152671875092) (lf 14161191059) (lf 14161191059)) (lf 12027736542807803314182) (lf 3309873) (lf 8486466131094915432478)) (node (node (lf 51131384569883) (lf 990876586591256602) (lf 51131384569883) (lf 51131384569883)) (lf 48934106488855) (lf 3219847) (lf 100063880069172)) (node (node (lf 6715398561535624495238) (lf 990895278289043516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14899970208) (lf 139646903238708) (lf 9150621008329054142554))) (node (node (node (lf 1384581) (lf 8191345237617185357836) (lf 1384581) (lf 1384581)) (lf 94905178115550791936065562) (lf 1007707) (lf 981902372551442460)) (node (node (lf 118209782210711) (lf 990873288056635412) (lf 118209782210711) (lf 118209782210711)) (lf 1646789) (lf 3309887) (lf 1116988373152940076)) (node (node (lf 18144022421519) (lf 990876586591518746) (lf 18144022421519) (lf 18144022421519)) (lf 12691900403601495359512) (lf 86870344319004) (lf 136347495727156)) (node (lf 3154485291) (lf 1892521) (lf 139646903238732) (lf 666609713886167052))) (node (node (node (lf 79174300680324) (lf 8191048001141289992206) (lf 79174300680324) (lf 79174300680324)) (lf 68723570810925) (lf 8523849849) (lf 86864908615710)) (node (node (lf 10268893333) (lf 7969714098252183502870) (lf 10268893333) (lf 10268893333)) (lf 1622158) (lf 3342681) (lf 139646433067052)) (node (node (lf 86441664369572614550798358) (lf 972865486348337184) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 999920078253867162) (lf 819742002525945886) (lf 9150566945342316298294)) (node (lf 1369121227842846736) (lf 974931) (lf 136348368339064) (lf 6125012663782550487052)))) (node (node (node (node (lf 1335435) (lf 738667308863750156) (lf 1335435) (lf 1335435)) (lf 93696104730989123407855638) (lf 8523817079) (lf 819750793317302300)) (node (node (lf 5436219409) (lf 6789095454835348815892) (lf 5436219409) (lf 5436219409)) (lf 12617973920) (lf 3490079) (lf 9150404802561591132190)) (node (node (lf 981886983952621714) (lf 8191345243114743496726) (lf 981886983952621714) (lf 981886983952621714)) (lf 14564237461) (lf 3457387) (lf 1116988373153185838)) (node (node (lf 88253503491431971867082756) (lf 891816085010481200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 2089183) (lf 981880385204600878) (lf 8322318412))) (node (node (node (lf 319495) (lf 7969840193544191967244) (lf 319495) (lf 319495)) (lf 11511308765289750265880) (lf 16577650871) (lf 981884780365135900)) (node (node (lf 12013756563) (lf 81368021598228) (lf 12013756563) (lf 12013756563)) (lf 15503909063) (lf 3359031) (lf 9150566932148176764958)) (node (node (lf 33537319477261) (lf 8117396139432208695322) (lf 33537319477261) (lf 33537319477261)) (lf 122609976631447) (lf 3441021) (lf 119852807847988)) (node (node (lf 1384489) (lf 108857020432446) (lf 1384489) (lf 1384489)) (lf 843875) (lf 100064484425782) (lf 1144034160576266330))) (node (node (node (lf 1646737) (lf 666610815545278478) (lf 1646737) (lf 1646737)) (lf 103366643826842) (lf 8389369917) (lf 1144031961552699420)) (node (node (lf 7896026205551489900678) (lf 693636809208578070) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 44535388921925) (lf 3260741) (lf 117653515960364)) (node (node (lf 52229017165839) (lf 8191345245313766752282) (lf 52229017165839) (lf 52229017165839)) (lf 14564384921) (lf 8925904924) (lf 136347764326452)) (node (lf 26941055082509) (lf 909411) (lf 117656670666838) (lf 7305577262904345001996))) (node (node (node (lf 9961376916589078724614) (lf 8117288046444081840142) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 34638576148527) (lf 3514795) (lf 783713200071098398)) (node (node (lf 10805780629) (lf 738672806421889046) (lf 10805780629) (lf 10805780629)) (lf 1513254010118275088) (lf 3473755) (lf 1117012562409111596)) (node (node (lf 87421577519247) (lf 990879885126402080) (lf 87421577519247) (lf 87421577519247)) (lf 1810525) (lf 1144001175226662919) (lf 9372062982216054931510)) (node (lf 3959857203) (lf 111830139851395718072385586) (lf 86864908501020) (lf 7969687071156861091852)))) (node (node (node (node (lf 1597603) (lf 8191093036038052151308) (lf 1597603) (lf 1597603)) (lf 101717107859607) (lf 8523800631) (lf 981880382318559260)) (node (node (lf 87970662170764) (lf 8117261028144852451348) (lf 87970662170764) (lf 87970662170764)) (lf 14161600707) (lf 3260709) (lf 837756400431480862)) (node (node (lf 18143888236557) (lf 720660606935629850) (lf 18143888236557) (lf 18143888236557)) (lf 1098999269854691524) (lf 3359091) (lf 9150566940944269787182)) (node (node (lf 11275640964) (lf 999902477677985840) (lf 11275640964) (lf 11275640964)) (lf 140202699579551) (lf 100064484048948) (lf 981902374833176662))) (node (node (node (lf 1368199) (lf 76971183161356) (lf 1368199) (lf 1368199)) (lf 16711622825) (lf 16712130745) (lf 981886979388424220)) (node (node (lf 10182836929063844724740) (lf 8117414150532183326740) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 5436416071) (lf 3277113) (lf 86869740912670)) (node (node (lf 51129237020685) (lf 8117414153830718210074) (lf 51129237020685) (lf 51129237020685)) (lf 8191327264458147414166) (lf 3359103) (lf 139646433067060)) (node (node (lf 3288670245) (lf 999917870841004094) (lf 3288670245) (lf 3288670245)) (lf 1892455) (lf 1144014369836744758) (lf 1144050653250683000))) (node (node (node (lf 9597722763) (lf 6124994650483552600078) (lf 9597722763) (lf 9597722763)) (lf 1548349) (lf 8523735135) (lf 1144034160575987740)) (node (node (lf 2214797335) (lf 693636811356061718) (lf 2214797335) (lf 2214797335)) (lf 51132727140421) (lf 3457357) (lf 139646432870444)) (node (node (lf 52228882915351) (lf 87965091364896) (lf 52228882915351) (lf 52228882915351)) (lf 104576584825608357357961290) (lf 117656670355484) (lf 9150422830154240180278)) (node (lf 1433647) (lf 811051) (lf 1117012563281772634) (lf 8191020978444014092300))) (node (node (node (lf 11745222795) (lf 6936804512115580141582) (lf 11745222795) (lf 11745222795)) (lf 69823216705583) (lf 3260681) (lf 9150368773764572102686)) (node (node (lf 14563942553) (lf 6936804516513626652694) (lf 14563942553) (lf 14563942553)) (lf 1761491) (lf 3514795) (lf 139646433460268)) (node (node (lf 999887088878043278) (lf 747687703466000420) (lf 999887088878043278) (lf 999887088878043278)) (lf 68725718491165) (lf 100064484048940) (lf 981886981670387770)) (node (lf 12282388627) (lf 2023635) (lf 981871586225405980) (lf 6125039685380314759180)))) (node (node (node (node (lf 303109) (lf 76969975087116) (lf 303109) (lf 303109)) (lf 1107986675685277862) (lf 16712130791) (lf 95665833492508)) (node (node (lf 1812127763) (lf 6936696429023057936404) (lf 1812127763) (lf 1812127763)) (lf 13490495683) (lf 3522861) (lf 1035914782559535134)) (node (node (lf 33537051025429) (lf 8117306067439661121562) (lf 33537051025429) (lf 33537051025429)) (lf 1098999269451923604) (lf 3408249) (lf 95665833934894)) (node (node (lf 127005338443943) (lf 882808885621538876) (lf 127005338443943) (lf 127005338443943)) (lf 14967054497) (lf 8926298164) (lf 9372062999808240975958))) (node (node (node (lf 598057) (lf 8117450174931155845132) (lf 598057) (lf 598057)) (lf 34638576115739) (lf 16711884985) (lf 126450682920988)) (node (node (lf 84022336846697872777953286) (lf 990873288056487956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5973352521) (lf 3440955) (lf 9372062969021915398174)) (node (node (lf 18144022454295) (lf 990876586591371290) (lf 18144022454295) (lf 18144022454295)) (lf 9076798001593970114710) (lf 3473791) (lf 119853479051316)) (node (lf 12416524455) (lf 15503777959) (lf 8926298188) (lf 8117206980551277395980))) (node (node (node (lf 24740957921293) (lf 8191029986742780477454) (lf 24740957921293) (lf 24740957921293)) (lf 33539064438813) (lf 17114775774) (lf 126452159528988)) (node (node (lf 3825410069) (lf 720658406972850198) (lf 3825410069) (lf 3825410069)) (lf 12249052440094493458444) (lf 3293521) (lf 102262903357484)) (node (node (lf 34636696838159) (lf 846764695037116448) (lf 34636696838159) (lf 34636696838159)) (lf 104576584825607806998102042) (lf 8926494748) (lf 1144014369366573110)) (node (lf 1433766) (lf 7449927727) (lf 8926494820) (lf 675616914080448524))) (node (node (node (lf 1140973581) (lf 5903633724897170210836) (lf 1140973581) (lf 1140973581)) (lf 69823216672799) (lf 3244303) (lf 86868129906718)) (node (node (lf 50029859676187) (lf 846759198686937110) (lf 50029859676187) (lf 50029859676187)) (lf 14698602707) (lf 3457381) (lf 95665833541678)) (node (node (lf 1297054836503805968) (lf 7305757420083579682852) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 52232909938719) (lf 8926298156) (lf 1117010363385823308)) (node (lf 31339638464533) (lf 2007157) (lf 1144001175226662940) (lf 720652910354235404))))) (node (node (node (node (node (lf 1335429) (lf 8191075021639542636556) (lf 1335429) (lf 1335429)) (lf 34638441930775) (lf 8389566517) (lf 8321859612)) (node (node (lf 5435957261) (lf 8191029990041315360788) (lf 5435957261) (lf 5435957261)) (lf 12617973920) (lf 3277079) (lf 819741998700740638)) (node (node (lf 120409073868939) (lf 999881586957074454) (lf 120409073868939) (lf 120409073868939)) (lf 16443482329) (lf 3359083) (lf 819750798014988334)) (node (node (lf 11208532131) (lf 846777889042399280) (lf 11208532131) (lf 11208532131)) (lf 14967070879) (lf 819750798618968110) (lf 1117012562409111628))) (node (node (node (lf 1613957) (lf 8117396131735627300876) (lf 1613957) (lf 1613957)) (lf 66524279136309) (lf 17114783927) (lf 8321925148)) (node (node (lf 10403111059) (lf 8117288049742616723476) (lf 10403111059) (lf 10403111059)) (lf 12027736550504451858438) (lf 3424565) (lf 9150548917749667250206)) (node (node (lf 18143888187405) (lf 999883785980215322) (lf 18143888187405) (lf 18143888187405)) (lf 122610110881943) (lf 3375485) (lf 1144014369366392884)) (node (node (lf 8486285992611741450374) (lf 999902477678002236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14899937440) (lf 100064484229174) (lf 1035947769384976474))) (node (node (node (lf 1646725) (lf 5534689832924518449166) (lf 1646725) (lf 1646725)) (lf 94905178124557991190806554) (lf 1007675) (lf 1035945568885194780)) (node (node (lf 6715326495144419672198) (lf 8117540251321749930004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1777865) (lf 3350935) (lf 95665833492524)) (node (node (lf 34636831121431) (lf 999883785980477466) (lf 34636831121431) (lf 34636831121431)) (lf 1549304248486395928) (lf 8925839388) (lf 139646433263668)) (node (lf 3959791659) (lf 2040009) (lf 981902375437156438) (lf 6789068428839538032652))) (node (node (node (lf 9463480452) (lf 720654008926339086) (lf 9463480452) (lf 9463480452)) (lf 68723570810909) (lf 25770836092) (lf 1116979577059901470)) (node (node (lf 10805780631) (lf 8117288050842128351254) (lf 10805780631) (lf 10805780631)) (lf 1818766) (lf 3359067) (lf 1117010363385823276)) (node (node (lf 88521357615255) (lf 990879885126254624) (lf 88521357615255) (lf 88521357615255)) (lf 122060556427418) (lf 963857190602063902) (lf 981884782647132214)) (node (lf 1369121227708629008) (lf 811091) (lf 1144050653720461432) (lf 6789095450437302304780)))) (node (node (node (node (lf 1597579) (lf 7231862344203410636812) (lf 1597579) (lf 1597579)) (lf 93696104730988573316399126) (lf 8121147447) (lf 837765192095219740)) (node (node (lf 9731956877) (lf 6936669407425293664276) (lf 9731956877) (lf 9731956877)) (lf 4765294659) (lf 3211553) (lf 819742001921966110)) (node (node (lf 981886983952621706) (lf 6125039693076896153626) (lf 981886983952621706) (lf 981886983952621706)) (lf 16443449493) (lf 3539307) (lf 1144009971320061998)) (node (node (lf 92370051022980) (lf 103359462211632) (lf 92370051022980) (lf 92370051022980)) (lf 1826975) (lf 1116988374025961518) (lf 136347764326476))) (node (node (node (lf 581639) (lf 8117414146134136815628) (lf 581639) (lf 581639)) (lf 12416639145) (lf 2039929) (lf 100062269456412)) (node (node (lf 14161240211) (lf 990873288056373268) (lf 14161240211) (lf 14161240211)) (lf 8486466154191170060422) (lf 3408183) (lf 981871588507598878)) (node (node (lf 51129505521677) (lf 8191183115727181119514) (lf 51129505521677) (lf 51129505521677)) (lf 122609976533143) (lf 3473789) (lf 6711509044)) (node (node (lf 2751782949) (lf 999907975236206654) (lf 2751782949) (lf 2751782949)) (lf 1603345245797105732) (lf 1035927978779656246) (lf 126452159529060))) (node (node (node (lf 7379454317793767374980) (lf 8117234003248553295886) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12617998490) (lf 14020088513050675216444) (lf 1035947767908483100)) (node (node (lf 7896026205551422750854) (lf 6789095455934860443670) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 51132458688581) (lf 3162439) (lf 119852807651372)) (node (node (lf 52231030448159) (lf 6125057710773940551712) (lf 52231030448159) (lf 52231030448159)) (lf 1777865) (lf 9060122652) (lf 1144050653250650164)) (node (lf 33538393350157) (lf 909387) (lf 1144031962022789206) (lf 666609716033650700))) (node (node (node (lf 10671497359) (lf 8191075022739054264334) (lf 10671497359) (lf 10671497359)) (lf 34638576148511) (lf 3383707) (lf 783713201681711134)) (node (node (lf 12416393365) (lf 8191093041535610290198) (lf 12416393365) (lf 12416393365)) (lf 1728595) (lf 3490139) (lf 119855089664044)) (node (node (lf 122606218076311) (lf 8191345248612301635616) (lf 122606218076311) (lf 122606218076311)) (lf 68725718605901) (lf 1144001175831429150) (lf 1144014369366966326)) (node (lf 3959873587) (lf 2023669) (lf 819741997224149020) (lf 8117261023746805940236)))) (node (node (node (node (lf 7158066364012550996100) (lf 747674508118507532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135802102669479) (lf 7986798647) (lf 95664222879772)) (node (node (lf 1204243) (lf 8191048004439824875540) (lf 1204243) (lf 1204243)) (lf 115462010077379) (lf 3375405) (lf 9371783745845017919518)) (node (node (lf 33537319477275) (lf 7969714100451206758426) (lf 33537319477275) (lf 33537319477275)) (lf 990910679371776148) (lf 3391859) (lf 981880384600621102)) (node (node (lf 1368103) (lf 120952453578800) (lf 1368103) (lf 1368103)) (lf 17114587295) (lf 8926101556) (lf 9371927891819419615318))) (node (node (node (lf 1630343) (lf 972854491232059404) (lf 1630343) (lf 1630343)) (lf 16711622809) (lf 136905775325369) (lf 1116994970222805020)) (node (node (lf 83572884127876) (lf 882786895388983316) (lf 83572884127876) (lf 83572884127876)) (lf 5973286983) (lf 3309881) (lf 1144001175227236382)) (node (node (lf 51131384569877) (lf 8191201130125690634266) (lf 51131384569877) (lf 51131384569877)) (lf 9076798002144061571222) (lf 3383707) (lf 117654455762996)) (node (node (lf 3825541157) (lf 999920069864292414) (lf 3825541157) (lf 3825541157)) (lf 13208400242012121219110) (lf 1116994971095728186) (lf 5460875833932270125068))) (node (node (node (lf 10403029131) (lf 675618012652552206) (lf 10403029131) (lf 10403029131)) (lf 33539064504365) (lf 8523735103) (lf 136347495727132)) (node (node (lf 3825410071) (lf 7969687076654419230742) (lf 3825410071) (lf 3825410071)) (lf 44535388872717) (lf 3211601) (lf 1116992771199516716)) (node (node (lf 34636696870927) (lf 87966299324448) (lf 34636696870927) (lf 34636696870927)) (lf 104576584825608357357961242) (lf 119855693643804) (lf 963870381587398710)) (node (lf 34637904994319) (lf 614443) (lf 119855693922394) (lf 5682272791614206427148))) (node (node (node (lf 11745353871) (lf 990869989521604622) (lf 11745353871) (lf 11745353871)) (lf 69823216705567) (lf 3195149) (lf 783713204902936606)) (node (node (lf 14564139161) (lf 8117396137233185439766) (lf 14564139161) (lf 14564139161)) (lf 1794259) (lf 3375461) (lf 819750793317351470)) (node (node (lf 1318945) (lf 846766893926055972) (lf 1318945) (lf 1318945)) (lf 1810651) (lf 102263507337260) (lf 9371927876426256826426)) (node (lf 12550824099) (lf 2023603) (lf 1035914782559158300) (lf 720652909414711308)))) (node (node (node (node (lf 565253) (lf 76971183046668) (lf 565253) (lf 565253)) (lf 1107986675685277846) (lf 16712130775) (lf 1144009971319816220)) (node (node (lf 10134659219) (lf 720657308400746516) (lf 10134659219) (lf 10134659219)) (lf 109964384813188) (lf 3457327) (lf 1116979577060163614)) (node (node (lf 51129237069845) (lf 8117315074638915878938) (lf 51129237069845) (lf 51129237069845)) (lf 1098999269854576788) (lf 3424633) (lf 9372062977818008420398)) (node (node (lf 100617059360931) (lf 891816085010497596) (lf 100617059360931) (lf 100617059360931)) (lf 14832836769) (lf 136348368306228) (lf 1144031961553010774))) (node (node (node (lf 79791760605869320014184452) (lf 8117459182130410602508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 94905178124558541550665770) (lf 1121531563521802424) (lf 136347495530524)) (node (node (lf 84023517546404981246148614) (lf 999880487445446676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 13490512069) (lf 3473723) (lf 1144001175227432990)) (node (node (lf 18144022454287) (lf 999883785980330010) (lf 18144022454287) (lf 18144022454287)) (lf 1777753) (lf 3506559) (lf 1117012562409111604)) (node (lf 1384615) (lf 135255433986214) (lf 126452763508812) (lf 5682263784414951669772))) (node (node (node (lf 42334217805837) (lf 5903651735997144842254) (lf 42334217805837) (lf 42334217805837)) (lf 68723570860077) (lf 2089206) (lf 136347764326428)) (node (node (lf 5972893717) (lf 6936696430122569564182) (lf 5972893717) (lf 5972893717)) (lf 12249052438445024641036) (lf 3211609) (lf 117653516156972)) (node (node (lf 52228882882575) (lf 8117414157129253093408) (lf 52228882882575) (lf 52228882882575)) (lf 122610379350171) (lf 139646903238684) (lf 8486466144289054965814)) (node (lf 1433742) (lf 8523735087) (lf 139646903238756) (lf 8117243009348296425484))) (node (node (node (lf 3288473615) (lf 675621312126959636) (lf 3288473615) (lf 3288473615)) (lf 69823216607263) (lf 3178773) (lf 1116979577059967006)) (node (node (lf 50031738724379) (lf 8117414151631694954518) (lf 50031738724379) (lf 50031738724379)) (lf 14430134467) (lf 3539301) (lf 1144009971319865390)) (node (node (lf 1319071) (lf 7969840206738331500580) (lf 1319071) (lf 1319071)) (lf 69825364451359) (lf 136348368306220) (lf 117656066375756)) (node (lf 93091568025198314593337380) (lf 8389599349) (lf 3490021404) (lf 7305631306099873546252))))))
set_option maxRecDepth 524288 in
private def p14250 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd411145d39232239c0a8886c8b4323044a0811b107912c61d683dd082e12c229ac17f051512c60cc83b6893f008c01385a0841f099c2a341db87be1054297852d0a4e144c2908537093e12c429a81db041e057c22d45d18a2e223a104c97b11d608244b8449b8a26126a2d0c351020d14a648787f502362262291c2f106f60d5a28cc8b712c2049c41945178a121fec08d89128a13044c09387e889fb07fc254c4fd0a2612a2283c9d307d91416119821c88bb08cc1454395872a1172274c34b0665139e28984fc89c30d4418d44c385d605ec26d8511092511ce28d8473007d0c7e175831f007d12e627d85210a5912ce295851707d912b625680b309be12062928480895b0aec1a344a383ca08b4248c4b3094511e620484778a4214641f6446f8a361382235c52308f1118e270851b0921115e29284768853097c12d8572884f174c2e8804e837700fc0dd84e2863f0c7c239442389c20c7e28d84d8821f177c2f0804e821b043c005810c862f088c10e80a701d20322083c31707e20c7a039c42308bd0196039872900ca1d3c1c6810687d3111c07f837113ad01ce039874c86d71324261407380e61b42121c5130a0901ce03985370a4e097c22387310e8a1014294844e80e7097c25c836b0e7e01cc3a783e90cfe090c31243e984760efe0bf839384d60a22039c1c7077e19fc1c9807313761c8a1dfc1c707d2111c0f7826f047d0dae25c81c704be111c1df867f02020dac4e2874f07d31c8c1e6c42708bd0efe1df874f072f0e5c23043bf838e111c1df850708ae1cc43a282c90a110efe28384e70972071c12f8447047e0fac1f4873105920dbc1ec845506a90dae13b89c283e707cc2934073888e271407c836b07ea118a032c9fd0e7e0efc274846b0a0610a437d810700ca115c229838f0cfe077413e81970e461d140d183ab076e1d22032c4290df60efc274846b0a72139c237852709ee1d34221810700e6167c1c4873903be104c038807508b61b44398874500ca0f341b784050762113c0e581d110390efe3a684430e620efc256852986ea1892256c10701f216841c2873e877f1d343a2840508521bec0ee81970e62041c26a82530e4607a4312841506ea27cc1df85270cfe11bc13e84ad041e02ec29449ff823204ac448432f865e088a214c3df00e627fc23585390852110c22d84130e720e2408349ff8c4a13a41df867f088627f439f80fd0e9a0dcc2d049fd870a041a4f9c443089e271e13486d08b43041c039835705e214a61c487388a1b0b14027450987560f6225bc1bb007d12ce28d84b2885309fc33f83bf871e041a1dcc4f3096d0be61a482f8820f041c37d81dd037e0b8c161824f877a0f2a083c73108c21d3c1ef86d1038a1d34083873f00e60b24127433d82fe0a2219ac50d07b1041e1dc8625020e01cc3a68377067a1b44312859f0e62019c19a43b984a60fe41b5436586ca0d361fc8252867b0dd4398433b88d614a219ac05f10890be617a8336854314dc273418f855a26f2082c0a7019d040e0f8824a818b07c4126407785f20bec00b407380e61d3c1bc846080e701cc33f837f13e501ce398837900e6094c4e38739020a1cfc0c782c900ee0d240ba407786f201cc12989c70e72063c2cf82a105520ab43a482e700ee01bc37d81030e4610b4062822304622792081c3db08220eb422183bf0772140c235850902060f620c7c16d05cd05d619d83f50669040e0e286d080e70fe44fe873903f207c40fb83f706f216842cf8073020619fc1bf873f020e005c155818f067a0d34063410380e60fe44fe873903f207dc1bc85a10b3e040c0ba407387f227f439c81f903ee0de42d0859f00e605d600b82ab0692063a039c379085219fc039817f02e927f61bc837b138e0dac39f49c786f60e0439f81050cfd0efe0cb8199077e1d22214c37906fe0e0439f89c70e710efe1568429077d27ee212845c849f110c398874506de10144fd846f0a4e113c12a824e93f7139c283835507ce0f624fac46f0a0e0f62277c3d90a4e14dc283424f88861d34398874506de13bc12780f906b113be20284e708de149c4fa844e88db11b427749f98a5613a24e6c9cd09d127de009810a93eb09a431244d583e2094a269c51309a90b7e26982de93e7274439f49f180ee077a062c42d018a087a4f7c35505ba134e273853709a527b627385370a4d11d6116803f096a06ee2888474830f00940dd818685fb0bf41b249eb814a028c1fd49e9818e10b406449e7804607d405b49bd885626f20c7c3f707f20cca0c3c187031d253e0d881b5129d279601a81bd009d278e05080ef016d278601b82c3009d277e05782f70215277605080b680c70084031498985062622267c523099d106e20d845e93b711044ec83590482139c1f1846f0a4e113a4ecc44109721304237846d0a4e13bc1ab83e1089d275e12283eb06b508d611a8237009d2756221841504fa116a4e9c5190a4212f21d1c3510745274617b837706c70e141b141f38a6e12e20cdc1f3045e066c10e49cf85ee0d8a4e6c46b0a710ece1d584090765090e221827701f609740e38242939704041234165817605921c8c2fd07220d8a25dc52b0975272602f81d28767062c1d949c785fa0daa4e2c1ef0489270e22281010485270629b8534937f0fe412849bd83460efa4ddc42708c5) (q (ReplayFast.packedGroup 6 0x137c0568481124202cc04d817912a505f621e8991047203cc0be895288f703bc4f584350471118e2668340887b03dc21e823888770ef40d4417d88c605ee0be817b024e296440d41b3836625dc0d78985042e07d40058011000a0024009843b077a10dc17f83fb0872093a21dc56f131a080c04988f1007a00ec04b8991064a02fc24584c7068110de16182ae836706b410c4179823606ca049c1ad02f2024c4c38215130a06bc10c897682f306b4049898701d210dc4c88239085e00f401d83470126261c074817912a6027c45580a7124200ec00584df090211ec0d9c063103505e604f88ab014e2484089803b007206cc066813b02f2123c240809a886f08e421b843b011d06ce0d68093130e08e420f8439011d024e0d981b7130a061c4bb40638126018a52fc0631035297615a82a294b7059c5014a59828a295e02a887094ab0b5414d456f85120a141a7834906a615bc478818302fe0324066822f14a515be1a9834f073a070c4ca8989030605fc0b0845908c215ae2b7856b009d294e0028009009d294605b840b13d5293e0e183ca8137036c04d4a418036037c15e8a4081d703ac5014a4d8042024c0274a4b809a018a0b7c16f1405118e231834094930cb405580c8948f0bd41a5840b063504a609487bf022e1f22522c5fd0be209d42f54a4389ea140a520c4b7090602ca235c0e5148101ae235806a9483027c05b4a3f8016018a51ec00b016d01be03782e68a9f0f5c1ad454d8a9a153c0274a3b89e20dac120424f8586093a0ddc1bb0681093e0df824e899b13342714a39837a06a237cc407080a1be251bc0ed016d26064188981039a265251ac0910bc11526178835c870f0e1c230861f0a92186430e4549870e0d442a4854b13bb0e9c0c0818307930f1c1e4804e8c33119430d4387870e0e2430944fb8842087a1c3c4fb0bd60de41c38615067a187430b82550c22143e28f836f0a4913ee30e84fb0c3611941c6861e89f70e1430a82f10c3a110409d83790c2e0f041e48619071a187c27d860d13ba07ac30544fb884213ec28784d486c30fe41b08252946703a40664a31884228021c1c9eb0a850bf61c182fc8a3b14741d84a2f817623ea516c4e709d928ae0e08194945307ac1f646178c2e10243054a27838e08fa512c42b07f5059613e81648a3b13d428e406182460544030408f815602a41fd405580aa023c03141a183420772511c011001a02440b580e700f2067c0634a2181d206f410a8238943f0064043803e86530eec19482ae8137026c08980b2943b0b1414f4a1b887a0f2a110c3ef07ea0c6210dc22107ee086a50cc0ad07f5086600881908427086410983fa88f7026c08d80b288af015c031406180a201b4030845708f51436013850c942f0bfc19b4a1587f20cda0c2c1850319284e04980689423039c0664a0f80ae042a506c0590215282e13f8a0987be116a503c15110d108062538200940b068c1114a03814e0322287c50f034e0034085420d83d60832500c1f107f527f60c58409076127ce1eb824693d310844f449ef831607fa4f4c40b046610fa4ebc1ef04de275a4f1c4a509b9274e20389d293bb0f6c20b853b13a91ca6203872886730bd419c49d981ca031a4ebc4f108da0dac29f850507a227524e9c265089d105e1d6841708ed272e1f68526938b07bc12049c381d60332248c3ef08bd079e24881e692f7039c06342ad855a0b8a460c4c909b122660df81a48e63029c019472984ce113a2f0c05900f1150e07780b68a6f14941ac452b93d602da292c9ed089d148e22789ed09f11486212845e8a3f0bc41b7851b85920d5228ac02f1131076e13c81da8a2711144f74511838e2302287c1f50e510fa616483e8862f178418b4509857a0baa282c44713950ede1d683b68a0304ac39841298252142227dc1f10a0913e62218522875f0eac1d7418d803a063214dc01f0535018600c8060817f00ac05f40bd805602f205ac01b016901ae014806a80db00a403640b3803602ca152c02f05490a8e01782a2854f00bc15344f58a5613e21f6c53707d9136e29b8500899b144426644958a221252268c51109b5132628d84d089571324255449d89921272246c4f509190cd6289833489e7148428f44a78a42129a272c52109f5131e26384e4898b13cc26244a589e61292285c4f30a85132e29284ca87db14541f643d98a1e0f62238c50b07b100fe238803e847f111c11f4247888e091a120c447048109162238244889f1104227445b8886116a1acc44506b10d76222835c86ab11141aa4357888a0d5a1adc44506b50ec61d583b0806700cc4f44105806604124b0c02313c5243e01189dc834b00d40d241a7806a069a0d4c03503510abe01b82ae835700d40d540678042019a05bc023016d032601980c8819700cc06540cf8066033a066c033019901e6018807880d3008403440c78066031a0cac025032906460128190832700940c9429f804e0a7a41ec4411079230612f810113b2270a45bc3510751226615a831e86030d7c0864295855e0a541fd42ff85fe0c0400b44ad81be007c25643b787b60eda41ec44508861eb23fac41f08160d2c21f44e1881613823a4c839117a049c4b347318226049c3f747298bc2004405381a704451c8e391812b025e1f52391c8c9024e2112368c7fd113e04d44b345e18066) (ReplayFast.packedGroup 6 0xb240f9436b84d2113a123ca11051505e61bd82f106d605e4123853907a2116a1f0c4130702116a1adc41108b507ce12f81c706b60d641f083eb08b207ca1f1c52f09ce27f2122c25f038e1304298837301fe113c1f182448977070c11c41f783ee094a1f2c1cd11d90f3e15089c106b20d5c1e783e508b5129e1ba872889430bc4080835c8927038404584c282cb05fc0b2448d86fa147a040c37b010213e222ac27d0ea90fa61a8840b087d0f9e29389c114150b0617182c1055d0cf607e83730a450ba6076890e855b07e4129429f85920cd2149c389055909064f0804f00620ba2030c40700c107fe4fe818b09f90726391896f115204d440341ad84de08fa0c6c293053d05e625d89f913e60d720bbc44707be072419a4165871e0e9205ac1c302f1019e232806713a2194c11d827103de181c0e380b50a0a063205ac46500ce27443298641059208ec20780b509821234236865304e20dac3258389067a05942fd836d06fe0d6205ac3e90319019e0338465047609744e886e30dde03fc1648371067a19a41bf80b506b105961d283a102ee05fc1a485fb02ca192a0c6c33d0bf5024e1c483a080cf1194033860708ca019c3138093031a1962033c40f08ca0904113840313a206b4260846d04e207fc1b680670dde1b8c07f836b05921ba41ac834907120dfc1d3817f0cd107fe138823b08ca09044e880670dde1b8c1b889a4835b09c44e280ff0359019e201846503de024c0c684c108da07fc033878c848309c40f789d107ce1d0412084c108da1b4c033873286d70dac2a084c108da0bc41bd845b079e0d720b2c3e902c90f9e3a080ff0c4d019e1b880ff0592019c1f3835a80cf03fc0e384470592019c22a8358831b062c0c641ff897a129c3a086ef044e07fa11dc23b04d5012e0258049047106b6377827103de06b412b84bd094e07fe0ff818b0f410836113820c884b07240f9423f83de111408083d5084a124a067c0a9019d07ce11f81f3089d05c60b88a0c8403080429644978a76116a24ac08f019d124e2a78246891f0f5c1e985070a090f5613781ef02020f5214dc22505150396072829a89172554479814510e512162798432890721dc482814512cd120609987e288ff103c514447d906e259409388ba88f7040407d865488ef132c26b447382362012231c2bb00990b7616482dc86cf0e141b3443d822a04a221dc2a106b5109625e835b07a611da210c0ff0d610f5622384eb09e211dc1b583d5048d0fa607d81010ca50ef64568923023620721dbc8af124a046c41143b1925a256c08a8826872b003c4fb43458e921b44095812f0f950d0e459892d0236209a197c1bd034d0ca60d181dc861710ac502430983ee003412942b3833e0782033c2c907b20cd41b584ed07d1015e02b8066854703a4064429b813e032214ac1ef02020bc428389c484570e14173421985920b541ac41f58756062c0e2826313ea125c4e4400d801a004408541db85920dbc29b41b380be098c40541af893a14ca0d6c1ed04ae289a0c6c409097e139c1d840638576018a0c2c037052905f622181da82f70b24289416587020592049c1ef012505e61638a1a816b0dfc4eb40b3811a1422056c1c3087902960df843a813710441db407f884a0e52035c07f03ca01ac2504097870e183a049c1c704e208fa040c9cd08b501b64de81a3065d018e231829a80c31ca40f589ca80bb0fc41fa843e80a71084119821e809b12dc2718344807f0fbc18d4039815e2862000c28503860002004c28f05660a6a000c289000202940518009002603b44c7803f14a6293440d803905720af415a898b13222634185832907f500e60508921013e23c4048887102a2014c00c807b005600e4036804d08fa264c23980d906122642026c2d900c100fe01f82c7132100fe01f82c3131900fe000898f007e0b144c5403f813e23c419282b1051e02b400f809f11e203640158039007e287c0408a571035000604d804d000222ac01c809700ba018c03d8a3e80c722ac000804d103615bc4c88097007205e402eca41131d0136015817d11e10006455804d012623c400089530226049c490881b0ade264402e81ad01a600ac00d8039096e124c0bd405d80f6115a000c8ab009a024c4788063103604d44c9800114a601741cf899080bb263c03d80d30056006c01c82bd03760c8c1cd8994800322ac10c804d012623c4031881b01a600ac4bb801b0072025c00880f501e626444c381fd016a120c2428495077201740c6818500022614059898d0876093c101842f045502ce15b80b280bb00e402e84b7035b0af44c740638016018a049c009014e2484089811b12a6206c0738a4c809b013404981ad11e1024e1638991058a262c161898d051e263c15883250126133c52e41ad8016029c490811b14bd05f60088013005e00b40be898d130a030c16183bd055d05f6017802d131a10ec4c24179810e263a059c32508fe02b626782a2813715bc4c8409381a600ac01c800b131e287c525881a8073004401c8987036e25dc0d68190807b00440d281a703ea289201cc011036606b401e88ab0072263421d8985035e06444bb403d81de11ec2058238807306cc04988f1035a10f44c88325035a06cc21e899100120014008800b00ee024c478803d007600e404b817d085e102c21a834307f6))) (q (ReplayFast.packedGroup 6 0x1040108025008a011c2f385b50b06157c08782270316141c2e240038006001412a82bf00860104022804704060f3400385e90b06157c0e2810f0316171425381af1391001e15f81110b260f342c34005857e16940028073008a011c1e54005857e001a001c2bf00060014003c41b0b49001615f80c9000a001c20d85e8800f0afc13280068193008401282bf079a06ca002c111078200142d985870aea16b42d385af00ff11040e283dd059d001615f8005000f106c2c14005808a0afc0218041008e001420d810e800b01140888007034a0f0415f8025031625c420d85930332178a001c025057e04440218005000e011400185e70b3e15fc2f283cd04ca069411c85b10bb6062c10480cb00fe031a001c2bf0222010c0208005008a011c00185a50b4616142b983cd0b2a14841cb80c90b32158c1f58279145d000e022804303c20f3411c840306ba00140018521072e0bdc064810b041e0f6428982270a4616a42b284bd0b4d0f660018111008201e40118021104a22c447a88751252054408d8544841f083c2518580841f099410741b38b06157c2ef818b036617121aec35d0922078615f804300820114023810f0042009415f85830bd209940c5880b03c217121aec3ef057e117c2d2433583e2088a177c40913dd0afe15f8581057e170c17785dd022216441ef84430b4607d42ae42ef859227442eb42dd870a0b8a16dc8ad103a049c4aa42d3880a0b7215fc465057e0444011802707da0b4c2c285710b1e09942058a4705ee0d72169c465008601040118027008a011c16985730b3e102c52382f70b320fac16e859a85a711942218023004e0b4c2be857f0756291c24f835109c215ec1b689e90a8e0bbc20980610ae90b4e1ef84650886010c0208023004e011402381c504ca0b3c2ed840b148e0bdc2e482dd084d0b3e13283ab03160b4c1d982cf13a614bc24d842906690b3e16782db09820f62169c26509ee13fc27289f5093a14b40e982d313a510a616881d287db1014203859c86bb162c16e858c857f15e415f80450222001c10181a5004a0d741e085890b2e16f42df827b031606644b942bf857e0d7623285c0857f0c742d3418f93a612e41d94111831e102c0138023148e153c24f84e105ee0db417781110b9a175c2e182c906f60d5427684e70b02168c4fe85dc8223063c2058027004613841fc82f7022227c429b41f3880a143a088c3ed031e102c17b80050006044415f826b031e009c011840b05ee127c1f68043000a0d7452380cb0a9e0084012842902fe0e6c0f989a71302240449b81530ac110a601180210ace145c44e8023004210f215fc269057d0fb60c7840b004e008c523835d0a9e110c0218041008a011c2a88555093e138417b836d05de15742ab855305920dec2a6835503d6101c1e084eb082e15621aec18f063b0d444f442bf885215da0f9c451008601040228047057e14241c085c6831f0084012856f063a14342d185dd0316063c2dc825703e609ac40541f380be15720c7c31d03e614342d185dd03160fbc2b78043008200840128045008e157402f835d031e205403683ca86bb010c0108025008a08e4289880883e7134c17b831d0a9e07cc206856f088614342eb85cd05920dec17885a3080617741d589fd09ee0a841f6847f06ba07b42d980f909aa16e2286c1f308ca153a269c023004e0bd41a4831a863b153c0f984650b010bde011802705ee0ddc18e421985ee0ddc1b441f38ade153c2f2857f0432134c2e5850d03e60ddc2ea44d38bb6101416e89d10ba90b761bd850e843309a42ad41f38ade17941b7854f0bb610142bf80230042009401382f506920c6c1f9855b0b3e07cc02f836b031616dc2978527101e134c150880d04a60b7422c80f9043115be2e0854f08ca170a2a7c54f0b8a153c2f4854f0bbe15bc2ec836f0b4a153c2ef858307c70f8c4e9456f8a9e17a42c183770b4a062c2af8021004a0dd402f881288f30eac23c456b831606ca2b4c8a51006046c48b4567804600842e8454f8046009c2a0c45f08c20fbc1fa854107320c6a2a0c023004e0fbc1fa831c8a770fe418d4537800a000c08582528a670fcc18d4531922a281c470447394760d5a223c8a708e6246214ac7c9113a0454447423f85e209bc207844707fe08fc22682948a4716ac2cd82270ba9144e2d985a3044e1792283c05f1011063e4f8818e83c3017c2af418f93a207840278023004e0de44dd85070a12063c52383ca8a1b008c0138349020d142615f837f06fa173a283c379137617642b483810b8e26ec2ec85d70a0e11942ea45078046009c52341e1806a00c40f042bf8ad615a41bd8566831b0afc0c645058cbe13f6033863089e70fbc279845f0c7513ce279840b0c6d13ce232863880c70c9403144f1882a07bc0bc406b83861432028c05100d5138e0738a5a89bf119435644cf80ea077a23dc08d03c9108623d84210bf913360df81a88987130c30444c788460d1a026c3250099130e261877904d218ea261c25f04ba198a260c49d03a5069e0df81a6897f27b41b544bd86fa143a251c55d04c6168a1f5c26504d21532100c201089d0c2e1c6846085970b2c1ae409f813e2762122c24504fa09ec33a42458e0a09fc34641a38372128a036c1f103461354185806d043a05be074816e83e70914236837301fe) (q (ReplayFast.packedGroup 6 0x5fc1d3834f06a601bc25e82128a6310343b0452d88ca1d92286c4650f2510ee232871480c3101c133844f00c2149c1e9843a865f101c0ed4223865e088a198c49512d506760ce81dc855f0abc19887fd02261f2a21cc50d087225a2291c4d3122a0584465436981aa0384452436186c20da228ec9331342054c47e415782ae05440a9885c82af055c0a8450d887214320a8c879127e0544483448b929a24340a9848a8a2f26d448581531295144e1628034839f26940e788388907036406f887e8873120c21288db029e234a1fdc439086a0fea269c15502b62382241c141027a241a05ec2070179051643c8907028a25a2098c4d30262120a288c7fb0246244a0e5c95d134605a44d04187839625fc0c389908a1b246c0a988e8862b0fd418a42578c72189c12b86068a1309f413b862a84db09b404b850904fe09ec2f745098c6609e42fe41d18cc6032430441cb839620840e889788397073c0e5881087e30fc4522450784d21b2a282c25f04ca1882260c6390982197a27ec4fd0d751406437815d11d113f634a80670d1d13c602a82e68947128c4734493892621b2274c8bd127a046c41c44c189fa198a24ec4c10939134e2698147028a21da269c9050296216a260c4c1028e04f449e44c191b2050448244bd845e0a2a0ebc2770a2101460eb8050881324e441a811b117109d633b86bf04ea1a520dbc0a7141d02ae1fc80aa81b709c42044041836e010206ac0db01a9080620382008917241449e8155136d0016245800510ae051c43343e587ca1f7214bc8c31286046c41f4189852e0622254c7d9026a21f224fc7b9026a212224ac4950f9a04bc46140b9817212a424f87e3026a222224fc123023e1f0224dc49b093e228a24dc49b024e04ac420418984d607dc0c444b9909e1ef408d8862826f047c09b44b781f603f43ba412d825a258a254c5010172046409787be826f04d409b87e8823b046c08f811d105d0dc625c837509720dc43574481822e12a44af444780d204a2213c4070a1d02e62138446800f17ac2f885ef0bf6001c2f6408f890202e404785d2827f2314420811b128904e609f810a8263239c0ae886c825b20d409388b8822f045c25b882f022a24d2092c12502721f8a08bc117026204b225cc6a106e61a6a108c211097204bc09587c48927124c42744b99046049c457448181722362213c501112a04543e9429581ee08e2094c129052a109c2408888896f04bc08c87e8825b04b43f744a9900a048448c44a38fbe049c442449f900204d44b6449d91ce259c0a9891889371f3c09788c4892b049c095883e84232564108889a88eb081c23a40f181e214aa249c12702561ef2108c1350fed07e61d583ad0f6106260fc801680ef01dc00b408984220622041c4930112020a249c083011a0214400413f80b20b9a045c08b027d12460a98912805b00ac016413f8a6204fc42f815d1195109609e8147029224fa016c02d005221520d6c2f10359022e09f84250296051c42840838922020c045881e89231fdc0438956887f21ac03f8962865b10fc196884688ff0d6c22d445d914622040a2884c81c3036c06f80d311c9035606a80e1110510fe0a2814b10fd0cb60a3884a82f30cb40bc443d8a0a18e2219c4290d0e09ec337442984fe09f43804129852a04b40944427823a04843e042958a2e0a52212c8d3122a0514430413f827e055c0a0815310a504fe298813f027a216220dc26f0c6509b6136827304de1832136c5eb04da17ba208c41905e20dbc0d64409820213c21abc2f106fa0d5a1f8c27f04ee025a1f6c3f307f20c521f5c28f14a90f6602c81de8547029c15142af9122245409387ea8353259c45e8113127906260c481a8830b015c04a40b98172174c09e814510c5004e0c28013055d0f2e2108696879303f4040435d848214f202ec05d06350d6e20a841108261d7a198c11b022a227a193c7d5105207f440a41bf837e21143ea811f0fe106fe0df894d026a225a0dfc11b0246232201ac035037e013a177c6550c6a09c431641fb85de12a41d94187839a20b200fc01f0dee09fc33c401f84f609f4336401d803e007400c880e802b061c0ee4013802600540fd40038306060400142ff80e20b92003c26d000d0bde0cb809a85e7006404284b6859f023417642cb84ea282215fc3db06b50a7e200851d08650906222829e80ef01dc14b423582fe1172114c38113a9000e00183c88427000c120420f80062772104c003142d07fe00182fe80ef000c03b41e1800627920d9c00313c1005e0018016809f000c027408187be02020d7c3f7087d06ae202844e834b06fc0d5417987ea0fc424a40bd81ae02f20b4c2bd0925001e0f680068223104c0bc408188260202087c2f3059503360b48a3480c3110403040cb881207fa064c26904ca18a2055c223043a02ac151408f827e216a03fc14b02ba238a039c14b028e2172023c327138501160748a490426031c0668331011d010e00182348043008432f87ab06e21e3a010c02106ea0dbc328404181ba07f4114402785ea107c274402583d6089c1774023936620e416b89a8804318fc1b98786800f101c12d8424800b052c0ae88dc8007000c00282bf0222010c0208045008e0f0420d85930bd2160c08785c500fe178a001c0050086011400182390046009c2a082bf0086) (ReplayFast.packedGroup 6 0x1604a804306ee0e9c1bc836d001a015c0c980050d5e1a8435a86a90cd21a0402f82f1031605ec3f981691021001600680f9074e0de441e828904920a2c15189610312001400e81dd00da065c01684ed007e1e9c3d087410dde026c52189fc807f0d6427c82c90efd00b6273824301361d2c3d789fd0de500760c980f9007e10ac18b824f003a09fc38b87110dfa1b1c055871c803b0354096847d0a320b6c016849101660f7c26c846f068202043c487a10e821bbc16681f4800b0a2c1518193003a03e4025800503aa077c170802d04fa1d9c3b186d90ed602ac392402d81aa020c096847d05b6124405984d909ba11bc252834103ca078c0da83e5064a260a002c08311321784002807f084a00b406a847d057a0c7c4a781b1065a049c40b41898f3e1eb43d986f50ea202ae1ab8a2d13f902560218377074e0de41b680950156062412a81cb0d620d4c3514189937e0314146825101c3038429940ab812a010c1bb83a706f20db407c800d00ae064c055818904aa072e288852f09ce119433386b313fa19fa0c4c4650cce1a7c359856b0cfd02ae35886a30a6e09740ed409586ee0e9c1bc804306da0254055825509aa08dc20a84650396077c1708075069a062412941cb80ca1ca4297852709ce2704505871b13fa1b12055c0c5051a012c0708446812b0ddc1d3837900860db407c80570512095404a81dd07b2020c14581971442277c4b0831b01aa0ff40e5844f015614bc13e824301360934036827508ca1e9213ac1db067a1dea126c52d03b60cf43ab4095874e0034144824904aa03e41bc824d04ea020c14581c30546258411880d5007e0f0c215804f062e025402c817113be00f41fe80ab04fe0bea055c51908fa0aec13d403f834e088c055803e85f710ec0ed833d0e1109ee096847d08ca131c1754275820a0a2c070804b01aa1784002807f08ca091428c847d05760d1c21180b2849b09541d3823784ba072e1bc844f0a5e149c27382a10aa215343d189fd0e85010e021841f07d2102c072c383148d010e1d382370602039420583c1074e27a4021821304d6004c09e8275039508de1bb83a700ba0a2c1a6823709c210d452841f78a86028c126405d87820e5402e896109c20bec0b8843705c9017602e8437014205c4172417983ba07dc26640e584f60e4a021c0e502f21382009c28d078e10d4021801305fd09ee18e83a706ee0f041bc836d06d605f61e48a2b0a6a069413d878b0d361e143ac87830e5a1b8438581eb035606640e2817c84f714d41ee835b0866149c4e0841704f6282c13e870284f71a2c13d86728867129c0d5873c882f0afc23f83df0e250f7622081f90f521e8c3a186f10e3215140c5818f03560f740e28975059a13ba1b5c37706da0e9c1e0837900c10d4e2a78407080a1d1a030c3c906a6018420b843306d5105e20384050e5d0dae1ad844106d603f434e867b0cde1a1c34c82f1082d0dae1e7852706d61b7c04086c280c31a8c3c0875d0e6a03f403043c983ba0c24266435386a60f242038405003e1d1a1e4c553003e099c197850f01fa1a2413d867086a70d4c20384050df21d1c39b83c90cf90d4e2a9855504d2099c1a986c1079219922aac50f03b6113c07e85270d4a270415f45538a6e153e287854f03b515461bc80fd06ae0d6416483890f0101861788060879703f41e5454f81fa1aaa2a6c6eb0dca147c37845478cc6190c32686550986109c31445298a4619341be86548a470dfc1c086448a231ca40d5867c884b09f413f8706828710e40a18523084a234a269c6830d7a089c348449f881a104c32442718d2609c43464497829e148a20dc41b0c750d9613b8638835f0fcc0d742f986920be20abc0f902ad0d861b083648287050c26940ab87ea02aa02ec40b00b90bb616a82ec892710dc1e281b289230af42a7445d808a0a2a21fc11510310a9642185471291098e13186808447088c10f414b84ce09a4332407f825a117403f843f024e1eea098c12b068a052c0ae84a90261050615a82a511820baa095c4930256127a09ec13d0282124446f449581fe1a4a0a0c1470282234209ec95d11f604f44984331927620dc08d88ba826f04dc3e48123111d04d61988495114204d43ff42c5858a041a187c69301fe1ab2078c30f01e1044e089856889030ba4145434386920e9a028c1b900a104ae097812b0f6d038607784ba81ab0354070425984b214a2104c175006e0822092c82f0a9a24d208fc343024a048c08f87c6824b1f9c09a888c822f120408b81250a210da648a811f113d0386070836901b221f217cc2f5007e0be2089c1130fa204544494113824e044c3f6425984b21f0c08a888a84b3049c08987e48427084c12c84968a9f0adc15d89b883770af40dd454d823622d20e9c18b03a5151e08d88c68a0f271c3a6449784c2141a1a9c49706a5084e12c82130e550966131825904ce1b7229bc5370192099c36a45458e321ea40cc87688a83245409187fc87630ec42a0812f02321f9a2a0c91102461fe220ac413082914c61ff84070e71018620c8060892f099c13486cc882f0f7c13d81eb082e125a036c42b00d9105620a85308a6f1d4413186f48a6b09a413386ce86a71cec13186e884bb0ffc3a784070f69084e12c825d0da501be0bf838f074e0d3c1a9806f0426070c29a44bd871e)))) (q (q (ReplayFast.packedGroup 6 0x10c41028463123e144c2d0418f8642080c09d80bb14222362022c04507e6292410a819282d30bd40c7416782ce05a20fbc8bf112e054c443404d81a6006c01582b7009905661fb852a82ab07dc0ac815510b107de430815f11a507ce0dc82f283b7101c03241d783ae0c2c32641d78c9611940cb864883a30df425041cb84361cc410e41b1800604f2095c12b02c607220d4c1a913fe0da20d6c389066506ae1f983ef043d06960d3821a83330bdc0ee40138bf6004c0cbc003024f0d4409e40138616004a018c031024d04f6018813c81cb00c407240d580620352070c03101c10016018800480ef00c403b40038062000a035c03100d50576018820e82a300c40ff40178062005a027c031009d052646d886502ba054201bc14910d100c601b803105c902061b7808083270fec25d418f8442041c0c6833283131adc35984650d6905f61ef83e0825b040417881ef04de04b42258472824f0e6c093417b82b6055447d417987a615220b4c0a712f5052e1f78314828f070c0d9414385720faa072c1830302013a013c41f07d203940c68389004d0396205841f01c904f600283a88137084c04d412d883206b204bc77f012e0c2c3c040978b76119404b877c822309cc13f863a80cf019c4e88614812f000c06a88b680cf019c1c38143079a187c1f88143079a187c033813d0c26025c096811103da182a0a1c13d0c26019c2f580970c3a185c30684110c2104f609e85210c3d04f60338097027a185409685eb0c3a185c1bf814303b618420a1c0970c3a096c305413d8a42187c30e854b07220384001861880cf019c1cb861e80cf187430c8235071e152c0bf80970c1a019c30d80d5074504b607f81010bd5026e04d82568253108431d83cb0eed049e1cc800481c3001407080d5060e0c0c1a7839314020a2c2158a4e822706f40ee40e1800a02b6056828a81b710e424b814281ab0d4400240c988ca1c62061c27104ee115434940ab881e083204ac7eb028e1f5a041c0fd0929020608089da80ff03f407f869480db252c218892e80c3119434f401d88ca1942009c5fd08ca17e2003c0c30411001604a806d000e0184002801d074e0ddc1b683790026127c03f86410ca6192c21e863905e2146c236853f0596187450e829d05160ca4527401380fe198a003c06d00c20ddc00e8081000e192c31c83a706ee194c009831d0c61004e06d80aa800f0e9c002801d06ee0c44030836d07820c741c7810d04d6026c0098007050e28cc09e4081874e0de42a34061800a007403083a706da0ddc1bc838901021904329864b05e2146c27684e70532181c31383b30cb1020604084650ca218fc324862501aa109a040c64d0cc6190c32a866107fe07442874061874e0e3c1d38005060a0c441c4837914620ddc41e801d06da038403086410ca6192c318862708260bc40f5851b09d611e432c4061803a0014030837706220c1451883790712038414c836d078205e406483870a7a14e4273824313f20cec0418081089612c41d7862e81c320f432686630c861954319862908320bc428f81eb09d611e432d406181c20e9a021c52900ba17f200ec3a7071a00741d3402d805a098c334402d80de052a00ec39300c20384037802d000a0ddc189838906f2010c094811304aa049c26a837905320074334868f0d021aec35a81eb086207ea093c6a30d7e1ac412e855280c303840378379005a00141b684d506260ddc1c483c1008605e403081a50d1e1ae433b819904b103861af806f02fa0012016c3a7000a00b409d83130602010c13581288087015401fc18d05c900b6002804307120c44189837706da038409d802d02fa1352016c13b053205f41bc813b007e00b2070c29906da0382021c38906ee04ec002831306f20db40308043031211940968169031a049a0b4c5310f2603f40c74127824e135417f806900ca0abc203827d067a1d92093c41302d203f4093827f02f5063e3be81db0f25062609d817d872a28720bdc7150df60cbc38641698dda1cfc38a83e713a504b61338506824f0f3c29381ab0e521d12021c13b06f20a6412e80430aa61bc43a1818f0f4501861e0831d00c205f2016c02d055d03863c887ad0dea154416480e0805b09f43b3875b0db20b2401680e180be0b7a002c005012b0e341d3400586ee00141d3405d8a4617cc1bd85f4800b0e24002805d0c82194c164836d0ca60de432582f106aa13b427386070cb227f4313407f871e0de403f84650ca217e431b81d70c0901fe2fe86610c86195431d860902020ffc12f81da80bb0db4002805d06f20db404a807f08ca035630282650c49025604a80810a4e0a84232863f0ca2147c32440c9879209b41c383df08fd026e282860104b617fa02ec3930816017420f8a4707061fd202ec3c106f2017433186410ca6197432582c907b60bc41aa846d0a7e026c055c38f0bf5026e11489e90c6101761c7805c812b190c32a865b03e6193202ec3c106f227a41e4805d04da0e1c03f83df08fe14e419d808104aa26fc27081f70519020e2fb86470c9e123431e40818356113c203862280ff190c32a865b0c9a182420280c90a1d0016037800500db0e241d340438f161b9425f8550807f015422e808a805b03f401f4005800a0e4a00ec4df08ca1acc34f81f30d4d0016021800509aa0d3414580e104a5) (q (ReplayFast.packedGroup 6 0x44000403782be00da061c2c701ee013a05fc9d10a51018e33384650cd500a6094802908ca018a05ec3490009023e004808e8173032438a402188620082030c0610d4502be0dc81ba808f011c0b440ab8db20c2c36d8465032e1b5a006c00d0216029c10440a3875a0f6c120409b87020dfc05c409986120692049c35102b902361b980fd0a4a0d5a044c38b0685021e0f58403088a103c05d82f1015612bc4fc8179096501de1be8419088204b4224807680fb0584251407783de09bc178848f03a20bc41ea406b82ae0522034c3ab038a0294238404585a2074a011c50908350006000818301e6070c0d982e2800301f401180f302fe0e74018801303060a0c0d881c3036603941e1838d01260b7404681dd0112092c0eb80010a120bbc33081f90c7608fc3194001873a00c4049828301e605fc0e180e50786008c1c6808d03ba022412581d7030606cc16e810d008a0754172807500d601a41588013044a085c0cf80b10136147405e808705d61374252810700ee14ac00084f303c607b413b80cb0cb50236009826d00ce040c088407d804603cc0bf839d0062004c0c1828300d6052c1f6845f04960d943314023806203cc1ce818300fa008c04689b1038601ac0d989ad020e052c235833912060c94325408d838601ac0d9864105b20b54419805505c901f603e80238062265c0798183050601ac50981cf0046180a03ec283006203cc03e8183089a262404681c300d606cc4ce899f028611dc04c407d934211344d9404581d20112008c0f3002101060aa816102c6056c428403b885a285410f4011807600441748183006201ac020403b85ce00440378283019a030c081810d06ee02ba008ca13038602fc0088183028e0b92008c0110506031404d4011845e024402782b1058e01ac0a383c3032a00441cd82e280230a0c037807d00120d9c2a1846b01460dc40a580110002088c28e81d5011a0bac26c84dd08de12940f181e5030e00ec0da834111d60c944be40c3822602fa057c10d00b20d8c0578108817f000c11c4047814204e2020c107001f03d4037839d06920d3c0c1804f00820f140ee82e700f2003c02340bd8fb620ac192882c800f002c008842d000d02e63ca879706f202dc001850c816f03841d240b18c4e0c2c3148465032e0192054c46500c9029627289fc81030b24040409985720bb2016c06f0059020e1f9815880ff09fc13c876c80fb04dc0924063861e020c07d877280b7016c480893702a6269a02dc17b12620584468405387e614ea017c9e308f5002602a8008805312dc02d400980de00a400480ed147a00bc014800900a602440ee807880a7024407687ef00a601044a4405388d6236404880ed128a036401a8513058625044a182d7051e018a004c3a9005e0e944a287ef00520c344a082b905ae0b844a180090996135c1678924808f0e74160402f805200bc41c8121022a26944b3805104d500be014802f08d601f403f83b10a8603bc00880470406082c02981bd147208e420e8a5080a710fc4a84047805e00a408b807f0762150c051805301620264129806f014a0f3410c8046814b01bc34280ff06ce1a2a04cc06f04aa094c11986790d0a1a3c11e820080ff00bc14d407d8fbe0454473405388d61272023c047025100be037802e80830b1c01a402f805203b4017805106ce01f418581290082279c029804702a623dc3ef8283024223fa03ec36700a201f4185812880fb116411280ed0082279c27d804702a603f407d848b0ee60e742188908808f0c3c232805a8083010402380030185016e03f86ae80a303b415680b6808f10bc23284fc808303f407d827d0ea500be2358029817200a40208283076e047c2748047005e05ac07380510406031c50880a905fa14841c48253037e11640944051817200a402083b70506047c0dc8051054a10c4071822d096a1344059813e80a302e40148041076e0a0c08f84e9008e00bc0b5839d037e0d9c22c815b061604a426a8690808f06e402080b9013a035c1038153017a12241dc84c5045a10c4152839d037e116411d82808083049408e81210fa500be442811b0fbd00a601788950fde04cc09280290172024414183b7023e010416382c4808306e4042804f0382247402081cd03cd00be44a87ef005202e406880e701e6236408f802b013200bc05f8487008e07cc1db4047817203d415282bd128900be05c80f5054a039c46c8323064a25341708296805302c402d8133024a02e408d84e9005223641038283023d00a6058805b023604cc0928029005e011c15284e90172080c0b58a11064214841db8389010a06fc06f84590ad9011e27480b90406014446c816b008e28440df828313f60d2c22c84d3023d01462748051040e047a028c283017100be02d80b1097202c402d8133024a00a402d80b905060edc08f805109d100a602d80b1005e12e403e8028805f02c402d820301720374152811b031e04cc0928283076e047c2748085040a081c06f891f11b200bc51180a5052d037609d80b100b604cc09280b90236006c1ce813f037e0a0c04383b7023e13a406e81b902c22364508832b0a2a250a014c0b100b602e425c8029054a0e740df816309d100a6058805b023612e401480b9031e037e06f80b100b604cc09280b90236006c141818303020edc08f84e90372) (ReplayFast.packedGroup 6 0x400981df00b2018c08580a1005e053c0b080c2806f00dc020c9f1005b2744016403b874e0a2c0898294806f00c405683a8805f00040e480ad000900b61848181030600ae0ee8019099900a610f800f05d206040c1802787ea031a00ec28b0462026c09e81dd058e078200bc05503bd001e212876f04f21c82000c9d10002001c0cb865e800f01bc00980010616198c303800704fe09f40338631065202c432e81990a0613d44fe8658800f0004037800701f2002c1c4864b0616198c009865306fe005c303801d01520afc033865d09aa067403c81a1016202440c88659031623b200ec001002e194c00380f900de002c1c4864b05e20c2c331840d088614e432c83ab080212cc0f48252800f00041858663081a01bc009865306fe001c1e883d708b614e44fc854906b2192c1b683890692011c0054007803a001c0378349071204f4065800a800f01bc00e801703be077403a830902a20d241c48293000e133200ec0b100de004c000830b0cc6194c1bf864b010e18c4037801300020c2c331865306fe007403383290cba19041d683db06ba0afa00ec0010c9601bc009830b0cc6194c1bf80a90a7227e404085488003025c058840704aa00a40cb846500de000401489d100ba017a000c01d005200ac009837f004e0d241c482e7027a000417180cd049e0772015c17f0111007601489d1004e0072014c30b13a21954014836f0c8500a6304865b07c602c2011c3a9030a029200dc02d05c900661e283c3009d005601b8072801701ac0128181001e0b8c0c6825307e60fdc29580528003002c00c800106162744049802880170c2c00c806b0026000403f810113a2194c32a846500061942000c001017e01aa000c019002600ac0a9801b067e0c2c005806b0002008c01781f711f21354058826d03fa0054477402380ee00ec011402f86160064035801313a2014405c807e8057002c009801900820154015801b00d6241c4cc809d010a00044cd81b9086200bc0fb89d100a201fc0cb81010ca100be256804d135606344d7400b802600640208055005601ac091811b0916002c0fb402b8fc2054c41d401b80d6004c00780d70a2d0066067806b00320144012401981ae2744185806b001e006400d804302ea063417c401b8032004c06b804100aa01ac00780d9005e24ec46988910fd6120c0158323003604cc0428931050624ac0578408805f004c03580d70082015400c80d901b60c2c007816111ae1f5c43d813300b60a0c46a88cf005e10c403a8064803301ac493801301ae010402a87f1010a00640fb88db01a6003c4a5893f01ba04cc49b894705060af4497806d037201c206ec06b124e004c06b804100aa1fc404288db127e0c2c007800104da24bc03681d5040e068a06dc00300d503661de81611199035e03580bf0049033e26a8024817f135406b40b984ee04a2035c343004a033c05c8252806f02fc01b8859029a2382020c04100d501ce039814481af059c156897a81a32584240401f8276007c39382790dfd01ce0398500819f036c0b98012806b00d41e181a68197033417340c38952128a060c12b068902fe01b814f02c6214a04ac12f0232025205dc00f074101c60158474802f09ac04b4007800e10b40d6833705520aac0608071099e005a038c2b3033601c402740ab87fe076a051c0a3015502e60f880ce816702e438b403782c200da054c27f02f902960e180c28123192c05d863080bf017c328850f0c7d01e65198246801711ac00889d100a2004c048839f014a01e40b088d5119e235c00588cc80f30e7c03c40a5873e252c4a38927001624ba048c30b000600a203cc939124624ec495800b805e002c51b402f8372024403c81d5005e02ca051c27d04f21b22031c16d00c501a6145800f035d018e0538a0c80c30b8c016c181092500961358044802700940cb830b00c600b4009818907c60dd4030402d81521a0a012c30b0d7e065c35d8669005a19dc0c4868113fa13dc27f84db095601140ee8255049e066401286b9137a1a3a016c30b0d7e07541ef8681032e1aec334830b0312062c35f840d005a0a2c112813d067e0a7a016c02d0616065c3348189008a09ac0f8830b0cee1afc22186a104a601a416480cd04561aba022c285018a0a22016c6690cee1a3c340802d032e071435d822703d60c2c35f844303121a841d581fb014a12640228470805b00b4009409b80e2077a03bc07703ad025e1428001051101de03b84bd06420c2c00980bf012e198c03b831d0cc20ffc26186430a1e026a03bc30b012e198c03f8633077e004c03b809b93a2195204bc30b00fe025c30381c713a2194c0cb84c105e20dec320865905920eac04d84ed0a3607441b681650025026e16480a302ee19741948066812f2744232807f032e1814328863f0cae097c16940818592190203fc07f06a206c403fc6370c721194185863a80cb04ec122807f0e3d017e324806f0d4e017c1bc846101361e7202fc6a70f361b9c134809700be0e143c980fd065e019202fc79b0d4e0204185879d0dce09a404b84f106ea017c42288311076038413e876109aa0a0c174806514560c9a040c6a70ee20204185879c81031144040809b93a2026a040c79b04ee098404b808113a21e4a064c6f10e8619543d687a307c60dd43c540c78356086c289831a818b))) (q (q (ReplayFast.packedGroup 4 0x69c10e402780de0074005800d019a034401f82f88033011400c801d050601bc1d3800b12c2274402b8027006e04e41718307077600e2013c0130002005406080bd0545006614581810306006200ec01d001a0c2c017828b000200c40378389002600f40258a33000e01040478375004d010603780310bc2008a01ec00100de004c1c4801d051608941448255006200bc1bc800d06160e1411783a9016a0cfc05284d5076a10ac078807b01f205bc0118057066a126c10882e100b205c409a89df007a0ad40a083fd05d60a4426c84dd0992142c1538041011a043c233846909d6114c2424041907a02cc0ec827f0f461bc43a181f50f1500be093801d93a20072013c4290e1e09e43ae401d871205fc006801d019a006e1ca8183003500760c0800f0736005e12983f307f2020c18c400d805e07c426a800d0712026c00b8181001e031417484e3004e087a00bc01d005d003600680e1002d00360178041085a27444f884d5001e0f640064041805e27c426a89d1072a010200bc9d1005e13544f8801703be00de000801300c600da020c0b70306018201dc389001500de01b803b00fa072201dc059007500de009801500b2000401b803b8142273c08540378392053c0b084a8805f010401b802f01aa00ea017c03713a201044f8800b002e) (ReplayFast.packedGroup 3 0x2408f800f04a60cc40348020801b04ec01d80050276027c0018a1103520002003c08b0302003c00b400589aa001400380c512c2003400a803100450036000800300aa03841a24007851600140f88028800b04ec0f8800501ce000400881cb13a20c24031818303be00d2002c13b000a27440db400588d600040018345000a0d24075400380320074001828b016a0e9a001c04504aa0004037801313a200341858003004e00bc00380a3003e01940558465019202341b983e30f3100be0c0806f003a002c0138a03018a00644e8800d0131009e02280c5030201bc00e800b049227441848019001a009c0b380a70066)) (q (ReplayFast.packedGroup 2 0x4c2007c13b000e002c00685e113a20e2400d400d800a04ec016809b000e0004004800308ae03441a2400b801600241d2400b8176002601882e7000e00140708183030204ec4e8830900560332003c13b000e00c4005400780060034003800900020154028808f012a1502004c3610006000402a81a90022) (ReplayFast.packedGroup 1 0x3780250026001c0008009000600140248183121e015c1a24005800a04ec003800b00020e24082800d0012178422b800f01a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14250 : (runProg 6 (evenMask 217) (s14250,get4 s14250 0) p14250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h64 h78 h88 h90 h95 h96 h103 h106 h112 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u112 (R u103 Z2064 103) 112) 120)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u118 := (R (R u120 (R (R (R Z2909 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2910 u88 88) u104 104) u119 119) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have good : Claims4 f s14250 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6787 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1311,(R u57 Z2948 57),(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u4 Z341 4),(R Z7047 u104 104),(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1576 u32 32),Z3413,(R (R Z4950 u90 90) u126 126)⟩,⟨⟨Z615,Z7254,Z615,Z615⟩,(R u121 Z2125 121),Z3784,(R Z5210 u102 102)⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z7528,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,Z2420,(R (R Z4182 u86 86) u126 126),(R Z5679 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6824 u88 88),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1392 u95 95),(R u121 Z3029 121),(R (R Z4785 u78 78) u90 90)⟩,⟨⟨(R u65 Z418 65),Z7075,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1765,Z3545,(R (R Z5000 u102 102) u126 126)⟩,⟨⟨Z660,(R Z7333 u88 88),Z660,Z660⟩,Z2189,Z3861,(R Z5312 u126 126)⟩,⟨⟨Z956,(R (R Z7735 u95 95) u104 104),Z956,Z956⟩,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z4304 u90 90),(R (R Z5826 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z6870 u104 104),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1470,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4847 u78 78) u102 102) u126 126)⟩,⟨⟨Z529,Z7148,Z529,Z529⟩,(R u68 Z1853 68),Z3595,(R (R Z5057 u86 86) u90 90)⟩,⟨⟨Z708,Z7373,Z708,Z708⟩,(R (R Z2264 u42 42) u48 48),Z3886,(R (R Z5395 u90 90) u126 126)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R u120 (R u116 Z2697 116) 120),(R Z4502 u102 102),Z6733⟩⟩,⟨⟨⟨Z250,(R Z6923 u95 95),Z250,Z250⟩,Z1510,(R (R (R (R Z3261 u95 95) u119 119) u125 125) u128 128),(R Z4902 u78 78)⟩,⟨⟨(R u4 Z564 4),(R Z7193 u95 95),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u103 Z2021 103),Z3727,(R (R Z5130 u86 86) u102 102)⟩,⟨⟨Z724,(R Z7453 u95 95),Z724,Z724⟩,Z2334,(R Z4050 u86 86),Z5478⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u57 Z2917 57),(R Z4692 u114 114),Z6761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6795,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1349,(R u57 Z2955 57),(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R u4 Z351 4),Z7053,(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z3428,Z4957⟩,⟨⟨(R Z646 u78 78),Z7283,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u106 Z2175 106),Z3803,(R Z5249 u102 102)⟩,⟨⟨(R u65 Z851 65),(R (R Z7643 u88 88) u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u112 (R u103 Z2432 103) 112),(R Z4206 u102 102),(R (R Z5685 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6836,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1415 u32 32),(R u121 Z3039 121),(R (R Z4798 u78 78) u90 90)⟩,⟨⟨(R u65 Z427 65),Z7079,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u103 Z1796 103),Z3568,(R Z5027 u126 126)⟩,⟨⟨Z664,Z7343,Z664,Z664⟩,Z2223,Z3874,(R Z5337 u90 90)⟩,⟨⟨Z967,(R Z7772 u95 95),Z967,Z967⟩,(R (R u112 (R Z2506 u104 104) 112) u128 128),Z4334,Z5831⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6886,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1479,(R u64 Z3170 64),(R Z4873 u78 78)⟩,⟨⟨Z541,Z7167,Z541,Z541⟩,(R u53 Z1879 53),Z3620,(R Z5072 u86 86)⟩,⟨⟨Z712,Z7388,Z712,Z712⟩,(R u112 (R u106 Z2269 106) 112),(R Z3982 u78 78),(R Z5409 u90 90)⟩,⟨(R u53 Z1038 53),(R u120 (R u116 Z2710 116) 120),(R Z4598 u114 114),Z6738⟩⟩,⟨⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z6937 u95 95),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,Z1520,(R u64 (R (R (R Z3290 u32 32) u48 48) u56 56) 64),(R (R Z4919 u86 86) u126 126)⟩,⟨⟨(R u68 Z580 68),Z7199,(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R (R u103 Z2028 103) u104 104) u119 119),Z3735,(R (R Z5163 u86 86) u126 126)⟩,⟨⟨Z733,(R Z7458 u95 95),Z733,Z733⟩,(R (R Z2346 u101 101) u125 125),Z4090,Z5487⟩,⟨Z1235,(R u57 Z2927 57),(R Z4730 u126 126),Z6769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6801,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1369,(R u57 Z3010 57),(R (R Z4772 u78 78) u102 102)⟩,⟨⟨(R u68 Z365 68),(R Z7059 u95 95),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u1 Z1672 1),Z3471,Z4965⟩,⟨⟨(R Z650 u78 78),Z7296,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u106 Z2179 106),Z3823,(R Z5283 u126 126)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z7647 u88 88),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R u103 Z2438 103),(R Z4246 u126 126),(R (R Z5707 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6845,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u96 Z1426 96),(R u64 Z3071 64),(R (R Z4811 u78 78) u126 126)⟩,⟨⟨Z440,Z7118,Z440,Z440⟩,Z1818,Z3575,Z5035⟩,⟨⟨Z668,(R Z7353 u95 95),Z668,Z668⟩,Z2234,Z3878,(R (R Z5360 u90 90) u102 102)⟩,⟨⟨(R u4 Z976 4),(R (R Z7782 u95 95) u104 104),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2582 u52 52) u54 54),Z4358,(R Z5856 u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6901,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1498 u85 85) u125 125),Z3211,(R Z4880 u78 78)⟩,⟨⟨Z546,Z7178,Z546,Z546⟩,Z1931,Z3645,(R (R Z5085 u86 86) u90 90)⟩,⟨⟨Z716,Z7419,Z716,Z716⟩,(R u112 (R u106 Z2280 106) 112),(R Z3990 u78 78),(R (R Z5417 u90 90) u126 126)⟩,⟨Z1093,(R u53 Z2729 53),(R Z4626 u114 114),Z6743⟩⟩,⟨⟨⟨(R u103 Z317 103),(R Z6972 u88 88),(R u103 Z317 103),(R u103 Z317 103)⟩,Z1566,Z3351,Z4928⟩,⟨⟨(R u68 Z587 68),(R Z7228 u88 88),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u57 Z2095 57),Z3741,(R Z5171 u86 86)⟩,⟨⟨Z746,Z7491,Z746,Z746⟩,Z2357,(R Z4122 u86 86),Z5556⟩,⟨(R u121 Z1274 121),(R u121 Z2933 121),(R Z4737 u78 78),Z6776⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6814,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1377,(R u57 Z3015 57),(R Z4779 u78 78)⟩,⟨⟨(R u1 Z389 1),Z7069,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1712,Z3530,(R Z4993 u102 102)⟩,⟨⟨Z656,Z7303,Z656,Z656⟩,(R u106 Z2185 106),Z3837,Z5291⟩,⟨⟨Z935,(R (R Z7657 u88 88) u95 95),Z935,Z935⟩,(R u112 Z2481 112),(R Z4278 u90 90),(R Z5806 u114 114)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z6852 u95 95),(R u4 Z153 4),(R u4 Z153 4)⟩,(R Z1444 u90 90),(R u116 Z3093 116),(R (R Z4824 u78 78) u126 126)⟩,⟨⟨Z493,(R (R Z7139 u95 95) u104 104),Z493,Z493⟩,(R u4 Z1831 4),Z3589,(R Z5049 u126 126)⟩,⟨⟨Z672,(R (R Z7364 u95 95) u104 104),Z672,Z672⟩,Z2239,Z3882,(R Z5387 u90 90)⟩,⟨⟨(R u4 Z987 4),(R Z7797 u104 104),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2639,(R Z4414 u126 126),Z6716⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6908 u95 95),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1506,(R u64 Z3221 64),(R (R (R Z4892 u78 78) u114 114) u126 126)⟩,⟨⟨(R u4 Z555 4),Z7184,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1939,Z3691,(R (R Z5100 u86 86) u126 126)⟩,⟨⟨Z720,(R Z7430 u88 88),Z720,Z720⟩,Z2319,(R Z4030 u78 78),(R Z5446 u102 102)⟩,⟨Z1138,(R (R u53 Z2736 53) u54 54),Z4646,Z6749⟩⟩,⟨⟨⟨Z328,(R Z7006 u95 95),Z328,Z328⟩,Z1570,Z3382,(R Z4937 u90 90)⟩,⟨⟨Z599,Z7245,Z599,Z599⟩,(R u121 (R u106 Z2117 106) 121),Z3776,(R (R Z5202 u90 90) u114 114)⟩,⟨⟨(R Z779 u32 32),(R Z7507 u88 88),(R Z779 u32 32),(R Z779 u32 32)⟩,Z2401,(R (R Z4142 u86 86) u102 102),(R Z5586 u126 126)⟩,⟨(R u121 Z1280 121),(R u121 Z2944 121),(R Z4748 u78 78),Z6782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6788,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1341,(R u57 Z2950 57),(R (R (R Z4756 u78 78) u86 86) u102 102)⟩,⟨⟨(R u4 Z345 4),Z7048,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u96 Z1644 96),Z3417,(R Z4951 u90 90)⟩,⟨⟨Z639,(R (R Z7259 u95 95) u104 104),Z639,Z639⟩,(R u106 Z2163 106),Z3786,Z5214⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z7532 u95 95),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,(R u112 Z2428 112),(R Z4186 u86 86),(R (R Z5681 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6825 u88 88),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1393 u95 95),(R u121 Z3036 121),(R (R (R Z4793 u78 78) u90 90) u114 114)⟩,⟨⟨(R u65 Z421 65),(R Z7076 u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1787 u39 39),Z3547,(R Z5001 u102 102)⟩,⟨⟨Z661,(R (R Z7334 u88 88) u95 95),Z661,Z661⟩,Z2196,Z3866,(R Z5324 u90 90)⟩,⟨⟨Z961,(R Z7736 u95 95),Z961,Z961⟩,(R (R u112 Z2503 112) u128 128),(R (R Z4306 u90 90) u126 126),(R Z5827 u114 114)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6874,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1471,(R u57 (R u53 Z3116 53) 57),(R (R Z4848 u78 78) u102 102)⟩,⟨⟨Z535,Z7154,Z535,Z535⟩,(R u116 (R u68 Z1854 68) 116),Z3596,(R (R Z5061 u86 86) u102 102)⟩,⟨⟨Z709,Z7379,Z709,Z709⟩,(R Z2266 u42 42),Z3891,(R Z5396 u90 90)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R u120 (R u116 Z2698 116) 120),(R (R Z4506 u102 102) u126 126),Z6735⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z6928,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1517,(R (R (R Z3263 u95 95) u119 119) u125 125),(R (R Z4903 u78 78) u126 126)⟩,⟨⟨(R u4 Z566 4),(R Z7196 u104 104),(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u119 119),Z3729,(R (R (R Z5136 u86 86) u102 102) u126 126)⟩,⟨⟨Z725,(R (R Z7455 u95 95) u104 104),Z725,Z725⟩,(R (R Z2342 u101 101) u125 125),(R Z4058 u90 90),(R Z5479 u126 126)⟩,⟨(R (R Z1206 u32 32) u56 56),(R u57 Z2918 57),Z4706,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6796,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1358,(R u121 (R u106 Z2975 106) 121),(R (R Z4768 u78 78) u90 90)⟩,⟨⟨(R u4 Z352 4),Z7055,(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z3430,Z4958⟩,⟨⟨(R Z647 u78 78),Z7284,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u106 Z2176 106),Z3805,(R Z5250 u102 102)⟩,⟨⟨Z882,(R Z7644 u88 88),Z882,Z882⟩,(R u112 Z2434 112),Z4218,(R Z5686 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1418,(R u121 Z3040 121),(R Z4799 u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z7108 u88 88),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u103 Z1802 103),Z3570,Z5028⟩,⟨⟨Z665,(R Z7344 u95 95),Z665,Z665⟩,Z2224,Z3875,(R (R Z5338 u90 90) u126 126)⟩,⟨⟨Z968,(R Z7773 u95 95),Z968,Z968⟩,(R u57 (R u53 Z2512 53) 57),Z4338,(R Z5835 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6892 u95 95),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R (R Z1495 u85 85) u95 95) u125 125),(R u64 Z3171 64),(R (R Z4874 u78 78) u126 126)⟩,⟨⟨Z543,Z7173,Z543,Z543⟩,(R u53 Z1888 53),Z3633,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z713,Z7389,Z713,Z713⟩,(R u106 Z2271 106),(R Z3984 u78 78),(R (R Z5410 u90 90) u126 126)⟩,⟨Z1087,(R u116 (R Z2716 u114 114) 116),Z4610,(R Z6739 u95 95)⟩⟩,⟨⟨⟨Z302,(R Z6940 u104 104),Z302,Z302⟩,(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),Z3331,(R Z4920 u86 86)⟩,⟨⟨(R u68 Z581 68),Z7205,(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R (R Z2055 u39 39) u48 48) u56 56),Z3737,(R Z5164 u86 86)⟩,⟨⟨Z736,Z7470,Z736,Z736⟩,(R (R Z2347 u101 101) u125 125),Z4118,(R (R Z5497 u114 114) u126 126)⟩,⟨(R u57 Z1239 57),(R u57 Z2928 57),(R Z4734 u78 78),(R Z6770 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6802,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1370,(R u57 Z3011 57),(R Z4775 u78 78)⟩,⟨⟨(R u68 Z371 68),Z7063,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u65 Z1689 65),Z3472,Z4976⟩,⟨⟨Z653,Z7297,Z653,Z653⟩,(R u106 Z2180 106),Z3830,Z5287⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z7648 u88 88),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,Z2443,Z4250,Z5793⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6848 u95 95),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 Z1427 96),(R Z3076 u52 52),(R Z4812 u78 78)⟩,⟨⟨(R Z462 u42 42),Z7124,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u4 Z1822 4),Z3583,(R Z5044 u114 114)⟩,⟨⟨Z669,(R Z7356 u104 104),Z669,Z669⟩,Z2236,Z3879,(R (R (R Z5361 u90 90) u102 102) u126 126)⟩,⟨⟨(R u4 Z978 4),(R (R Z7783 u95 95) u104 104),(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2585 u54 54),(R Z4362 u126 126),(R (R Z5862 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6902,(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R (R Z1499 u85 85) u95 95) u125 125),(R u64 Z3218 64),(R (R Z4881 u78 78) u126 126)⟩,⟨⟨(R u4 Z548 4),(R Z7179 u95 95),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1933,Z3671,(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨⟨Z717,(R Z7424 u88 88),Z717,Z717⟩,(R u112 (R u106 Z2281 106) 112),(R (R Z4002 u78 78) u102 102),Z5423⟩,⟨(R Z1101 u54 54),(R u53 Z2731 53),(R Z4628 u114 114),Z6744⟩⟩,⟨⟨⟨(R u103 Z322 103),(R (R Z6973 u88 88) u95 95),(R u103 Z322 103),(R u103 Z322 103)⟩,Z1567,Z3353,Z4929⟩,⟨⟨(R u68 Z589 68),(R (R Z7229 u88 88) u95 95),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u57 Z2100 57),Z3756,(R (R Z5185 u86 86) u126 126)⟩,⟨⟨(R Z754 u95 95),(R Z7492 u95 95),(R Z754 u95 95),(R Z754 u95 95)⟩,Z2358,(R (R Z4126 u86 86) u90 90),Z5563⟩,⟨(R u121 Z1276 121),(R u121 Z2934 121),(R Z4742 u78 78),Z6779⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6819 u88 88),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1388 u95 95),(R u121 Z3026 121),(R Z4781 u78 78)⟩,⟨⟨(R u1 Z392 1),(R Z7070 u88 88),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1734 u42 42),Z3531,(R Z4994 u102 102)⟩,⟨⟨Z657,Z7304,Z657,Z657⟩,(R u106 Z2186 106),Z3854,(R Z5300 u114 114)⟩,⟨⟨Z945,(R Z7702 u95 95),Z945,Z945⟩,(R u112 Z2484 112),(R Z4282 u90 90),(R Z5814 u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z6853 u95 95),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1447,Z3094,(R Z4825 u78 78)⟩,⟨⟨Z512,(R Z7140 u95 95),Z512,Z512⟩,(R u4 Z1833 4),Z3591,(R Z5054 u126 126)⟩,⟨⟨Z705,(R Z7365 u95 95),Z705,Z705⟩,Z2240,Z3883,(R (R Z5388 u90 90) u126 126)⟩,⟨(R u68 Z999 68),(R u116 Z2647 116),(R Z4480 u102 102),(R Z6725 u104 104)⟩⟩,⟨⟨⟨Z228,Z6913,Z228,Z228⟩,Z1507,Z3237,(R (R Z4893 u78 78) u114 114)⟩,⟨⟨(R u4 Z557 4),Z7185,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1942,Z3692,(R Z5101 u86 86)⟩,⟨⟨Z721,Z7440,Z721,Z721⟩,Z2320,(R Z4038 u78 78),(R (R Z5452 u102 102) u126 126)⟩,⟨Z1155,(R u53 Z2817 53),(R Z4682 u114 114),Z6754⟩⟩,⟨⟨⟨Z334,Z7037,Z334,Z334⟩,Z1571,Z3384,(R (R Z4940 u90 90) u102 102)⟩,⟨⟨Z602,(R Z7248 u95 95),Z602,Z602⟩,(R u121 (R u106 Z2119 106) 121),Z3778,(R Z5205 u90 90)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z7512,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z2413,(R Z4154 u86 86),(R Z5675 u102 102)⟩,⟨(R Z1282 u90 90),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4749 u78 78) u126 126),Z6783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6789,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1346,(R u57 Z2951 57),(R (R Z4765 u78 78) u86 86)⟩,⟨⟨(R u4 Z346 4),Z7049,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z3418,Z4952⟩,⟨⟨Z641,(R Z7261 u95 95),Z641,Z641⟩,(R u106 Z2167 106),Z3789,Z5219⟩,⟨⟨(R u1 Z814 1),(R Z7568 u88 88),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u112 (R u103 Z2429 103) 112),(R Z4190 u90 90),(R Z5682 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1394,(R u121 Z3037 121),(R (R Z4796 u78 78) u90 90)⟩,⟨⟨(R u65 Z422 65),Z7077,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1788 u39 39),Z3550,Z5024⟩,⟨⟨Z662,(R Z7339 u88 88),Z662,Z662⟩,Z2198,Z3868,(R (R Z5325 u90 90) u126 126)⟩,⟨⟨Z964,(R Z7737 u95 95),Z964,Z964⟩,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z4310 u90 90),Z5829⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6878,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1472,(R u57 (R u53 Z3122 53) 57),(R Z4868 u78 78)⟩,⟨⟨Z538,(R Z7159 u104 104),Z538,Z538⟩,(R u116 (R u68 Z1860 68) 116),Z3611,(R Z5070 u86 86)⟩,⟨⟨Z710,(R Z7384 u104 104),Z710,Z710⟩,(R Z2267 u48 48),(R Z3974 u78 78),(R (R Z5405 u90 90) u114 114)⟩,⟨(R u53 Z1027 53),(R u120 (R u116 Z2699 116) 120),(R Z4510 u102 102),(R Z6736 u88 88)⟩⟩,⟨⟨⟨(R (R Z277 u86 86) u102 102),Z6929,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,Z1518,(R u64 Z3265 64),(R (R Z4905 u86 86) u90 90)⟩,⟨⟨(R u68 Z574 68),Z7197,(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R (R u103 (R Z2026 u101 101) 103) u104 104) u119 119),Z3732,(R (R Z5137 u86 86) u102 102)⟩,⟨⟨Z728,(R Z7456 u95 95),Z728,Z728⟩,(R Z2344 u125 125),Z4062,Z5485⟩,⟨(R (R Z1207 u32 32) u56 56),(R u57 Z2921 57),(R Z4722 u126 126),Z6766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6797 u95 95),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1364,(R u57 Z3000 57),(R Z4769 u78 78)⟩,⟨⟨(R u4 Z353 4),Z7057,(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z3465,Z4963⟩,⟨⟨(R Z648 u78 78),Z7287,(R Z648 u78 78),(R Z648 u78 78)⟩,(R u106 Z2177 106),Z3806,(R Z5255 u102 102)⟩,⟨⟨Z885,(R Z7645 u88 88),Z885,Z885⟩,(R u112 (R u103 Z2435 103) 112),Z4222,(R (R (R Z5696 u102 102) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6843,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1419 u32 32),(R u121 Z3041 121),(R Z4805 u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R Z7109 u88 88) u95 95),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u103 Z1808 103),Z3572,Z5033⟩,⟨⟨Z666,Z7349,Z666,Z666⟩,Z2228,Z3876,(R (R Z5355 u90 90) u102 102)⟩,⟨⟨Z970,(R (R Z7776 u95 95) u104 104),Z970,Z970⟩,(R u57 (R u53 Z2518 53) 57),(R Z4346 u114 114),(R Z5837 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6895 u104 104),(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R Z1496 u95 95) u125 125),(R u64 Z3174 64),(R Z4875 u78 78)⟩,⟨⟨Z544,(R Z7176 u88 88),Z544,Z544⟩,Z1925,Z3637,(R (R Z5079 u86 86) u90 90)⟩,⟨⟨Z714,Z7392,Z714,Z714⟩,(R u112 Z2275 112),(R (R Z3986 u78 78) u90 90),(R (R Z5415 u90 90) u126 126)⟩,⟨Z1088,(R u53 Z2726 53),(R Z4614 u126 126),Z6741⟩⟩,⟨⟨⟨(R Z303 u39 39),Z6942,(R Z303 u39 39),(R Z303 u39 39)⟩,Z1564,Z3337,(R Z4921 u90 90)⟩,⟨⟨(R u68 Z583 68),(R Z7206 u95 95),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z2056 u48 48) u56 56),Z3738,(R Z5169 u86 86)⟩,⟨⟨Z742,(R Z7475 u104 104),Z742,Z742⟩,Z2348,Z4119,Z5507⟩,⟨(R u57 Z1242 57),(R u57 Z2929 57),(R (R Z4735 u78 78) u90 90),Z6774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6803,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1375,(R u57 Z3012 57),(R Z4776 u78 78)⟩,⟨⟨(R (R Z384 u88 88) u104 104),Z7064,(R (R Z384 u88 88) u104 104),(R (R Z384 u88 88) u104 104)⟩,(R u65 Z1700 65),Z3493,(R Z4977 u126 126)⟩,⟨⟨Z654,(R Z7298 u95 95),Z654,Z654⟩,(R u106 Z2183 106),Z3833,Z5289⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z7649 u88 88),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,Z2446,(R Z4254 u90 90),(R Z5794 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z6850 u95 95) u104 104),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u96 Z1438 96),(R u116 Z3087 116),(R Z4818 u78 78)⟩,⟨⟨(R Z464 u42 42),Z7133,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u4 Z1825 4),Z3585,(R (R Z5045 u114 114) u126 126)⟩,⟨⟨Z670,Z7358,Z670,Z670⟩,Z2237,Z3880,(R (R Z5362 u90 90) u102 102)⟩,⟨⟨(R u4 Z982 4),(R Z7788 u95 95),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2613,Z4366,(R Z5872 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6904,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1500,(R u64 Z3219 64),(R Z4882 u78 78)⟩,⟨⟨(R u4 Z551 4),(R Z7182 u104 104),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1935,Z3675,(R (R Z5087 u86 86) u90 90)⟩,⟨⟨Z718,(R (R Z7425 u88 88) u95 95),Z718,Z718⟩,Z2316,(R Z4014 u78 78),Z5428⟩,⟨Z1129,(R u53 Z2732 53),Z4638,Z6745⟩⟩,⟨⟨⟨(R u103 Z323 103),Z6982,(R u103 Z323 103),(R u103 Z323 103)⟩,Z1568,Z3355,Z4934⟩,⟨⟨(R u68 Z590 68),Z7238,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u121 (R u106 Z2112 106) 121),Z3763,(R (R Z5192 u86 86) u126 126)⟩,⟨⟨(R Z755 u95 95),(R Z7495 u104 104),(R Z755 u95 95),(R Z755 u95 95)⟩,Z2368,(R Z4130 u86 86),(R Z5564 u126 126)⟩,⟨(R u121 Z1277 121),(R u121 Z2937 121),(R Z4743 u78 78),Z6780⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6820 u88 88) u95 95),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1389 u95 95),(R u121 Z3027 121),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R u1 Z398 1),Z7072,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u106 Z1740 106),Z3534,(R Z4997 u102 102)⟩,⟨⟨Z658,Z7316,Z658,Z658⟩,(R u106 Z2187 106),Z3859,(R (R Z5301 u114 114) u126 126)⟩,⟨⟨Z950,(R Z7733 u95 95),Z950,Z950⟩,(R u112 Z2487 112),(R (R Z4290 u90 90) u114 114),Z5815⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6859,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1459,(R u116 Z3098 116),(R (R Z4844 u78 78) u102 102)⟩,⟨⟨Z514,(R Z7141 u95 95),Z514,Z514⟩,(R u4 Z1836 4),Z3593,Z5055⟩,⟨⟨Z706,(R Z7366 u95 95),Z706,Z706⟩,Z2241,Z3884,(R (R Z5391 u90 90) u114 114)⟩,⟨(R u68 Z1004 68),(R u116 Z2649 116),(R (R Z4490 u102 102) u114 114),Z6727⟩⟩,⟨⟨⟨Z242,Z6914,Z242,Z242⟩,Z1508,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z4896 u78 78) u126 126)⟩,⟨⟨(R u4 Z560 4),(R Z7190 u88 88),(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1948 u54 54),Z3694,(R (R Z5113 u86 86) u126 126)⟩,⟨⟨Z722,(R Z7444 u95 95),Z722,Z722⟩,Z2321,(R (R Z4042 u78 78) u126 126),(R Z5453 u102 102)⟩,⟨(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119),(R u53 Z2819 53),(R (R Z4686 u114 114) u126 126),(R Z6755 u95 95)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7038,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1572,Z3385,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z603,(R Z7251 u104 104),Z603,Z603⟩,(R u121 Z2121 121),Z3780,(R (R Z5206 u90 90) u126 126)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z7524,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,Z2414,(R (R Z4166 u86 86) u114 114),(R Z5677 u102 102)⟩,⟨Z1302,Z2946,(R Z4750 u78 78),(R Z6784 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6790,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1347,(R u57 Z2953 57),(R (R (R Z4766 u78 78) u86 86) u126 126)⟩,⟨⟨(R u4 Z347 4),Z7050,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3427,(R Z4954 u102 102)⟩,⟨⟨Z645,(R Z7262 u95 95),Z645,Z645⟩,(R u106 Z2174 106),Z3801,(R Z5220 u126 126)⟩,⟨⟨(R u65 Z840 65),(R Z7633 u88 88),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u112 Z2431 112),Z4194,(R Z5684 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1398,(R u121 Z3038 121),(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨(R u65 Z424 65),Z7078,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1790 u39 39),Z3566,Z5026⟩,⟨⟨Z663,(R Z7340 u88 88),Z663,Z663⟩,Z2222,Z3873,(R Z5326 u90 90)⟩,⟨⟨Z966,(R Z7738 u95 95),Z966,Z966⟩,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z4322 u102 102),(R Z5830 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6884,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1473,(R u57 (R u53 Z3123 53) 57),(R Z4871 u78 78)⟩,⟨⟨Z540,Z7163,Z540,Z540⟩,(R u116 (R u68 Z1864 68) 116),Z3613,(R (R Z5071 u86 86) u126 126)⟩,⟨⟨Z711,(R Z7385 u104 104),Z711,Z711⟩,(R (R Z2268 u42 42) u48 48),(R (R Z3978 u78 78) u86 86),(R (R Z5407 u90 90) u114 114)⟩,⟨(R u53 Z1032 53),(R u120 (R u116 Z2709 116) 120),Z4590,Z6737⟩⟩,⟨⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z6934 u88 88),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,Z1519,(R u64 (R (R (R Z3288 u32 32) u48 48) u56 56) 64),(R Z4918 u86 86)⟩,⟨⟨(R u68 Z577 68),Z7198,(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u119 119),Z3733,(R Z5162 u86 86)⟩,⟨⟨Z732,(R Z7457 u95 95),Z732,Z732⟩,(R (R Z2345 u101 101) u125 125),Z4086,(R Z5486 u126 126)⟩,⟨(R (R Z1208 u32 32) u56 56),(R u57 Z2926 57),Z4726,Z6768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6798,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1367,(R u57 Z3003 57),(R Z4770 u78 78)⟩,⟨⟨(R u68 Z361 68),Z7058,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u1 Z1663 1),Z3470,(R Z4964 u126 126)⟩,⟨⟨(R Z649 u78 78),Z7294,(R Z649 u78 78),(R Z649 u78 78)⟩,(R u106 Z2178 106),Z3809,(R Z5257 u102 102)⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z7646 u88 88) u104 104),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,(R u112 (R u103 Z2436 103) 112),Z4242,(R (R Z5705 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6844,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u96 Z1425 96),Z3052,(R (R Z4807 u78 78) u114 114)⟩,⟨⟨(R u65 Z431 65),(R Z7114 u88 88),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1815,Z3574,(R Z5034 u126 126)⟩,⟨⟨Z667,Z7350,Z667,Z667⟩,Z2233,Z3877,(R (R (R Z5357 u90 90) u102 102) u114 114)⟩,⟨⟨(R u4 Z973 4),(R Z7779 u95 95),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z2581 u52 52) u54 54),Z4350,(R (R Z5855 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6897,(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R (R Z1497 u85 85) u95 95) u125 125),(R Z3183 u54 54),(R Z4878 u78 78)⟩,⟨⟨Z545,Z7177,Z545,Z545⟩,Z1929,Z3642,(R (R Z5080 u86 86) u90 90)⟩,⟨⟨Z715,Z7398,Z715,Z715⟩,(R u112 (R u106 Z2279 106) 112),(R (R Z3988 u78 78) u90 90),(R Z5416 u90 90)⟩,⟨Z1090,(R u53 Z2728 53),Z4618,(R Z6742 u104 104)⟩⟩,⟨⟨⟨(R u103 Z316 103),Z6943,(R u103 Z316 103),(R u103 Z316 103)⟩,Z1565,Z3341,(R Z4925 u102 102)⟩,⟨⟨(R u68 Z586 68),Z7212,(R u68 Z586 68),(R u68 Z586 68)⟩,Z2083,Z3739,(R (R Z5170 u86 86) u126 126)⟩,⟨⟨Z744,Z7483,Z744,Z744⟩,Z2356,Z4120,(R Z5508 u126 126)⟩,⟨(R u57 Z1248 57),(R u121 Z2930 121),(R Z4736 u78 78),Z6775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6809 u95 95),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1376,(R u57 Z3014 57),(R (R Z4778 u78 78) u114 114)⟩,⟨⟨Z387,Z7065,Z387,Z387⟩,(R (R Z1706 u101 101) u113 113),Z3527,Z4978⟩,⟨⟨Z655,Z7302,Z655,Z655⟩,(R u106 Z2184 106),Z3835,(R Z5290 u126 126)⟩,⟨⟨Z917,(R (R Z7656 u88 88) u95 95),Z917,Z917⟩,(R u103 Z2447 103),(R (R Z4266 u90 90) u102 102),Z5795⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6851 u95 95),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1439 96),Z3088,(R Z4823 u78 78)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z7137 u95 95),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u4 Z1827 4),Z3586,(R Z5046 u114 114)⟩,⟨⟨Z671,Z7359,Z671,Z671⟩,Z2238,Z3881,(R (R Z5384 u90 90) u114 114)⟩,⟨⟨(R u4 Z984 4),(R Z7791 u95 95),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2635 u52 52),Z4410,Z6713⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6905 u88 88),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1505,(R u64 Z3220 64),(R (R Z4891 u78 78) u114 114)⟩,⟨⟨(R u4 Z554 4),Z7183,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1937,Z3690,(R Z5099 u86 86)⟩,⟨⟨Z719,(R (R Z7428 u88 88) u104 104),Z719,Z719⟩,Z2318,(R Z4018 u78 78),(R Z5445 u102 102)⟩,⟨Z1137,(R u53 Z2735 53),(R Z4642 u126 126),Z6748⟩⟩,⟨⟨⟨(R u103 Z327 103),(R Z7005 u95 95),(R u103 Z327 103),(R u103 Z327 103)⟩,Z1569,Z3373,(R Z4935 u126 126)⟩,⟨⟨(R u68 Z592 68),Z7244,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u121 (R u106 Z2115 106) 121),Z3775,(R Z5193 u90 90)⟩,⟨⟨Z758,(R Z7502 u88 88),Z758,Z758⟩,(R u112 (R u106 Z2375 106) 112),(R Z4134 u86 86),Z5565⟩,⟨(R u121 Z1279 121),(R u121 Z2938 121),(R Z4746 u78 78),(R Z6781 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z6823 u88 88) u104 104),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1390 u95 95),(R u121 Z3028 121),(R Z4783 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z7073 u95 95),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1761 u102 102) u114 114),Z3540,(R Z4999 u102 102)⟩,⟨⟨Z659,Z7328,Z659,Z659⟩,(R u106 Z2188 106),Z3860,Z5311⟩,⟨⟨Z954,(R Z7734 u95 95),Z954,Z954⟩,(R u112 Z2493 112),(R Z4302 u90 90),(R Z5816 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6865,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1469,(R Z3101 u128 128),(R (R Z4846 u78 78) u102 102)⟩,⟨⟨Z517,(R Z7142 u95 95),Z517,Z517⟩,(R u68 Z1848 68),Z3594,(R Z5056 u126 126)⟩,⟨⟨Z707,(R Z7367 u95 95),Z707,Z707⟩,Z2242,Z3885,(R Z5394 u90 90)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z2665 u113 113) u119 119),(R Z4494 u102 102),Z6732⟩⟩,⟨⟨⟨Z248,Z6917,Z248,Z248⟩,Z1509,(R (R (R (R Z3259 u95 95) u119 119) u125 125) u128 128),(R (R Z4901 u78 78) u126 126)⟩,⟨⟨(R u4 Z561 4),Z7192,(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1949 u54 54),Z3726,(R (R Z5129 u86 86) u102 102)⟩,⟨⟨Z723,Z7449,Z723,Z723⟩,Z2325,(R Z4046 u78 78),Z5476⟩,⟨(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119),(R u53 Z2821 53),(R Z4690 u114 114),Z6760⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z7044 u95 95),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1573,Z3412,(R Z4949 u90 90)⟩,⟨⟨Z609,Z7253,Z609,Z609⟩,(R u121 Z2123 121),Z3783,(R Z5207 u90 90)⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z7526,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,Z2417,(R Z4178 u86 86),(R (R Z5678 u102 102) u126 126)⟩,⟨Z1310,(R u57 Z2947 57),(R (R (R Z4752 u78 78) u86 86) u90 90),Z6786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14250 ok14250)
