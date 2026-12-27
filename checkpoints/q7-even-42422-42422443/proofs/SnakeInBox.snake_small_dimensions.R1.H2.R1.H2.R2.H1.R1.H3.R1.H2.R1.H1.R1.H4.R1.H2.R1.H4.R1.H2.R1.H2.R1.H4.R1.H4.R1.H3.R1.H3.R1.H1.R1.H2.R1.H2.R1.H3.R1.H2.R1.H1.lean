import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s27432 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912539676) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 9150666023434607001652) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 7305577264003856629774) (lf 5302231115) (lf 5302231115)) (lf 1135039063399170220)) (node (node (lf 9597722763) (lf 13825064988) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 1022413881831981068) (lf 105015240155279) (lf 105015240155279)) (node (lf 1522263958621798418) (lf 6125039690877872898070) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 7986667575)) (node (node (lf 10403111059) (lf 16912842796) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1022421579755667488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14765605018) (lf 104464342564896) (lf 14765605018) (lf 14765605018)) (lf 3260687)) (node (node (lf 51129505521677) (lf 16913399920) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325103) (lf 1022439175968505948) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 8191246182614638837816) (lf 135805324288167) (lf 135805324288167)) (lf 3490127))) (node (node (node (lf 1335435) (lf 810742499986800684) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 1144050653250650166) (lf 12550791339) (lf 12550791339)) (node (lf 12249052438445024641036) (lf 8117360104038119899150) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17114718439)) (node (node (lf 81000834017453136398098436) (lf 1144008871808172060) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124826914660876304) (lf 1022418280012775438) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 8191183113528157863958) (lf 48934106587159) (lf 48934106587159)) (lf 136905641238745)) (node (node (lf 10256777027746147745798) (lf 16912908340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289750265880) (lf 1044959919126413348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 8560118002699601379364) (lf 53332690001999) (lf 53332690001999)) (lf 3277083)) (node (node (lf 15100813457) (lf 1135030262943186988) (lf 15100813457) (lf 15100813457)) (node (lf 104466222612656) (lf 8117234002149041668108) (lf 104466222612656) (lf 104466222612656)) (node (lf 66527500738633) (lf 118760007204926) (lf 66527500738633) (lf 66527500738633)) (lf 3359079))) (node (node (node (lf 188423) (lf 16912539702) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 9371981929517390020684) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197967) (lf 127552879132686) (lf 13893197967) (lf 13893197967)) (lf 16175145137)) (node (node (lf 783705509597364358) (lf 1117004865827602460) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 1022425976996937748) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962077846) (lf 87971265249306) (lf 999917878962077846) (lf 999917878962077846)) (lf 1139544861982818492)) (node (node (lf 5973155865) (lf 12483067962) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 1044959919931719728) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018337) (lf 7010609516003201613862) (lf 53332690018337) (lf 53332690018337)) (lf 3440943)) (node (node (lf 99517413531813) (lf 1135009372356165678) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 6789122472035066576908) (lf 918844288368394372) (lf 918844288368394372)) (lf 893003) (lf 3424627))) (node (node (node (lf 1253511) (lf 123154362826848) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 138554572144740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079631) (lf 96766955749396) (lf 16175079631) (lf 16175079631)) (lf 16980582645)) (node (node (lf 10805715085) (lf 1080990361923141660) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1044959918186889238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 6789140497428692369440) (lf 136904298930391) (lf 136904298930391)) (lf 3547567)) (node (node (lf 12550627467) (lf 16913186902) (lf 12550627467) (lf 12550627467)) (node (lf 1423171020843745308) (lf 1044959920737026108) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 843875) (lf 8117423173124600873008) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 1035923583082487942) (lf 1035926877187260468) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 8117396131735627300876) (lf 5973286983) (lf 5973286983)) (lf 1859755) (lf 3506559)))) (node (node (node (node (lf 286727) (lf 13825531982) (lf 286727) (lf 286727)) (node (lf 12416589993) (lf 1144052855897833524) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 82472901722126) (lf 1679563) (lf 1679563)) (lf 7584211023)) (node (node (lf 10403045515) (lf 16107044892) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 1022425976460066828) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449541) (lf 8117288050842128351254) (lf 16443449541) (lf 16443449541)) (lf 17114783975)) (node (node (lf 1220629) (lf 102266258800686) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1022438072430329888) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567305453124812828) (lf 120957017227296) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3227925)) (node (node (lf 51131384569877) (lf 783720896786710572) (lf 51131384569877) (lf 51131384569877)) (node (lf 139650796044462) (lf 15235530846) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 8191237177614407335996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227993))) (node (node (node (lf 1597603) (lf 1116987274648551468) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1144016568390025274) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 8117396132835138928654) (lf 121509793849485) (lf 121509793849485)) (lf 17114718383)) (node (node (lf 918813498284261508) (lf 1080959575597105180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702697) (lf 1022438071222370318) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 7969840199041750106134) (lf 47834326425623) (lf 47834326425623)) (lf 1121531563521933528)) (node (node (lf 117657945956486) (lf 13825065014) (lf 117657945956486) (lf 117657945956486)) (node (lf 16711622837) (lf 1022421580158320678) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 103365099356196) (lf 15101321431) (lf 15101321431)) (lf 3277089)) (node (node (lf 11208532131) (lf 1135043457082916908) (lf 11208532131) (lf 11208532131)) (node (lf 103366442483872) (lf 5682272791614206427148) (lf 103366442483872) (lf 103366442483872)) (node (lf 132506789404841) (lf 8117459212916736180292) (lf 132506789404841) (lf 132506789404841)) (lf 3539303))) (node (node (node (lf 1237127) (lf 112159246549068) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 138552290345038) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 5903651739295679725588) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586)) (node (node (lf 927837190347636870) (lf 1035945568885194780) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 1044959918052671508) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 96767358402586) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 14563877015) (lf 16912957498) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 846777891659677752) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098144) (lf 8191210143922015158310) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211569)) (node (node (lf 810742502000967812) (lf 1135024765519183918) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 87970325725196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909355) (lf 3408249))) (node (node (node (lf 1646725) (lf 136347495727111) (lf 1646725) (lf 1646725)) (node (lf 26941189349391) (lf 1135039062928654438) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174915785) (lf 101165002326036) (lf 16174915785) (lf 16174915785)) (lf 16980549813)) (node (node (lf 1319057) (lf 1117024657037197340) (lf 1319057) (lf 1319057)) (node (lf 103915996995749) (lf 1022413882771505178) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272217) (lf 91270202834976) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 33537319477275) (lf 136354475212896) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665325) (lf 1044959920871243838) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 108863462883376) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 3288670247) (lf 1135020367875260468) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 8117414146134136815628) (lf 7047159881) (lf 7047159881)) (lf 7584194661) (lf 95666437472284)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1144016568389681206) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 8117288046444081840142) (lf 13893197963) (lf 13893197963)) (lf 7449927727)) (node (node (lf 13624369291) (lf 810742494416699420) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 1044959917515800588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443482261) (lf 6936723451720333836310) (lf 16443482261) (lf 16443482261)) (lf 2039929)) (node (node (lf 10182836931263069331460) (lf 16912859182) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 1022408385884373028) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 91270471270436) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 53328528777233) (lf 8855247897879028072492) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819308721) (lf 6493893502061884063756) (lf 12819308721) (lf 12819308721)) (node (lf 1908841) (lf 108864268189756) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 303109) (lf 138550143148078) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 9372062984415078187066) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 8117423154432903200782) (lf 14832738445) (lf 14832738445)) (lf 13577312605488510992432)) (node (node (lf 1171471) (lf 1116991671687872540) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 1022399588717477908) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 8191210135125922136086) (lf 122610110881943) (lf 122610110881943)) (lf 1121531562716496056)) (node (node (lf 2214797335) (lf 16107044918) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 1022439172344627238) (lf 16711622809) (lf 16711622809)) (node (lf 14967038159) (lf 8117360117232259432486) (lf 14967038159) (lf 14967038159)) (lf 3309861)) (node (node (lf 12013854883) (lf 6862999539014284247086) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 82472767504396) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803241) (lf 120960775323736) (lf 136905372803241) (lf 136905372803241)) (lf 3506539))) (node (node (node (lf 204807) (lf 138552290615374) (lf 204807) (lf 204807)) (node (lf 130304007577741) (lf 9150621006130030886998) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 8559982885914686996500) (lf 122609439662223) (lf 122609439662223)) (lf 2023651)) (node (node (lf 3288473615) (lf 1080987063388209180) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 1022408384944848918) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691792317210438467608) (lf 8117414153830718210074) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204310257855)) (node (node (lf 12416458905) (lf 16913104972) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844155546) (lf 1022438074040942648) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025179297) (lf 122056931524646) (lf 123710025179297) (lf 123710025179297)) (lf 3424565)) (node (node (lf 88858040197222780681601030) (lf 1135033561612337198) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 6936723446222775697420) (lf 127008023109831) (lf 127008023109831)) (lf 1958125) (lf 3187075))) (node (node (node (lf 1384601) (lf 138555109204088) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 1144052859924365424) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079625) (lf 104463537258516) (lf 16175079625) (lf 16175079625)) (lf 8121147495)) (node (node (lf 1812111379) (lf 139654889193500) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1022438072027676698) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150593986187843141784) (lf 8117360113933724549152) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3178765)) (node (node (lf 51129237069845) (lf 16643981412) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 1022438074980466758) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 127555160834096) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 3825541157) (lf 1035926877187637300) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 104463000387596) (lf 15638012103) (lf 15638012103)) (lf 7315693613) (lf 112159246352412)))) (node (node (node (node (lf 1138823) (lf 2064519) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 139646433263670) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 8117315068041846112270) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343)) (node (node (lf 42334217805837) (lf 1035922479140667420) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1022401787338113038) (lf 1450033) (lf 1450033)) (node (lf 134155184308372) (lf 96767089967126) (lf 134155184308372) (lf 134155184308372)) (lf 13872496543863466033208)) (node (node (lf 12147957909) (lf 123157382692916) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136297) (lf 1022421580024102948) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 96768029491236) (lf 16980386013) (lf 16980386013)) (lf 3293463)) (node (node (lf 1297089471455658000) (lf 1135009372221947948) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12685090977) (lf 5903624713299868942348) (lf 12685090977) (lf 12685090977)) (node (lf 57731273498665) (lf 120958896275516) (lf 57731273498665) (lf 57731273498665)) (lf 3514795))) (node (node (node (lf 1351813) (lf 98962757812231) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 8486511192379956658252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 108861181181966) (lf 1695823) (lf 1695823)) (lf 16175194289)) (node (node (lf 9961593105863934074886) (lf 138550947823644) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16174686377) (lf 1022408384810631188) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 122055857782806) (lf 122609976533143) (lf 122609976533143)) (lf 139104597410012)) (node (node (lf 3825410069) (lf 112162668904506) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1022420481317765168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621446862) (lf 6936804525309719674918) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3309863)) (node (node (lf 88253503491431971867082756) (lf 1116988373153005614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953832472922519257092) (lf 8117261023746805940236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129196200) (lf 127558113624156) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3441009))) (node (node (node (lf 598041) (lf 1035945571099918422) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 1080987063388242016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174932173) (lf 8117288049742616723476) (lf 16174932173) (lf 16174932173)) (lf 2007157)) (node (node (lf 9731956877) (lf 131948912345116) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1022425977131155478) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 120956614574106) (lf 15101272279) (lf 15101272279)) (lf 140204243140798)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 1022425979681292348) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101304993) (lf 101166881374256) (lf 15101304993) (lf 15101304993)) (lf 3277113)) (node (node (lf 127005338427555) (lf 1135043457217134638) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 6936768482219049484300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958115) (lf 3383707))) (node (node (node (lf 1138699) (lf 12080021532) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1022401787203895308) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080977173958426768) (lf 127553281785876) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 8523800663)) (node (node (lf 5570256915) (lf 123156845821996) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424759972) (lf 1022408385615937568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966939803) (lf 101165807632416) (lf 14966939803) (lf 14966939803)) (lf 3293453)) (node (node (lf 18143888187405) (lf 136354877866086) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 1022438076188426328) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 103366441533496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)) (node (node (lf 7046897705) (lf 1144013269855141940) (lf 7046897705) (lf 7046897705)) (node (lf 1777865) (lf 8560280119092047478796) (lf 1777865) (lf 1777865)) (lf 16175177901) (lf 126450682527751))))) (node (node (node (node (node (lf 548869) (lf 12080701492) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 1135039059573211188) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 81373390077966) (lf 5167996995) (lf 5167996995)) (lf 1957999)) (node (node (lf 10403029131) (lf 14362001436) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 1022418279878557708) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832836805) (lf 6789122477532624715798) (lf 14832836805) (lf 14832836805)) (lf 17114800375)) (node (node (lf 12013723795) (lf 139649520484396) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1022424878290599968) (lf 34638441930791) (lf 34638441930791)) (node (lf 14899822746) (lf 108862389141536) (lf 14899822746) (lf 14899822746)) (lf 3293455)) (node (node (lf 51131384602653) (lf 139654083887216) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325179) (lf 1044959922884509788) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 8191327247407931654200) (lf 128108608413863) (lf 128108608413863)) (lf 3162451))) (node (node (node (lf 1597579) (lf 94567060127788) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 139654889193526) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 8191147080333092323342) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040911055)) (node (node (lf 112711552835723) (lf 1008901980485435420) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 1022420479036063758) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 101165136543766) (lf 52232775721031) (lf 52232775721031)) (lf 136905641238713)) (node (node (lf 84023517546404981246148614) (lf 139650057355316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 15235055652) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 101166076067876) (lf 69825498701911) (lf 69825498701911)) (lf 3178785)) (node (node (lf 123156108083344) (lf 1144008871808630828) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612640) (lf 8191020978444014092300) (lf 104466222612640) (lf 104466222612640)) (node (lf 66527500738601) (lf 120959030493246) (lf 66527500738601) (lf 66527500738601)) (lf 3408231))) (node (node (node (lf 319495) (lf 139647037456438) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1135039061183823948) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 5903633724897170210836) (lf 14966972615) (lf 14966972615)) (lf 1085498367919587504)) (node (node (lf 927820697673220230) (lf 138552155930652) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 1022435872601735188) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621101206) (lf 90170288537626) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2089087)) (node (node (lf 10268893333) (lf 126456320278586) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 11811971120) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555800609) (lf 8117414160427787976742) (lf 53332555800609) (lf 53332555800609)) (lf 3457327)) (node (node (lf 6641602578041397330052) (lf 9371783754641110941742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 6936696424625011425292) (lf 1630279) (lf 1630279)) (lf 892971) (lf 3473779))) (node (node (node (lf 1384583) (lf 1035951068658057312) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1144046255204073572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101190289) (lf 6936804515414115024916) (lf 15101190289) (lf 15101190289)) (lf 2040053)) (node (node (lf 11879456909) (lf 1117019159478976540) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 15234940950) (lf 103916265447603) (lf 103916265447603)) (node (lf 136903762043081) (lf 7010510433512864399392) (lf 136903762043081) (lf 136903762043081)) (lf 3383707)) (node (node (lf 102264984453258) (lf 15033204832) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107381) (lf 12617277500) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 8191210149419573297200) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 1035923583015338118) (lf 1144013269854765108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 8191183108030599725068) (lf 7047028807) (lf 7047028807)) (lf 1663147) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 1008908577555300406) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 84671925010446) (lf 13758980235) (lf 13758980235)) (lf 7584210991)) (node (node (lf 11476787339) (lf 16643981340) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 1022435872064864268) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564237461) (lf 87970996813846) (lf 14564237461) (lf 14564237461)) (lf 17114783959)) (node (node (lf 83417800140907063963435012) (lf 123156980039726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 1022439171941974048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 191321466445852) (lf 122056528871456) (lf 191321466445852) (lf 191321466445852)) (lf 3277077)) (node (node (lf 51131384569869) (lf 6862972516317008347180) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819341497) (lf 15571116136) (lf 12819341497) (lf 12819341497)) (node (lf 9076870068535266394278) (lf 107764756545596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 138550008930348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1135039059975864378) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 101164599672846) (lf 14832738501) (lf 14832738501)) (lf 16040714415)) (node (node (lf 7527046280383705464964) (lf 1116988373152940060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 1022439170734014478) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 8117414151631694954518) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933496)) (node (node (lf 117657878806662) (lf 14362001462) (lf 117657878806662) (lf 117657878806662)) (node (lf 136901614280873) (lf 1022425978204897318) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101321423) (lf 104464611000356) (lf 15101321423) (lf 15101321423)) (lf 3178789)) (node (node (lf 11476967587) (lf 9372062976718496792620) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 6124994649384040972300) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 8191327255104513048646) (lf 136904835915977) (lf 136904835915977)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1035940073541779532) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1135033563759820878) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972559) (lf 6789095454835348815892) (lf 14966972559) (lf 14966972559)) (lf 2023669)) (node (node (lf 1187857) (lf 138552827101212) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 15234924564) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 6936804518712649908250) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544365527102)) (node (node (lf 10805780629) (lf 139650460008506) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 1022420481854636088) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321437) (lf 104464745218086) (lf 15101321437) (lf 15101321437)) (lf 3244337)) (node (node (lf 810742502202318980) (lf 9371954891426951331886) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486189767) (lf 7231862344203410636812) (lf 127007486189767) (lf 127007486189767)) (lf 811051) (lf 3424633))) (node (node (node (lf 1253521) (lf 138553901244518) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 9372026979807314968678) (lf 34637904994343) (lf 34637904994343)) (node (lf 16175079629) (lf 7010609506107596963860) (lf 16175079629) (lf 16175079629)) (lf 2007221)) (node (node (lf 1450129) (lf 138554572144668) (lf 1450129) (lf 1450129)) (node (lf 103915996995733) (lf 1022420479841370138) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885001) (lf 6789194540624220913696) (lf 16711885001) (lf 16711885001)) (lf 3260681)) (node (node (lf 51129505521691) (lf 16913268832) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 15235268670) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 118759067680816) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 3825541159) (lf 1135024765921837108) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 8191201122429109239820) (lf 13490512069) (lf 13490512069)) (lf 7584194637) (lf 95666571690012)))) (node (node (node (node (lf 548883) (lf 2064389) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1035945568885194806) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 87970459942926) (lf 1663171) (lf 1663171)) (lf 8523735119)) (node (node (lf 7453250302387237781643) (lf 918828887084204060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 15234859020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443285653) (lf 7305658333195195957270) (lf 16443285653) (lf 16443285653)) (lf 66527500640313)) (node (node (lf 99516071190675) (lf 139649654702126) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 1022413883442593828) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810637) (lf 6789194542823244169252) (lf 1810637) (lf 1810637)) (lf 3211543)) (node (node (lf 1297054836503805968) (lf 1135006073687015468) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819308705) (lf 6936615359831718608908) (lf 12819308705) (lf 12819308705)) (node (lf 62129454243941) (lf 8191327249606954909756) (lf 62129454243941) (lf 62129454243941)) (lf 3375457))) (node (node (node (lf 565253) (lf 1144009971790233646) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 1144052856300486714) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480269) (lf 8191210130727875624974) (lf 15906480269) (lf 15906480269)) (lf 1657386792662171696)) (node (node (lf 9961448974183116652550) (lf 138550545121308) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 1022401787740766228) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 104463671476246) (lf 135804250415303) (lf 135804250415303)) (lf 1121530463204868280)) (node (node (lf 3825410071) (lf 16643981366) (lf 3825410071) (lf 3825410071)) (node (lf 1116994424494424216) (lf 1044959919260631078) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587351) (lf 8191147093527231856678) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 8338730055520019054755) (lf 1135006073821233198) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1017924579749298371) (lf 5903651734897633214476) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1117024664621465800) (lf 122060286967896) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3285391))) (node (node (node (lf 598023) (lf 138552290631758) (lf 598023) (lf 598023)) (node (lf 103915460010125) (lf 1135033564296691798) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 84672327663636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023603)) (node (node (lf 2214731789) (lf 1117015860944044060) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1022418280549646358) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 103364428267546) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 140203773386943)) (node (node (lf 14563942553) (lf 117661569302606) (lf 14563942553) (lf 14563942553)) (node (lf 846779546229620890) (lf 1022439173552586808) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321377) (lf 127554489745446) (lf 15101321377) (lf 15101321377)) (lf 3473717)) (node (node (lf 88859811084653856798556166) (lf 9371981913024715604014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 7010510422517748121612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941731) (lf 3219847))) (node (node (node (lf 1646745) (lf 139654889267326) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1022395190134030348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16175079569) (lf 108861583835156) (lf 16175079569) (lf 16175079569)) (lf 8121147479)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 1044959918455324698) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967087307) (lf 96767761055776) (lf 14967087307) (lf 14967087307)) (lf 3195149)) (node (node (lf 33537051025421) (lf 2064484) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 1022439174492110918) (lf 16980091053) (lf 16980091053)) (node (lf 57731273252903) (lf 7010609525898806263864) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 7046766629) (lf 1080962874132430900) (lf 7046766629) (lf 7046766629)) (node (lf 1646789) (lf 8117459182130410602508) (lf 1646789) (lf 1646789)) (lf 7315497005) (lf 117656804573212)))) (node (node (node (node (lf 1204359) (lf 17046741118) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 1144040757645852726) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 8191102044336818536462) (lf 51132458639373) (lf 51132458639373)) (lf 17114734831)) (node (node (lf 80999653353768227677749252) (lf 1080958476085461020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 1022405085873045518) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154915709076) (lf 6936804516513626652694) (lf 134154915709076) (lf 134154915709076)) (lf 136905775456473)) (node (node (lf 810731505810817156) (lf 126455917625396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136281) (lf 1022435873675477028) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218701) (lf 7010591500505180471332) (lf 139103322218701) (lf 139103322218701)) (lf 3326231)) (node (node (lf 1297089471455625232) (lf 9371783753541599313964) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685025441) (lf 6051198665889813790732) (lf 12685025441) (lf 12685025441)) (node (lf 66528037642343) (lf 8560289152679581302844) (lf 66528037642343) (lf 66528037642343)) (lf 3375461))) (node (node (node (lf 1613957) (lf 1116991671687872519) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 1135030265090670668) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 118756785979406) (lf 52232104501263) (lf 52232104501263)) (lf 16175177961)) (node (node (lf 96216999387275) (lf 1144016568389681180) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686353) (lf 1022413882368851988) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 127553416003606) (lf 135804653068439) (lf 135804653068439)) (lf 139104597409980)) (node (node (lf 5972893717) (lf 113262180548666) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1022435874480783408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8117396146029278461990) (lf 1843297) (lf 1843297)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 138550142484526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 8559982881516640485388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9150666052579047833768) (lf 3457393))) (node (node (node (lf 598057) (lf 1117010364392734806) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 8855473106447699329120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214353) (lf 87970862596116) (lf 13893214353) (lf 13893214353)) (lf 8121131109)) (node (node (lf 10805715087) (lf 136347495727132) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1022435872735952918) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 122056126218266) (lf 14564384969) (lf 14564384969)) (lf 140203706269886)) (node (node (lf 32437539397651) (lf 14362116182) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064504349) (lf 1022435875286089788) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272225) (lf 8117414165925346115632) (lf 15101272225) (lf 15101272225)) (lf 3309881)) (node (node (lf 783718705347707014) (lf 9372062977818008420398) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 8117360102938608271372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958091) (lf 3408255))) (node (node (node (lf 1006739467) (lf 442396) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1022405085738827788) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069697327248) (lf 6125012669280108625942) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 8523800631)) (node (node (lf 10134659219) (lf 11543543852) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1022413883174158368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14899970250) (lf 8117414157129253093408) (lf 14899970250) (lf 14899970250)) (lf 3162383)) (node (node (lf 33537319477269) (lf 16913317990) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705591) (lf 1022439175700070488) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 8191210153817619808312) (lf 131407277777095) (lf 131407277777095)) (lf 3457357)) (node (node (lf 11342766245) (lf 8855473082258443518004) (lf 11342766245) (lf 11342766245)) (node (lf 1908937) (lf 120955675049996) (lf 1908937) (lf 1908937)) (lf 16980484301) (lf 126452897726492))))) (node (node (node (node (node (lf 90119) (lf 1105974) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 9372026952319524274228) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 6051207674188580175886) (lf 13893214411) (lf 13893214411)) (lf 7584211047)) (node (node (lf 11476770955) (lf 15033171996) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 1022420478901846028) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 7010483406417541988374) (lf 16443482329) (lf 16443482329)) (lf 16712130791)) (node (node (lf 12013756563) (lf 98967723868206) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 1022425977802244128) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 118757993938976) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 33537050976269) (lf 16913465464) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 15235514460) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 118759604551736) (lf 131407143297191) (lf 131407143297191)) (lf 3178841))) (node (node (node (lf 1335443) (lf 837764097751072812) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1135024766324490298) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285601103884) (lf 96766553096206) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911023)) (node (node (lf 112711552868493) (lf 95664222879772) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524526737) (lf 1022425976594284558) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775720983) (lf 7010609507207108591638) (lf 52232775720983) (lf 52232775720983)) (lf 136905641107641)) (node (node (lf 83573018345606) (lf 12482723894) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416622761) (lf 1022413883576811558) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701903) (lf 7010609514903689986084) (lf 69825498701903) (lf 69825498701903)) (lf 3211553)) (node (node (lf 1335331) (lf 9371981911925203976236) (lf 1335331) (lf 1335331)) (node (lf 104466222547104) (lf 8559955859918876213260) (lf 104466222547104) (lf 104466222547104)) (node (lf 66528037642281) (lf 122058542137406) (lf 66528037642281) (lf 66528037642281)) (lf 3424615))) (node (node (node (lf 581639) (lf 1116994971229945914) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 9372062994310682837068) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 6789077440436839301140) (lf 16040714439) (lf 16040714439)) (lf 974947)) (node (node (lf 7600842263877932630150) (lf 1035941170838618140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 1022438071625023508) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 7010510430214329516058) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14093884496544902529118)) (node (node (lf 10805780631) (lf 131953878499386) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 15235153968) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457348696) (lf 103365233573926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522863)) (node (node (lf 774711505958748292) (lf 1135019267960963118) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 8117288045344570212364) (lf 56630687948871) (lf 56630687948871)) (lf 909411) (lf 3539315))) (node (node (node (lf 1646727) (lf 126452763508836) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 1144050653250650212) (lf 1433647) (lf 1433647)) (node (lf 16174932113) (lf 7010591491709087449108) (lf 16174932113) (lf 16174932113)) (lf 16712114357)) (node (node (lf 1187981) (lf 138553900974108) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 1022405086678351898) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 7969741125347505913888) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 18143888236565) (lf 126458870415456) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 15235252284) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 104465416306736) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 1384489) (lf 1135009372758818868) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 101164465455116) (lf 5973286981) (lf 5973286981)) (lf 1071986468854513834) (lf 136348368306183)))) (node (node (node (node (lf 286731) (lf 1106020) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 1116994970222805046) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 6493974567954688507918) (lf 13893198019) (lf 13893198019)) (lf 8523735143)) (node (node (lf 13624270987) (lf 2064412) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 1022438071088152588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449493) (lf 8191093041535610290198) (lf 16443449493) (lf 16443449493)) (lf 16577781975)) (node (node (lf 10182728842672787832836) (lf 131953073193006) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 1044959918857977888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 127554087092256) (lf 1843421) (lf 1843421)) (lf 3293461)) (node (node (lf 1318945) (lf 9371729710346070769708) (lf 1318945) (lf 1318945)) (node (lf 12819341489) (lf 5534662810227242549260) (lf 12819341489) (lf 12819341489)) (node (lf 8781695141208057757862) (lf 7969885255928744820796) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342681))) (node (node (node (lf 106501) (lf 1144008872412823596) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 9372026955618059157562) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 8117414147233648443406) (lf 15906480325) (lf 15906480325)) (lf 1974385)) (node (node (lf 918828891447050372) (lf 138550142418972) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686383) (lf 1044959917650018318) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 8191201127926667378710) (lf 122610110881991) (lf 122610110881991)) (lf 1121531563521802424)) (node (node (lf 1253401) (lf 15033172022) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 1022435873809694758) (lf 136901614280857) (lf 136901614280857)) (node (lf 17114603743) (lf 127554355527716) (lf 17114603743) (lf 17114603743)) (lf 3227941)) (node (node (lf 12013838499) (lf 1144052855360962604) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 6936651388628737638412) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915945) (lf 118760544075846) (lf 136904835915945) (lf 136904835915945)) (lf 3391851))) (node (node (node (lf 1630343) (lf 1117004866834595916) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1135039061318041678) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714383) (lf 6936669407425293664276) (lf 16040714383) (lf 16040714383)) (lf 2007267)) (node (node (lf 1140973581) (lf 123152013983772) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1022401787874983958) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 8117396139432208695322) (lf 66526963769431) (lf 66526963769431)) (lf 115457101795695841518534718)) (node (node (lf 12416393365) (lf 123158993305676) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 1022421581366280248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025212065) (lf 118758396592166) (lf 123710025212065) (lf 123710025212065)) (lf 3309873)) (node (node (lf 1368103) (lf 138550142861358) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8191093036038052151308) (lf 127008023060679) (lf 127008023060679)) (lf 614443) (lf 3449251))) (node (node (node (lf 1384593) (lf 1144040758115811430) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 9372063008604333998182) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101173905) (lf 8117414150532183326740) (lf 15101173905) (lf 15101173905)) (lf 2023543)) (node (node (lf 1204243) (lf 138555109081116) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1022425977399590938) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711884953) (lf 6936768493214165762080) (lf 16711884953) (lf 16711884953)) (lf 3293449)) (node (node (lf 15944730714125) (lf 139653010145376) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 15235317828) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 120958090969136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821)) (node (node (lf 7046766631) (lf 8486511179185817124916) (lf 7046766631) (lf 7046766631)) (node (lf 1646791) (lf 8560136003903971360780) (lf 1646791) (lf 1646791)) (lf 7584194605) (lf 98965106622492)))) (node (node (node (node (lf 1204357) (lf 2064517) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 138553498271798) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 7305649321597894688782) (lf 1663115) (lf 1663115)) (lf 8523735087)) (node (node (lf 1155085) (lf 927836086473162780) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1022398488803180558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184308420) (lf 91269531746326) (lf 134155184308420) (lf 134155184308420)) (lf 13872496543863466164312)) (node (node (lf 10268876947) (lf 12080037940) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 1022418281489170468) (lf 31339772813337) (lf 31339772813337)) (node (lf 2072797) (lf 8117360116132747804708) (lf 2072797) (lf 2072797)) (lf 3227927)) (node (node (lf 10625756950164750401552) (lf 837764092583657516) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819243169) (lf 78074720927756) (lf 12819243169) (lf 12819243169)) (node (lf 66527500755045) (lf 118759872987196) (lf 66527500755045) (lf 66527500755045)) (lf 3473761))) (node (node (node (lf 1155205) (lf 1144009971924451374) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 1135020369485873228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 104463134605326) (lf 130306960629901) (lf 130306960629901)) (lf 16175194345)) (node (node (lf 9961593089371192508422) (lf 136347495350300) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 1022405086275698708) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 118757322850326) (lf 119311441649815) (lf 119311441649815)) (lf 1040507)) (node (node (lf 5972893719) (lf 2064438) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 15235072038) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 8560081975002093977638) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 1351717) (lf 9371756733043346669614) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 6789095450437302304780) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465768) (lf 127557845188696) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375473))) (node (node (node (lf 204817) (lf 1008923973335646294) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 9150666042126304673878) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214409) (lf 6789122476433113088020) (lf 13893214409) (lf 13893214409)) (lf 1859763)) (node (node (lf 3288473613) (lf 138553498271772) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 1022420479572934678) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 104463939911706) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204243271902)) (node (node (lf 14564139161) (lf 123159127523406) (lf 14564139161) (lf 14564139161)) (node (lf 855786745484361882) (lf 15235219512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305049) (lf 8117396151526836600880) (lf 15101305049) (lf 15101305049)) (lf 3424567)) (node (node (lf 127004935774371) (lf 1135039059170557998) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 8117315066942334484492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941707) (lf 3416479))) (node (node (node (lf 1646761) (lf 11543085084) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 1022398488668962828) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080987069697327304) (lf 118757188632596) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 8121147447)) (node (node (lf 3422740499) (lf 11543167020) (lf 3422740499) (lf 3422740499)) (node (lf 103915996881045) (lf 15234973722) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087259) (lf 7969822190140798730272) (lf 14967087259) (lf 14967087259)) (lf 3244301)) (node (node (lf 51129237069837) (lf 17046683748) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429913260) (lf 1044959921408114758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 7305757431078695960632) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439)) (node (node (lf 3825606697) (lf 1116991671688265780) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 108861046964236) (lf 14564270277) (lf 14564270277)) (lf 16980517101) (lf 6711115783)))) (node (node (node (node (lf 1597575) (lf 17046757502) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 1144046255204073526) (lf 11611234443) (lf 11611234443)) (node (lf 59929625468941) (lf 91268994875406) (lf 59929625468941) (lf 59929625468941)) (lf 16175194319)) (node (node (lf 81000833945388945089052676) (lf 1116987273641295900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 1022407284896333838) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134155184144532) (lf 7305739397988488773654) (lf 134155184144532) (lf 134155184144532)) (lf 136905775456441)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 1022438072698765348) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 8117396144929766834212) (lf 16980353229) (lf 16980353229)) (lf 3162395)) (node (node (lf 10625756950164750401552) (lf 1135020367338389548) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 6789068428839538032652) (lf 12416589985) (lf 12416589985)) (node (lf 66527500754985) (lf 122058407919676) (lf 66527500754985) (lf 66527500754985)) (lf 3391845))) (node (node (node (lf 1105927) (lf 1144013269854748677) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 138552156127308) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920488879339946054) (lf 120955809267726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 132507057856689)) (node (node (lf 113811198713999) (lf 112156897542172) (lf 113811198713999) (lf 113811198713999)) (node (lf 8855234388183685070992) (lf 1022418280415428628) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 6789122479731647971354) (lf 135804116066455) (lf 135804116066455)) (lf 139104597278908)) (node (node (lf 3825475609) (lf 117660227125306) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1022438073504071728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051161) (lf 8560118003799113007142) (lf 53332690051161) (lf 53332690051161)) (lf 3457325)) (node (node (lf 99517145063587) (lf 8264979110216524578862) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758931139) (lf 84671790792716) (lf 13758931139) (lf 13758931139)) (lf 1117024664621220008) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 138552827502678) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 138553900974180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101190345) (lf 7010501419716539875348) (lf 15101190345) (lf 15101190345)) (lf 8121131061)) (node (node (lf 11879456911) (lf 16912252956) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1022438071759241238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885015) (lf 127553684439066) (lf 16711885015) (lf 16711885015)) (lf 1148553160883421374)) (node (node (lf 1270030489893355530) (lf 126458199326806) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 33539064438813) (lf 1022438074309378108) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714764448) (lf 8191201142220318539824) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 1144052855495180334) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 96766418878476) (lf 1646665) (lf 1646665)) (lf 1958059) (lf 3441023))) (node (node (node (lf 1812045835) (lf 12482723868) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1022407284762116108) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069697294480) (lf 7010456384819777716246) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 7986798679)) (node (node (lf 10403094675) (lf 126455380754476) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1022418281220735008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14899970202) (lf 8560136014899087638560) (lf 14899970202) (lf 14899970202)) (lf 3211535)) (node (node (lf 51129505521685) (lf 139653412798566) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216705583) (lf 1044959922616074328) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 104465953177656) (lf 131407277777063) (lf 131407277777063)) (lf 3440975)) (node (node (lf 11879653543) (lf 9150620987438333214772) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 122055186694156) (lf 15638143177) (lf 15638143177)) (lf 16980484269) (lf 131948911755271))))) (node (node (node (node (node (lf 155655) (lf 12483354682) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 9372062981116543303732) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 7305586271203111387150) (lf 13758980291) (lf 13758980291)) (lf 8523751535)) (node (node (lf 13624254603) (lf 819228) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904807) (lf 1022421578413490188) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836757) (lf 7969714098252183502870) (lf 14832836757) (lf 14832836757)) (lf 16712130775)) (node (node (lf 801725406134829203) (lf 11677384750) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 31339772698647) (lf 1022435873407041568) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555702301) (lf 8560280130087163756576) (lf 53332555702301) (lf 53332555702301)) (lf 3195157)) (node (node (lf 51129237020685) (lf 17047715966) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866543) (lf 1044959923018727518) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 120958627840056) (lf 135805189808295) (lf 135805189808295)) (lf 3211609))) (node (node (node (lf 1597587) (lf 1035922481355735084) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 9371954898024021098554) (lf 12550758539) (lf 12550758539)) (node (lf 13758980237) (lf 7305739393590442262542) (lf 13758980237) (lf 13758980237)) (lf 17114718415)) (node (node (lf 774698310208405636) (lf 1035923578652311580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 1022435872199081998) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 7305757412386998288406) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 963853893275631750) (lf 13690830902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 1022420480646676518) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 8191201135623248773156) (lf 69825364418639) (lf 69825364418639)) (lf 3244321)) (node (node (lf 2617548835) (lf 9372026947921477763116) (lf 2617548835) (lf 2617548835)) (node (lf 104465954111648) (lf 81373255860236) (lf 104465954111648) (lf 104465954111648)) (node (lf 136905372803303) (lf 127556100358206) (lf 136905372803303) (lf 136905372803303)) (lf 3457383))) (node (node (node (lf 1171591) (lf 138550948454458) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 1135030265224888398) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893165199) (lf 82473304375316) (lf 13893165199) (lf 13893165199)) (lf 811059)) (node (node (lf 927837190414786694) (lf 138552290164764) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 1022439171136667668) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553853078) (lf 91269800181786) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 11812167728) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457348640) (lf 8117423167627042734118) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178801)) (node (node (lf 810740302977712260) (lf 1135020367472607278) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 8560009903114404757516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909387) (lf 3252619))) (node (node (node (lf 1187973) (lf 126452897726564) (lf 1187973) (lf 1187973)) (node (lf 26941189349415) (lf 139654889193572) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101173961) (lf 8117396136133673811988) (lf 15101173961) (lf 15101173961)) (lf 2072821)) (node (node (lf 11879587985) (lf 1144040757645852700) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1022407285701640218) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950553) (lf 8117315077937450762272) (lf 16711950553) (lf 16711950553)) (lf 3211529)) (node (node (lf 18143888236557) (lf 131956428636256) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980091067) (lf 12617474108) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 107763951239216) (lf 1859747) (lf 1859747)) (lf 3178813)) (node (node (lf 2751782949) (lf 9371783757939645825076) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 7010609501709550452748) (lf 7047028805) (lf 7047028805)) (lf 1941613) (lf 1105948)))) (node (node (node (node (lf 548875) (lf 15435874309) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 138550947823670) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 7969714093854136991758) (lf 1695947) (lf 1695947)) (lf 7449927759)) (node (node (lf 11476885643) (lf 17046683676) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 1022439170599796748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832672917) (lf 90170020102166) (lf 14832672917) (lf 14832672917)) (lf 1144050661371723990)) (node (node (lf 10182836929063844724740) (lf 136351119769646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 15235022880) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305037) (lf 7010510435711887654948) (lf 15101305037) (lf 15101305037)) (lf 3326229)) (node (node (lf 53328528777241) (lf 810742497637990444) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341473) (lf 5903597691702104670220) (lf 12819341473) (lf 12819341473)) (node (lf 9076870067985174806694) (lf 8191246184813662093372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342685))) (node (node (node (lf 172037) (lf 138550143131694) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 1135043458022441018) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 103363622961166) (lf 13758931085) (lf 13758931085)) (lf 1657386792662171752)) (node (node (lf 918828891648401540) (lf 98962757812252) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 15234875406) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 103364159832086) (lf 135804653084887) (lf 135804653084887)) (lf 9187586568371679461560)) (node (node (lf 1677910037) (lf 819254) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 1022438072832983078) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 6789194543922755797030) (lf 140202833862871) (lf 140202833862871)) (lf 3260709)) (node (node (lf 11476983971) (lf 810743594062610478) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 7010438364923710062604) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 120959567364166) (lf 136905372803273) (lf 136905372803273)) (lf 3457387))) (node (node (node (lf 139271) (lf 138552156414028) (lf 139271) (lf 139271)) (node (lf 130304812916909) (lf 1117010363385938006) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 8117261028144852451348) (lf 122609439695047) (lf 122609439695047)) (lf 2007219)) (node (node (lf 2214731791) (lf 1035951066443415580) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1022405086409916438) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 101165404979226) (lf 66526963769417) (lf 66526963769417)) (lf 140204310388959)) (node (node (lf 14563877013) (lf 136353133035596) (lf 14563877013) (lf 14563877013)) (node (lf 855787295844221082) (lf 1022435875017654328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321433) (lf 120957419880486) (lf 15101321433) (lf 15101321433)) (lf 3375413)) (node (node (lf 56628540203047) (lf 1144009971320258606) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 90169349013516) (lf 127008023044291) (lf 127008023044291)) (lf 109412288176133264657432618) (lf 3473785))) (node (node (node (lf 1646737) (lf 1144040758250029158) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 1144052859253276774) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174915729) (lf 103364025614356) (lf 16174915729) (lf 16174915729)) (lf 8523817079)) (node (node (lf 1543675923) (lf 1144050653250650140) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1022435873004388378) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930329) (lf 7969786161343779700768) (lf 136904298930329) (lf 136904298930329)) (lf 3326217)) (node (node (lf 33537051025429) (lf 15435874404) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058221) (lf 1022435875957178438) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 122057602613296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205)) (node (node (lf 3288670245) (lf 1135030263480057908) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 103363488743436) (lf 14564270279) (lf 14564270279)) (lf 7315693645) (lf 9060139036)))) (node (node (node (node (lf 1597573) (lf 2064391) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 1144037459110920246) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 90169483231246) (lf 1679437) (lf 1679437)) (lf 7449731119)) (node (node (lf 24740957888523) (lf 963864884028997660) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 1022399588314824718) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776175764) (lf 8191147084731138834454) (lf 120960776175764) (lf 120960776175764)) (lf 13872496543863466164280)) (node (node (lf 12147925139) (lf 102266661453876) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1022420480512458788) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353229) (lf 8560081973902582349860) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 1297089471455658008) (lf 1144008871808253996) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685090993) (lf 5682263784414951669772) (lf 12685090993) (lf 12685090993)) (node (lf 57731273498697) (lf 8560280145480326545468) (lf 57731273498697) (lf 57731273498697)) (lf 3490145))) (node (node (node (lf 1220741) (lf 837768495797583924) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 1008918473428697164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 107761669537806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192074417)) (node (node (lf 81605370723237347941498886) (lf 16911876124) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833297) (lf 1022407285298987028) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 120956346138646) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 2214797333) (lf 17046683702) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 1022418282294476848) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579599) (lf 96768163708966) (lf 140202699579599) (lf 140202699579599)) (lf 3260711)) (node (node (lf 55528894341157) (lf 1008901980485500974) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 6936669403027247153164) (lf 55530505150531) (lf 55530505150531)) (node (lf 1080992019110232232) (lf 122060555403356) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408241))) (node (node (node (lf 598033) (lf 117656804687958) (lf 598033) (lf 598033)) (node (lf 130304812884109) (lf 1035951066443448416) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101190349) (lf 6936696429023057936404) (lf 15101190349) (lf 15101190349)) (lf 135256306630834)) (node (node (lf 3288604689) (lf 126450683117596) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1022421579084578838) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449987383320) (lf 118757591285786) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 140204243271870)) (node (node (lf 7969822190145161576596) (lf 16913121358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 1022421581634715708) (lf 1548349) (lf 1548349)) (node (lf 123709890961569) (lf 8560118009296671146032) (lf 123709890961569) (lf 123709890961569)) (lf 3473719)) (node (node (lf 127005338443943) (lf 9372026949020989390894) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 91268860657676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675) (lf 3359103))) (node (node (node (lf 7379454317793767374980) (lf 11677319196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 1022399588180606988) (lf 105015240155307) (lf 105015240155307)) (node (lf 1008919579920498832) (lf 120956211920916) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 8523800679)) (node (node (lf 5570224147) (lf 102266124582956) (lf 5570224147) (lf 5570224147)) (node (lf 6936804533563976614036) (lf 1022407286104293408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832722075) (lf 8117396142730743578656) (lf 14832722075) (lf 14832722075)) (lf 3260685)) (node (node (lf 51131384569883) (lf 131956831289446) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 15235334214) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 8117414170323392626744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 7046832169) (lf 138550545514548) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 118756651761676) (lf 15638012101) (lf 15638012101)) (lf 16175177933) (lf 9060515868)))) (node (node (node (node (lf 1204363) (lf 783720902222528556) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 138555109081142) (lf 11745452195) (lf 11745452195)) (node (lf 12249124504285601153092) (lf 7969786151448175050766) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16175194287)) (node (node (lf 81000834017446539126980612) (lf 138550008184860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 1022408384407977998) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 7969822184643240591382) (lf 1761367) (lf 1761367)) (lf 136905775325369)) (node (node (lf 10256632912558071889926) (lf 136351522422836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 1022439172210409508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 8191183121224739258404) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 15100813465) (lf 1135024765384966188) (lf 15100813465) (lf 15100813465)) (node (lf 855787295642878112) (lf 6936642381429482881036) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66528037642341) (lf 127555966140476) (lf 66528037642341) (lf 66528037642341)) (lf 3457381))) (node (node (node (lf 122887) (lf 102263641554998) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 1144026463994675276) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 122055320911886) (lf 14966972619) (lf 14966972619)) (lf 16175177905)) (node (node (lf 113811198697611) (lf 1035940071326973980) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 1022420479438716948) (lf 1466419) (lf 1466419)) (node (lf 1108007568621101254) (lf 6936696432321592819738) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 139104060407996)) (node (node (lf 5972959257) (lf 123157785346106) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559987) (lf 1022439173015715888) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690051105) (lf 101166210285606) (lf 53332690051105) (lf 53332690051105)) (lf 3359023)) (node (node (lf 99517413499043) (lf 9150422825756193669166) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758963909) (lf 6493974566855176880140) (lf 13758963909) (lf 13758963909)) (lf 909421) (lf 3391859))) (node (node (node (lf 1187975) (lf 1144031962157006934) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1144040757645852772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174932169) (lf 91269397528596) (lf 16174932169) (lf 16174932169)) (lf 7852564533)) (node (node (lf 1187983) (lf 139646433263644) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 1022439171270885398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 6493992592248802672672) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 12550627475) (lf 136353804124246) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 1022439173821022268) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 103365904662576) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 1035920284480454790) (lf 837768490630168628) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 6936804511016068513804) (lf 4899528773) (lf 4899528773)) (lf 1859787) (lf 3473791))) (node (node (node (lf 1812062219) (lf 13690830876) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 1022408384273760268) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069563076752) (lf 84672461881366) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 7986798647)) (node (node (lf 12013707411) (lf 136350985551916) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1022420480244023328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122060556288154) (lf 103364830920736) (lf 122060556288154) (lf 122060556288154)) (lf 3244303)) (node (node (lf 33537319477261) (lf 136355548954736) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216672815) (lf 15235481688) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805324288199) (lf 7969885253729721565240) (lf 135805324288199) (lf 135805324288199)) (lf 3457359)) (node (node (lf 12416524455) (lf 9371981916323250487348) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 127552744914956) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 136348502523932))))))
set_option maxRecDepth 524288 in
private def p27432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17842ef80931cd136f630685768f0336f43c04f5181be11047a64f4f8c9a19443544f4d811a030a7a5c04700960a427a4c9570a4e25827a3c5f1036e08d27a2c5670bc2071c12e4f438abe158452e4f418cc613b43564f3f986a09b46a54f3d9992059c5ee4f3b8d0e198c26e86ac93a3185430689d09dfb008c2088efc8d671a1c26146b18d62192c3594f3982ca05e45dc4f378cc6195a79ac6631dc93cce3eb879a9e631584308867f039e15da3aec2b504c51b8e371875c9cb7396c139474f8abe1e6c3a7856d05ba164418886aa9e53158c7944f2f8d063c4239ec7bd0e793cb66948c6f05b235e2795c16d15c9371610a8dc49e53169c3428f0e9e4f0a641394f2598b62f240b68cc09e47169c790c6190c853c7e0db8d188eff1ef43bf4cbf9e3a2f0c0b68cbe9e3b05940bc8bb69e37156c0d14f1985a2195a78bc6b7042a0de419c479f85ba1d4e3cf87bd0ea53c563a187629e27079c5994f0380ba3c0c0504f118c361b5a787c6190b151e9630f82ad0c851df63d287cd0ef93c3626e84be9deb1ef43cf40b5807e02d2374c60d0ae913563e386e900b9066e0cd8ef509a93c2e3c287118fa21c423dfc7d50f7e1922784c1951de73bcc38a4f078f0e1c1e3e987069e0b0f9426b4f039dda1b9a3c4c7890f8e3c06393819c8e070a7c059874d0f221c0a77fc0ef024138ee0c986f39c761bca77ec3d708a513be2778efb88e601da773ca0f1dce288a3aac7cd0ea91f063e687c10c913be63e387889def1c8c37dc7d10df53bd63c48ef38f8e1c9a778c7a70ec53bbe1bc8a229ddb1f4c3794e3f860e38fa775c15301ce01da774c37b1dcf0df44dd4ee587f21aa2771c0e900ed3b860c683a89dbf135c375c05d0dd61e2a76ec3970c851cb63e3872c9db7037c03b4ed982aa01da76bc2bb057201da76ac2a71da7187c1494ed1875e1252767c6291cf53b3634486210dad1e5e35b837b0f2d3aa675486d68f331e643c04ecb81d601da764c76b0ec93b1e3ab87a78f7a1e9a762c50509f53b0e29684fa9ca3173c72887629c9f1adc1bd8e4e9d8339a42f24ebf86ce377a729c5611ca53af633b860d0d893aee2ef85009d730f142ba4eb78c9e0b3424a83bd00553ad62fa86ba9ccb17cc7324eb38cce1af2758c3f700ed3aae20485130a0139de75583530a020b3473b4ddf8d7a1afc3278dde8e3b1f4438e4eaf8e523ab6375805c9d57178c280475b8f221d6a39dc4d909851b8e371873a9d53194c1a64ea78c0e1b12752c15106651ebe3d785ce9d47186c36a4e498a223924750c5d50d7d3a7e2fc840f1d013a7630f828e9d371a2c36a4e71859a0b3c73885029d33102427d4e9784420e041a84e9584421792749c64f09313a4626484988d971ad43654e8f844e05841a94e8d80de01cc0d14e8b8c361b6a744c61d1c551e5e33d86c88dbf1b7c3cb4e87820204aa742c6070cf61b12741c66709311b1e30a86b50cf60dfc3634e818c3a1792206c411081a00aa73fc6b50cee183436345798ac215e273ec5630c460f44346858e9cf70e1c36b4e798ac6159c0ee47ab8dc61eac2e74e77859e39d620a8e709ce702440af8e71882600aa737c40b080e00aa736c50d09f939ae72c87dc9cd315942b3802a9ccf19e429386c48ef71ef43bd451b8a3617ec35f4e658802398e04c84229cab1f5c3da473f8bda3954318873f0fb21ed2730c5ff1c55397e3038e5d8d6a1b1a3a2c22105251b8637087449cb71d0472cc7cd0f49395e10a82729cab084414d82728f5b1eb42e74e53878a15e2728c7bd0f5d393e16283389c9b0854162833c9c9705240924e498a2213ea723c6670a2a1ae2362c6b50d89391628c86670d711d0e3de87429c87076c31281de9c83012c0ed86251c0138fe190805d0eb21bae3d986ea8afb0ebc1ea427f809615f413f81dc860300e40fd81a9038d0bde17b864f060138f63838e3b8fa61c9271cc0d3032538de07f86569c6b0b1c1a640a78c3e02bc05385f7010e088c2f24e338ca612fa718c4af0cad38be01b814d00ed113e0d481c48763113c1d883d29c5b0fb422183d89c57086c2f24e178096385a714c04b03fe01da713c0fd023538960fa831e9c47058c1a58e2189f2179270fc0fd029a046a70ece050152386e10b85ff1c3310242f24e1783be00a41eb4e1587da110c23e4e13809a0fc403b4e11806a382a707c5630d12195a706c2531c09382e07e82f10235382670280a90bfe096a703c34302c5381601a80a69c070e4c1ce8d649c0307ec02581a903bd37fe13d8dfd809607f40f047758fa21dd26fdc6831bf1119e23380769bf318a41c286d69bef0cbc19880769beb0fec03b4df38a1a14ac6e64df18c56114a6f7c7d90eb937b635a82c50cf60cf46e386c688f737542a2447588ea01bc23d4deb8a2e37226f4c4010845379e2fe8dda9bcb178c2814de384360d941a84de18bfa0dcc12f4dc38abe197c2f88dc29bbf175c1a64ddd8bfa199c6edc3730d75376638a87c70dfd375e19482fa9bab1f5c3c94dd38cc21af26e8c5fd0d75373e2988dcd881e13ea6e5c5311b81372620485009b8f1f6c3afc7d50ebd371616183389b8706dc2b74dc1881e140a6dfc6b50c2a084436385cf0fb61eb63ea87ac8faf1f643eb46c18cce1b026dec6df0fc136ee28a84fa8b6b148420083c5087916ce2d980750b69) (ReplayFast.packedGroup 6 0x12e41e94733810602a2395c7330e551bf603d80b5013a3bb437e502f8216402c090471f81e6057409087150e3d40b60ae871d0de1191e04080d9018519163228647205739746e38338a053021407280a8a04f080c0e350258262407c07986ff0e2a0482758c03b1d61408e756805d0e2e1dbc0918013078d4086335849aa03f01fc05a501d96de2cb42b98b7c9bdb0fac6f6501b8432179280cc7830fb9405e0d381b8a02b09240e24dd58d9637542a3501384360d42808c0e1015d403e0a28128a01b042c805c7070e25402631185e4a00f036405750058c2a1b327e9c2c11fa53b3e0f98eac870f0e1c1108ecf0ca60d52801c34f06a2194c2ee86d6a0031bdc3854ffd9d5a3ff27ffc66f0d913eee1c38fba9ffb1e2c2694ffb8202049a7fcc66b0cad3fde0da856c9feb188c34683d10b113fce1fe85bc9fe306dc32f856c9f5f0d947d74fbf8cd21aea7dec38306ce3ef47df86ba9fdf039c0d14fed8cd20dc435d4feb842e097a7f4c21705253f9e10b85e49fcb06dc16e4fe3881a17927f0c6830db13f7e1c183630db6177471a4fdd8d0a163a7edc6850cc93f3e1c08fce9fb30e0415183a48ccb199419486ac9faf050c0924fd58cfe073c7988ec79d8e0c2a7e9c5610cfe1f02271c2c7069d01a603484e29fa312043724fcf84423e9a7e6c12b1d0e040c1a74eaf9d5e064a7e5c3af0935375e3328dd69f93178c12f4fc7858a0cea7e2c149025128ae501835b14553f0e0ff81e09f8301b403881a29f7f17442eb8ea89f7b192c32786d70bba0d327ddc62904423aa27dcc151034601b41994ec182c2057c1a58ec09f6f0f0424b4fb580d611fa7d9c2c705f53ec60a281249f570e0c7d54dbd9d56144c0b08dbc9f5f086c1a64fad858e195a7d5c21b1f4d3ea60428e049dff102477f4fa786c638d27d2cdbb0baa391a7d1c6890c421b527d0c3811ef53e7e2c886a89f3b16441e185889f370ebc1e940bb844602ec1494f99878212527cbc20103b53e5671b82e702353e4e1dc877300b93e2e1df85130929138e34384e300ea01cc03786631e6a384c1fb8f8a9f230c4417c4f8f811203027c6c66309d61ab27c5c49b098a3e2607d81249f0f04047c2c14702493e0e10685b69f03196c2ca86969eff0a4c14a821f03bd3df60a6811a9ef708841a64f799c6e046a7bbcd0d1a0a1a4c67c474d8dda1d3414f4f758e221b927b9c08901853dc634186d49edf139c3584f6d85560aa403b4f6988123da27b5c40f1b753da628984fa9ecf0e1431486da9ecb1a2c6fc4f6381be031a7b0c5fb0d753d7e3138e9a9e7317ec28e86b89e3b03a40d14f038ebe1eea77fc50f09f53bf628684fa9d73082c2db4eb785660abc03b4e4d82020492716c6ed0e9a0a8270ec52909f5382e10a833c8b77082c2dd4e098d06381e31386d49b5b03740634d4d9a9a15cc6d64ded875e0f5a3d6c7ad0f45371631385350da91d3e32f874e9b7b0b3c75b470381a21c0a3ecc02d1e050236023808c8fab006477e44ef88e213ba39fc29b0e7d029e01a80a68fa700d470e47d1806a38223e6c67d1d711f2e0268e2c8f8f0dec6f645b58c1e16d23e2c5611b791f0e0be8f388f7b05ec78e47bb8d6e37123d9c0411dfd1ba62b086e88ebb17e43ae47b186f239323d7c14d1c151e860418e068ad7157c2b5410b805e042a2bac5610ae906ee01881ba837300c40dc43b980660ee21ddc0330775027e016809e813700b404d409d805a0272050c02d0141048e020812282430104090411f8082047a087c02f021d02ce01f80b2816f00fc05b40b9807e02e20e9c04303a5074602181d0822300bc088410d805e04321e4c04507910f1e02283c68d931ad436445778ac215da3cec7d50f391e463ec87a08ee31ecc3b847378f661cda397c7b30e5d1bde3d986f68e031ecc38047778f661dda39ac7c70e691c563e387148e131f1c384478f8f7a1eba3c6c7bd0f751e0e3e687ca8ea31f343a847698ed21e3a3b9c7690ee51de63b4878c8edf1da43bc474d8f221d3239cc7910e711cc63c887308ed71f4c3b744818fa21202399c7d10e6519263e286488ddf1f0c32445cf8f62173a240c78309010176377805c8ddb1bb402e46e78dce0172372c6e500b91d963b2876b0fc61b3219cc6b706710cf635b833c86771adc19d46cd8d6a1b322b6c55f0ad915be2af856e9e9b011c7a64e4b8092392a787c5631e1d3b5610b8ed49b9b14d46e6427f83fa09fa720c1fb1c81390e0258e428afb01342be4e8780923a1a733c6131ccd0ec602683b0889f07ec2274e1f806e387a713c0371c4d38460a68e1083b7012c0ed41dd809607720efc04b03bd078e02581e287af01341eb43db809a0f6a1eac04d07a90f4e02683d287b301341ec41e1809607820e2c039038902b601a80ac815300d405441b38ace06ca1d9c5650765046e01b811a818b011c06240c9808e03222c7c5630b1d049e0248126825701240954129809204a2063c047018d030602380c08187011c06140ab806a02aa057c035015d049602481248b1b158c2c6458b8ac6162a2c4c5630b11070e01c81c2839700e40e541c78072071a0e4c03903910f0601d83c09ea3011c7a84e79809639e2116c231045a2f3a7aec40f0bc93d6e33186aa811b0304045808d0bc93d661eb85650cad3d5e32b81071ea53d562f086569ea7)) (q (ReplayFast.packedGroup 6 0x7c08d50f78ca2158c2b284c50986110c1ea50f5971643ce5bf869316a943c61fe85b8a1df158c470859511b143a62b1856703bd41f62b3906d840e071a82cc44b0c8d019e033806d01ca03ac7a247eb8ac6159425683d68fd31fa43f58076a04310ac772c3f30781385e158820d0c85161601b85849877158c474c8db11d2164c4714c3987e60394217847e986f10bc24a4c17982e2a340bc8ac4982f05f40c08a74981330245848a8d02f2059c56290e315e130266048a7b02d605f453c90e314e930260c08175030e2b948718ab491a3233c2c988d09807039482c495586020a3a434c0e508ed20ee328864d07f63b9241cc52712a91f9610281c68dd704dc0f690688b0f2dcc5bd84a715bd161607e80831cd112f62b1807300e216da25cc3fb0c821226075847c879b181c3378e5c809f01040278c0883371bac26840538ba2175c149404f955e01140218c39183a014c2c185870336013c35486ab096a41f2027c04f008630748368c2b155e011461c80530b0e066c83d858318820c0460b83cd18761a4c41d90e905b2046c60143cd8086307455780451872014c2c3819b20f640d20cdc0451872010c60e80530b0631042c3804f155e193c331906d060230ac60b83cd187612242468c371072300a029c043183a011461c8aaf00a6077c01281b10972066c70b81268973011461c8043183a014c0ef8025206a30ec7008c17009e198c8368c2b079a31041f885b8879b198c4348693186e20ec24982d91805014e0218c1d1c02305c0228c3900ea01c40298c3b096a0f5c013812680a7010c60e81ff185608046208071009e132434986b110760b64601805181f6046a027c04518722abc028866b097a41ec0928043183a2abc0228c390cd601440cd81b1096a01c40a281df009e304a028c043183a011461c8051079a051c0a48e17185630ec2c1869318810146169800700a20f3408c805318061e1c383810e879b0f343358043183a011461c8aaf0fc9014e0288053028a05246098c3b0972135a1e6c3cd008a30e41f783eb20410f36039866b008a30e455780fb079a30ac1738584879b011461c83ef00ea01cc037866b079921a6349856910d143b63b8878a90730b642b488388fcb049c013907b0b0e0f5a1e6c043183a011461c8aaf079a077c01281b10b0b066c09343cd9876010c60e80451872012455785830b0e1614620907b0d26049c3f283cd00ed066e25e8656809f011461c8aaf097a41ec24f8c3b0972010c60e85831882013c3498f851855013e027805100a6066a70bc07300e2385a875c1ff03bd30fe07d8143024d16162c185870d5112e60218c1d008a30e4557853b0a8230fc1f68443206212e41d883d9004e00a42c18585024e01c403581db1c2a11dc2fb864304ea437a874c143028e300c16c8c2aa1cf06a40e14bd18cce3ce25d6cbd106122eb2872c2cd044a0d326dec58f1f2e162200bceab0a26005c163864f1b7a0ef424e90e3829e389a847c65b211d42ce34190b29abb03a407583a497d72fac693822f1ab9438606d8f8ea1bf18fc31c85e4a1bb0e0c74550db9bee01dc2d886b0a1b319ec72e50d7840a072a7d6c66b1f59435601281c6a1a70d9c86650d18ac61a347fc50cf8e021c827dfc61b21650dae2fa836b1f7d43362fa90b48f9b15843e650cb8cc23ad2864c5f51c8d431e0a28126a18b15d434a83c3099212fa861c147025143067b48474a17f0e0c7f04e718a06105473850bd87a21a3425f4f0189aa3c0285dc5d509f542e62cf8694a16f147436050b58a2a1b02859c3830dad42c676487e31cb942be29484fc9dff14a477f50ad81aa0a7404d87499dda1d22855ce5d0b920ce2854c7830f71429e30d8e9aa14b14b436a50a3840e072a850cf7d0d59427e1fb83c0a13b0f1473385270fbe1dfc21e509b86e21af284cc2130671425e2fd8feca10b181c337859f210a397284ac41307813e463ef87dd1dea1e0c2b68697036a3e42849c65305f1424684687de8f6f1e743db508f8b3e15aa3e4c79d0f913fde77a8ff6a11b1e34318508b9caa1b12844c5910c5d11ee303847b0d95421e2b98db8a10b395431750838b62205403b508188ea11fc06f8452a0ff11f42d383d89e3703a478d41b985b206e283ec1470d4a1a7c093907b8206195a83cc08101b238140548647018210143159052a0ef111c0615035829240d27eec0ef021d10d62db8fdd0b7910a621a84290bc941d6166822506a541ce3ad870ca0e30f7c1d6810d20a20ee2837c57303a541b60a381ff066541ae21683c0a0d3034c016804101de1b9c3839066814305e405046358c7618d42f2506782f20432832c0f102ca04323c4c78909a1418e3b7871aa0c30eb41dc505f8c421b7282ec07109e1416e075847e9b6b01ac2784d4d9a9a36d282cc43108fd415e072847c8023047c00881d0a0ab192c24c50538bfe3f9a828c7730e1d413e0a984f094a3164c528504d80ea01b423e4e4b8202392a825c3e309a941262ea85e304b5411e192839ea08b109c21985e4a08707c4018804102663ab2244c4890cad410609780ef021a410405a46ef8f4e1bba820c7090dfd40fe0828656a07b03bc086503b821a402c3d95039835a071a37cc1fb03b5016602c805700b606e4398870d0df240de085800b013540d625a8126a0671a9c19950318886) (ReplayFast.packedGroup 6 0x181c86c51cb87d2472a8e2c13923893b8e0248ee2813f035404f5137826a44da8cec413233910fe213843e958704fc56140c581ba031270bc5f91c2d419e09b90668dfb033437e4f1b82963c6a830c3e120c1458e09a8fdca0df07b483741b983e206e27ecc3651fb13e063388f80a2b3112c7b1506b87f641aa2bdc3f10af545360a99162a1ff08148a65033841a40ca2c1c2010b05405e2ad915883cf079c80b40678ba6019a847c5e9211d2ca62e98b2894a3059c52847cd8c1e1f32818c3ed2061405610190148f8b19dc3e247b3825e1eca374c6770dd11ec635b87b08f5f00dc3d7429f81a20a7c87f8746800703640015139810244e2027c03f009d442606c9108a0bf1a2482f50b78bf642da7cdc3eb1f3539060d48e408afb0fac2be444f8072113a858c37b2162393a8f2c21306f60ce28f1c6891b7946e616591b89fd70a9c7f551e184360d948efc3831d51477629990a6a3b716fc2e1902a9db3082476c51d98782008c05551d78406070a876c20b0b79408e09a83ad094e0eec87684d28927039405741238926195a001c0810c8e18ac0604001a046000c000871702454756020813509a9474e0f68569034e06ea8e8c0df08963dca8e7c0f1027605c408651cd83f2050426a51cb82821a4c26b51c981c646628e3c6410b79471616c8110a38703942188732a0ff106c37e44ad888612b483f84f0a38317442ee825a9beb082c6fa51bf8122023c2f251bd81d6082c32082bca37703a423f457b8af611141ea518781ca461a8dcc2c9005546de01481c48df306a437c51b5889646ce06f8476a36317dc2f251af8a0646b60af802a9dc705147715181a3020ee28d5c68b1e2146a613c80dd0119469e1f683d4a34b125c24a866b1c4d36d62fa8e44852b01bc6da428d852a177414646cb8fc61b2a7e3c7db0ebe3f1a8d1c1451c99468606d8f72a33f14cc27d4ed3855a3b4a8cec023004e058c280519b81c246660418e048f8f08543e3519782ba1c7438249f581de27d281ec12f2079464e03d9192a32b1a4c2695193819a02728c8c2430bc9463e82280a8a31b1bcc04e518b87de01da8c4c3ed088e0f4a783c10d1e0e134a8c3c42f01514446072911084c70fec31d85bc84b309642eb8262a30b418c1e4518385a6043a8c0d0ed09a140ce0aa90328b07160c0ef4a5b94b6064a8bfc0e1015145f60858e3d9c7a064a8bdc0e11c0945e62178476a2ef01f404e5167826e459a29bc68b0a6e1b72784c1311e1204828bac20d00ed45ce06383850a710c8609981f9023e0c84891c75b0e3127d6097912313e945c603d916f819a02d28b6c1551c5145ae1f783d2a2d31c940ce516781de447a8b0c08101b202a2709c2071c252076776876b22c1206e40e881b00ed459631386daa2c70fe42ad84f0a2c3106c0c083b9001e02728afc0830fa14576022904a802b005400d807685e706b416842e585e60b9432b5073a0e604428adc41b013945661fc80e908ed10fe2a9843f10d1455e1fc8443095a0f4a8aac00b0139454e08d86631c6d4546343868507ad453e02283ad1f25453617281c6a29708342dc51498c46162a8a3c2ef1ef9419609b9064a28b0bbc70f5143810a021c2f2513b896244ea8a0c2710165439e0fd90e6a27f01c40945115805e445289ec5191d6544ee0a48ffaa27303647024f5f806a038403b4441888211342f246dd8c4e1b72142c5371ebd09e613c82850bc944de2538120813f08bc04f513580d601cc23e85f708ed44ce2a1817d0f1115362a681a2a2631bb43ad831e9d9f00c409a804107d23b3a897c13101e63c2408f512d81e205c4895c13b021a3c1c268512989ba449e331849aa24b04bc07781712075448e805810c80071ddc7568003078d448623e84770bee10da88fc17d223b065471e810ca2370fac2288f9a9beb03ac6fa40c584fa077401080c4972f00cc1f28eac8f7b1ef45cb8169173d445e447887d06fa21da6edc5fd0c9a376a813d02702fe05a453c5025894e2b8271fc56d0f3a1e8a050c0d301412da65be8541170d23460448e68919b23444664b4d819e4092594c5e1222d2b5e5b48a87169a2ca456b81f9005a034c09e8e3ea2332adc58a8b4b05b62af288bc261149e097a81bc2d70272042a789c12f13eb03bc08f49f38ac627c64f889f50b3627ca590d0371e262c8288acead0e160432889c0d901020302813caeb02ce2a1252acead0d261d641914a5181a601f404d4a4f8ace409a500c56314aa294452749fd940227f255bd113157e0b5455b511385ae0b6458b5111886202a281bc1f303da2c4252cca5902f605a45594a59957e059457548d394b2234a45fc4d50dce1bd43839036917b22fc2ca88bc96672ccc5428179157d2cce0bd8b32a21f006402f80a8a21b0bc43f2510b8c9a1aea884c08101892cce0bf8a74964b2c945a081e916652c960fb81ed16491fae1f787eaa20f1c5c09050ef98762e2a842c5e9210930ee2b18c3a958704c409b8adb00a22b0a785c1211e16134261dcc3b21de44162cd859f11ad28062c98a00a207033475651019c4e01842c240518286014287fc6fb01651bce379819494b71c8c388811e8fcb159c3f24a598ac6233c2ca88cc94af296452b859f14b529662ca859b14b11c0e021826d0e052c0e2b48b02a1fb04c409050fb808a010456c50f98152))) (q (q (ReplayFast.packedGroup 6 0x23724c8c5f9056a178c20a899104bd214615a885104b1263e10b825a90a340a412d473990a21ce44c78a4a8e730d5c1bd82c50cea1ce42e587830eaa1d4481583170cba471c16f82dd061a0c2c34c81ed1cc713340dd8a478e321eca51dc62b1fd106ee0d381ba946b13342a241d38a0e074c6f44851931e1ce41ab8675058a0dec8ed82132162171c306861323ca1d8c3bd8ec90fc61e5c42885230a3e0f46207850312c20f444bd48518a3e3da451a88c70a0e398a39cc98f0cea1ce442889ef06ae0dbc4d088d50e63479476487e30f2e147c10990b10c26291c3b1877b0b8e0b141bd91db0e623da42828e63147521466f9867506ae263c39c850d10a2292a957c2170c3e0a9c1474a4ba55e2482428c21323ca42c43648ec90c1a184c20a84130fc6292c4f4885110a646e43cb90d11e914ac6261868d0af94abe1b789009d2315f424d499188e602a239cc65d255d1cc620786c883a7059c2a341bb8e721cc40e98f810375263e4c8865d131d26461ab867506f60b142e587830ea21454333898f062e0b7c34c81091d21263e1b883730a2a0dec33a8e470baa17d43648213132242144c752af86ae19d41bd82c50b8a172c3c187550ea20c5c8e382df0d320c34077812f07d2128478547d3a2861f4a956c15909f94aae2fc87a4a54b084c95245278c26149c36652998c2a4a62954d29f07514a9e10b8290a54b181c85852a386b626ca950c68d0c4a162a94fc06d00d60cca94ec1690679092e11d824b0bc94a6e0b98bc8a533184c4e3529781320d745f752958c321632949c37b217a426445947c78c2a1f1a39fc59b039e1cfa7f3c62b1fcd4a4629a8dc08257040c095528f8bf2190a946c5fd0d7d4a2e10c906ca5131d4416e5287841238ba942c06b05794a0e193832508de01da940c151034549fe1bf90aaa4fb17f47f650bd86ba4792364c37b058a13ec280851f02b242f43644e17840a470470b527b839e1d843aa830aa4f316443d24f9d804a058a0ccc4010c5e3e7421e41978a620f446e54055832e01540cc5277a2c20972778c59b0f623bc479852758f4a0a341008f7ea4e70fec23b52718df21632937ce01051d49b635b82132447100491150bd9b8e0cf21e8c68d07a242f472584c6a4d708040f05235839e48d2934c5630b662e2a8bfc08322fd499e0db8ff10ea60b82815c37d0c2a08548155265a37e058a931c5f50d7d1e6e6f7879a8f57185c20087aaa4c30ad41d2525f855a0a3292ec5dd04bd496e2fc825ca3ff47f48ff84faa4b317e412f45798c1a15e28cfc409233d03160fe80c4a4af07f415e525586020a42929cd951b3e1a4c6bc5251815a482c0438500a49f0ba432b524d8a66140a925c039006e0bfa924c2290bc91b7629a86dca48f0f4434686231b7949160e785788b8b1ad42e250ab8c2a397241cc83912b1192630f8e1a8b971d842e545c58b8a19243e08ec90b971f7485545c58b96171274ac61f1d2947b630f91eca45746fc91546d98d1614cc36c52439a12490663b817917f548fe2998e9aa47b0d1c2f2500d81de04bc8064f759eea04825d9c18517653f9e2fe8ddb1fcd48ee0d4825c948316545204e759cea48e62ef86569ceb0b2473a45898d0a162291bc04b009a163a39bc5e304b907460e887370e2d48d6302859b0ce215da919c68b097d48c6019802d084948be77b8194a31b01f4069816723194036806811ea45b103c29584fe9e33009c0148f18a45740fc0b152298c1218ba7aec62b1eb9489e03980710b7948962f4859f0c5d1ede3db862e9e1f166c52e4035807200d412c40238046009c0b14e198bd617a451e4cfb8bee38622f9c68d1e1d08de04c85f3046d02ae07180aa98db31b45f4817919f5488e2f9878ea44306140c38cfaa43f086c163836906a5487630486329ce33794738835294d329842ca8a68a43725ec49a81cf12214866399825ea42f450c054521581c602ba909c60b0c613336342858a98cf319c666816d17c10f3e02683cf005548462ed85029ee703948cc4dab878a36aa6c1c59314dd1e463c887b49aff0a3c146862b1ee5327e6c18c9f095635fa907c59b14bd0d161a28500a41b37947388354a417020c0564ff78b3e196c2f49091079a0a643ef8ff704b51d5e10a82c5039e0c2c13987430ead4826695823317e1424e3259092a40f088471a5205a18604a40a182faa40710242fb8ec09ceb0b2c73a8502a403103c76051ff882a00aa8fec41309f547ee2ff8436a3f300ac02691e288cf11b423351f78bf247d610d825a9cb7073c72d91e6a3e717d4788864b0d75424630385e9079a167c84851f18d061b5a8f7c5951e6147b610b85f90bc947ae1f883d2a3d3197c2cf91c69d1317e42078e888f9317c432f859f238e1f247f850198b3e406271fc5e90b2638fc8f3501986fe471c80c83cc9df711c477d4ec78cfe073c76391e78b263cc284cc2c306b242628e3c3170cea1a5a841c5af210500060208000a303082c8e344ad8a9e12b2899c3e52301447609b911c9e0f04fc899413b82763c1a8a7c3df229d447e09b911e9eb301347ac50b18cf642c2811c3e1204547361f491cca0ff033483f4f0981e63c2240ec0d31039459e29f9166a0d304c4834509d81f63f5a322c613213917162e286449e8b174c7a2473f8c161cfa8f2c2c523c9478e31091e2a1b3) (ReplayFast.packedGroup 6 0x49ec19e45cb8a5a14442e586b909f6192c2ed90a48b9714b485d45c5842a394419e45c3870a0ab41d045bf8bb613ea2d0c3f908ed15be1ac89ac8a93080c1d4452f8cd2426a267c06b08ed12062cf90b9215248a220fc6050c5d100e1bc89b487a31a2c32b84c71c6605241dbd07b02490d864bd859b13010cf61628f16867714bc853433981de40ba18dc21506710b7e304922485bb3a846dd41d38432076a0dfc3af078102562f58632806b025401a92b7037e1e5c28f81d3111a24048588f6912a1074e95b837b037e39fc33a8e5d0c2600d43cb85230a3e0f4452441bfa56e1f6c3af8095120242f4446415b8c26488a07cc7490539025604a8035256e0dec33a80f9079a39743cb927f0c064a644e8852313aa103c2b189c90bf2406a07cc2c502b6196c33a80f9081217fc3ed875f0fbe3bd404a92b70e720dec755851302b21b243e3833b041e170c456882f10620d6c7fb892113aa0ad412f825b014a06d40e0856e82b703e404a92b7139a4b0c3e340f98e720b7415a85f9058a19d41bd87dd0eaa0b7c3ed875f0f061f7c77a8095045600d495b86b712e6157c32d87c1037e471c34b869506360c6426784cd01f2254432d90290bde06d4018856b04b609641db820f043a0cf4054815b01963f4207cc2c5115a230c81587c70e620d8407c840309021d9a0dfd2b712a2107c33a92b7006a02544b985a10b461adc16287dd0abe196c3e082dd0bf20ad43ed875f0fbe1dec39c837b0a0e17bc0e9840f08ca48c40df851f0a060564399833d041e097a0dfc6750fba1d5416f87e10dbe06fc2a38545061a063c0c884cd01ee3dd20e9c2c506f617bc0e985070fc21b7c3ef89c720561f1c398815902d20ffc281851f0a8d074e29285070fbe1dec6f487e10dbe1f6c3af81d30a8e05fc19d441f8cea4adc01a80950fc21b7c4b987df115a230c3e3873102b20ffc20085cd0a06231c282851f0a62151426688ca85bb1f7c3c692b7083e298416e86071c32422220fd2b72572260216ed2b7006a1f8436f87db0ebe1f7c3d3877b012a0dec33a82c511ba28f453089cd0a0e48d481585490b7e29742668ff512b506fe3498544812b00d495b837b0cea025472e87971cfe184c291897b12ae065c4b040958e720a8c10b92b706f61a4416283350fb61d7c20f82dd012a17fc755851304be056404185c5067606fc2e585b31b7206240b180fd18f1172e5348ff71e1d06fe2b186251c35025620f87df0f1a1dec77a92b70e7202540df85e70bf226042e4c6070c5d06fe151821704b606d44a8902912e5025604a85f9256e06fc2cf89728b7f14ec23a40958546085c01a92b70e720dec12f825b0b92025451e92b914850256151821704be025428385bf1fee25ca2e4d1610c3e0a440728e010152158c8a145bf94c216542f789771bd2158c7ae8a4c85bb0b744e2441f86f61f7c77a82dd0e720a8c10b92b70d2222cc46e841f0b7e4ae446185c511d516fe842902911d606d42fc825a883f2374348859f0fa623aa16ec035256e0dec33a82c5062e19744728e5d0f2e17242df85c70a3e3da44b98951111a0d6c28385cb1c9e1d443c1876305ba471c3bd8569083d239632e8317006a4adc1bd8675058a1f743aa87830616471c34c81cd03da16442668e63119623749508f8111c917362e692bc8b8b0ad42ff821704b607042e247d38bf20ad410b825b04be07043e945c58bfe0ad43e9825e8adf19ac2b783b5093a11a493645a58c3a3f8a01ad2b7006a25aa250c1351e150b7e0218041061d06ee335849509320efc9364035806a06ec1bd92b70cea0f343ef8ef50fba1e0c335850d211e25ca0ddc37b079a1f6c3af92b72526271432e837b079a1f743aa82c50cea0c5c185830d0f0647a48e385a511ba1f743c186990ea20d6c81582dd0b8a0b7c0dd84a1148d271695b892093670f8c78049918932127427283c08fa7187c3d283fb01ca16e42b187d290a306a48364035806a06fa398c55f0bde4aea0dfd2b7130100d695b873112d64b043ef87dd0f063bd495b850d006a240423585f9256e1ce433a8a3d10a2264432d81b50d92170c10a856d24f2271201ac3350a1a467439c8675082e26cc33589f7056a17e401a8851132206fc3648501041e097c8878733010600ac03780fd14970f0424e49f7a56e24024d9c4170a1a4adc39c89b30cba471c2c88901056a17e44c886430a0211cc2ee92189367105c77a92b70e7219d44c989f70bf221442af865b0bde06d495f856d24f226ca398d2b70cea292c46a835d0e61292e5258213256e0dec16292c10fb61d7c85e833d11864b0e0ac8eaa94974adc96087df0fb61d7c85e8df31496231a960d2b706f619d472e86131be6255a95fc21525764af61ff86c8a5771adc30a82150f1d4a7633486bca513196c1628317036e42641ac92890ec1491e32e91c69cc71f6c3af90bd0fba1e0c3aa875106f619d416283170cba0d6c94e82df06160c348158e6305b9406e80d9246a16317bc2838213217a0d7404c90b10ec6171c3bd8422a5730dec842508fa11e42e41da84c9092942e632d90b8a53b0dec33a82c5062e19741ad86990f06172a2a4c5eb257215242e6929ca57315240bf8422a56f1ce4759c5151d654ad61fa849ca5670fcc24a526d823201da8edc3b5093940a632d85ef0ad9292e309926d0abe)) (q (ReplayFast.packedGroup 6 0xa641c8834d0e6a29ac50e8a2d0eaf19fc30883790ead1cd639a815511be19342e986bb102a0fe44398ed69067237c39a815500ce19542e9864d139e082441983292496179c3d282bb07f220d403b48338caa237c2f08391069a19342e986bb149e20ca4e7c64d0ba6237c35d80670bb2190c4e949b58c9a174c46f86bb1369237e0338b8b13ce237c1c5839700ce3b744e78b3525922daa4e9c9b514e1273e2b189d313ae164c4e7473580ce194432686a90e6a408251fca6d1442073c4ed48df8bb217841cb838b051d1cd632a80671dba17842e985d90c860e441a680eb056a0ae43268eb50f4a19443548563241e126c61b873508d22e2c4d188df147e02649638a848e6b279c717804d0e69483e03385d30bb2190c07582b90f4a279c2b185650c9a0fcc53183c10932116471783d50e6940862f38b8a962f2c2c5638a8f20d22b7a502ca051609179e907856312fe179c5354a6787c60f845be4a638aca4082502caf90ae62c32437c86f1715279e2b1856721d521be59a857316ed210e421886f039e20d24dac56314cd269e5c58b6d0ad22c8a42fca63134e2812201c40313cd20ce4ee8a0914660a8c58b47358ac60124421886f106a43dc0e7885f165a2b442538b2a80cf019c6c185630ace08340ef85d90bc2174c32683310e6a0e441c58f4b05221aec06f83fb21063e0a39ac5630ace08340ef85d90bc20a3c156873480cf360c3538563136a0ca4198907d07f63e0c918806725962daa033c9cf1066019c59152cb8ac60fec7c18641259309ac5a252318ac6159c10681df166926d66c185e10ba60ca41c8838b20fa096c4da8d83065241f419886a70ac6159c10681df24622cd459183fb039e3e0c4e7883300cd48c650c8d830bc2174c1948391071641f44f1825b164606dc4cb49b58ac6297c4ff92311349019e4da8835036e436c033898ca58f28cc1ae88f08f371cc43cd909894830ff45204f2b9e564b160bc81671565360e10692189483082c78b49a38ac6360c4d14a3f8ac6290451f52c38ace48da960c7e504b53b762ec85d31db94afe2f085d3056a096a95ec06f08d202a295dca7b15f608bc57b52b9838a0bb412f52b784da2be2950cae715d208bc53c4f2b9e562ad294cc1fd1cf14a4e037806d1e2d4a3659b928d162930de3268493086230da946c22f150549fe0f881f5162507762b1856703b949ee3ba83c683bb0ae415681dca4f317642e98642a4ef194432686aca4db10bc1e04a458ac6159425a83d6948329045224d83935616544d24b0396062bda533cd8314cd2c5e93689ad06b22c5a936ca67036e26b233ec56324d915de33e8576a4db27e42c989fea4b32c8c5a2822f152549365918b5505b22b2a91cc2011cf116de037806d0b6d483e2b1920f0b3e164c536520f8ac6483c53242478ace091c91bc2030389269e0db89a6a46306dc59150678016419a912c6ad07fa3ae2468c10111a1488e1fe85b6a4430fe423e521987f63c5a503c5131d5610242fb843708de4662477ca0713f216544ff48df91de237c2ca88e6a3ff175c2ee8642a3bf034c09b81790325471e8e38cc102ea2f228e3c16b03022ef276dcedb18b606045d34edb82fa471a2bcc4c3098a147c1e185789d7b0fe476d45799d7a39ac2bc51c7830e2f228c5ca93159605e4587517d89ba1aa28bac5af0b6201da87fc163004247fa7c0c40f1f014316313840508a542ee345909a8c8b100432248dd8c262372858c6210d1248da853c5a70b11384e01c8e129c930d9c724509b80920134263508f9e62250a844c2a304b942167348ff8a0db3bf42ed86daa05f02a405785f9228540a617390d0a03701348c54ff192660dfc4874feb828e3fea7f1c37122793f461b3913c9f233be426b4b318ace078c59842738c2209ca7c0c62708a53dd61f683d69ca719f47294e75a472140a2e6c66b0a661a2c73a924c8b8319dc36644258cfe1732210c4250b82108278bc5630b713c561bd90d884e70de419e81cf1e2a09ca787c20d06653c2e10381c49d430b341128354963306dc58c4e538c1e394a73fc61b23bd398e2fe90b49caf0dcc9464e518cd600e401b82fc9b7b36f42dc4e4f8c4248fa719c5051b9937961a58de49c3317e47f546718ce2431270bc363071137a63a18e569b77359c2b48d188dd316543744a258a46289211ac23901aa08d2534c37f10f522de01a88b694c300d449a49bf92923f3c48849b993720dec4df4a5d8b1e16e2526c59312f129262c987cc948f03ac23c441f8b26107a521c13722f928f630f8cfa8c7b18f42f249f78c3642924eac6290dad2746488829b1201273672a8e5c9393139c4e3c6630d5927161f783d6931f11242f2495b856a4962475c3fb22e9239629186791d4d237633786c48e6b0fec7c1471589ba130a13ac1fd035e09d40ed40118e2a1cd400848c780f602ca461c24d239122ce09481250d0e41ea417c3f50076011c06e8ed88fc3052c71347d3859e0d523d6c7ad1e611f1e056920b044e0d4a3cfc01f00d6046a3cbc3b5021212723b3c61f042e0a9c93b82908e9303bc88a47398562385a00ec1792441005e00e80168a4f19e429345798cee15e2398c5f11fe11b7e2fa8fec8d9306b487f46978cb63e4234ac2a3131d19a603685bc8c5f17c47f881b70f3d180e2fb86428bcf165453145cd858a) (ReplayFast.packedGroup 6 0x275a536c563087215f43288565160a10ec58583f314c628741e08a7b082e00b406691930dea1c2477c8a6d09162c1c1f0909d159e131425391d5026a23240f284d30b3a1a4478b8b0c94db177c3268ab5093240f4567913b0a0129ae37b809a94cb00045b6856507e60f0420b86fd14c928a62ad8a288e9304bc3a44a65943a2a4a514ca290345297e2d98f830d59295e2b186411d7128fe5bc84a715b928b62b2864d07820fd424c400180022db45318eba945300ec2b2807300e201840358153078206ec32683bf0932052c00a811a943b15941f9926c800300042ef84fb14c62db22c3c587143a128c2528ad8943b2dbc2558ada943305147fd400180022db42b2864d07e6298c1e08499085e280455a8b09030e29ea500c54f0f1703a425ec153034512e627a849888b703840d1400196da286400040b78bbe13ea000c48f091600fc2b1856507e60f0420b842f000215f405b8b7b17022a3c5858b73005a01ec066818b02960f845af8e27228a0bd45a98b1f028207c426a86f5013e0e6c59f40b7882e00fc328845b13ae02dc5838a7b16122c1424f84c5005a01ec066818b07c2014457f82f5228a2bdc57e81f10282135402e86f50ef2027c2698afb0d2612e4586445b8aa62c3a05bc03f0ace275c5838a7b16122c1403d80cd03160f8457f914515fa050405b8071028604640e38acf15ee49dc25390431e2e1e2c8ca8b0c816f275c8a28afd02820f840168e271ff60bd45678af7094e07c482184d50f161bd4269809f0d221a4c57d9181161900062b283f3078210bc247848b0872115c22d8459143a110c5148a1b0ca219345838a7b16122c14016807b019a062c57f914515fa00040a184bd159e2c3435784a70d262802000d14515fa05041f0803f0ac6159c7138ffb05ea2b3c57b84a703e2135400086ff060e02dc57c826503c528a607e86511fae131250ecb0b1437052c0d14a1996da123c5c2851f0bbe3b12508c65113ff012402684c493f309bc14f49e3829e0fe427849d782963c724e9c56314ad26d62e989b4917b158c45e49cf8652389a4e1c431092526d632686b8935714fc0c081310329179e02385e6934b158c2b28f7493473f04874497583fa09f473c48ef8ace3c2c1b7907c917707dc8ae486d80f6026a42fc2811f1d20f610686a724311e9602181ed0dcd077632a864d048e0bec52740fb8bb2174c0ee80fb2472190a07dc0fb0ba61e9441ac201243103ee328864d13ce03ea189c5950b2625fa07dc5970d55019e0338b55126e03ec18185630ace217c07d837700ce0c4c5c585d90bc2158c2cb828f055a20cc2d940fb81f6286403386510c9a20d4355859110da20f46ed837106ce265c4f1879b142120f607d8a22906b03ec2e9864d107a158c07d8a1b143228842ca926901f620d493c9219040e28645918a231bb60dc44cb81b713c520d607d883510db19342e9883d8d76288a41ac38d16d520ce32885630c9a4894355467d8ac6159c0fe81de8bcf00dc2b38565011203f401540fb81f6261a189c0670ca2174c32685910f4a1aac2f340fb81f60dc4189806716a90c4e5b580fb06ce03ec49182c1062e0d5c1c6838f0ace376c0e485d90bc20e2418985910b2e0a4489c8903257619f451488bb0cbe17c40db926702f229f233ec79b12e9165e2b185670402077a189c0670ca2174c32686ab0f4a28c453289ab0bce1e6a07dc83310da20d45ab80670caa19341898ad501f6427417d40fb81f6248a189c0fb00ce2d2c32a85630ace1934020830702662c9c0ef81e3051637fc70081e504022a8c59c82f916c2034441e89f90cfa165c3a640fb80ce2d2c2b1856705a60c4c07d8b2703be078c1458dff1c0201c41008aa3167244645b088ef1c4e2baa477c07f053e22862c9897481f7019c5a582d30ace0c1c56a80fb024a01c40a181c7156d03ee16980671696158c2b3856501f6040455b907d038e2d8403a857316b20f546e583d6906b20d44198655108627747d08873941223c41ad8a328adf28cc2b78a08906b20cc03386550c9a0be441a864d0ba621cc45088ef06ba1aec4d648ef9226193432a85d31f42266c35d92c691cf2b44570857315b1228632685d30d7623c2439c5630c9a019c32a82f91c020bec72885d90bc2174c2b385651bb621cc12f89dd0522020408b802a90e7376c15189dc906b158c70085d90bc2159c0318047106a071415182909087174c88548338ac6159c13281e3166a210c41985630ace073c52f88a110da0d0c1b18365071e27fc47381c9134a06dc5898af715ce09b40b38a9d227229f2436c5630ba619344364843906609942e985630c9a210c0e788731141210e2b1856710bd20ce42185630ace09940f188331669237e2c2805f233122862b18a5f0bc219542b38fa71f5e27fc4d281c9163121ce1c6886d8d7629ba421c56310da073c52f88430ba621cc4d2879b13fe3fb453748738ac6376c537486d8ac6159c132885f83c62cd2421c5630ace09940f18b350ca2193403385910d56179c2e985d90c860ad44d192c304ca19542b18843039e28fc52f886d21e64a241fc88ef1dae046417e48339286073c4e14735a58e2282033c0671716237c4f380670bb217842e98563136a20cc39a86430bce29ac50e8329039e1f94588825b10bd1cd641989b511be0c442f086550ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x401d804712ea234459786eb15b902c65b6809f07ea122c59c8a570002063401d85630a7e1fd40238a2912ea20bc0ee8b21016247444688b8716e60f8c58b40b196da027c1fa848b14ae1fd44ba882f03ba2c842b18a2915f2217c000813716da027c1fa8b3914ae2e2c5498af516ee034c05847f58002217c59c8b6d013e120c2458a2d082e22943f588a30fea29cc54c88a781a62266832900101f11fd65b6809f0906122c5168b390eb20fd452b80010fea217c09b80eb082e00ec0678899009205247a9807701da079408691150e161bdc8c98a9107c62a22452c0010a7e2e22451c85f16da027c1fa8b3914ae03ac000803b0fd644ec44c8a73155a2a9454b83e320d207e40f68aa122da2a7a44cc85f16da027c1fa8483091628b459c8a570eb2105c00080cf1132464c37a8709207a2b8a44cd0fb15222a2453b83e30e9207b433e8a7e90bf2db404f848b159502c61f180b08fb304dc3ec903c8ffb0f8c75647f3850203023ecc70722d11d665b6809f0906122c0008c170eb2230c3ec8ac503062afa3eccb6d013e120c000817d02f62d723accb6d013e120c2458ab30001027e5b68a63013d1bc62b38b25202a2c82357c5e10ba6159c58992b90fc911b66ec8f128377037442f40f982ce45da058c16501e2445204fc0010c9a2ce424c80b101f22c640c0816702fe2bc45ae9145013e02c400080f9031e06443268b6d0932158c016818102ce2de45c18b5115e20fa434981f90bce2aa401f807b239a017475686ff0ef21d648b784d3064610e4169857d00a228fa07cc0b10c9a126400081bb005a034c0c0816702fe2de45788b5d027e179c8a28aa916a200fc04f8b8307d21a4c0fc8ede813f000405881810c9a2db41f9849902ce2bc42f38aa900f605fc5ae914516a2034c2b283c1082e295c2cb8ab7167a2cbc93f8b1d04da08bc07c809e83772ce454940b196da0fcc05886f10ca2158c3268a5f00022db41f985650782174c326846b0d7223542a18b8481631bc42b28b6d07e60f0459c80010ac6159c058806d01d6037c23681df0fb22262058c0010de204fc2b28b6d07e60f0420b864d09322ce432885630ace06ec59380b103be279c0f286af114a1ff43f990f71bda299c87d88a70bce228a3f9c64d0162158c2b381df00e23e2424c40b183761bc43268b6d07e612642b283c11672000432885630fb22a445408899114a0fa402380b114521abc5958e2f065601423eccb2500022ce459386f1027e15945b683f30782105c32684990076158c2b3802d213a43dc6f68a6715f21b9c3ec8eed045602748c9807900fa1fcc734811701fa072495047f38ace018c02381c513f906ee3788b390ac619f40dd8049009a28443fd87f70fe6239c4fd84a70b3222a454441bb8cfa1bc43268b6d07e612642b283c11672000401d8651037622a445292870d5d22a633e80010de204fc2b28b6d07e60f0420b864d09322ce42b1802d01a6427487b8ded14ce2be437387d91dda08ac04e9193258601f44fe85e715e22bcc2a18acc8ffb2d043fe8b3c88db158c075846f08da2d0459e8543119906ee2b381e5164206ec0e348a7805a1f6426a822b045e1bd4227917715cd22965488a8d0ffb150c61d846b11a51fe62b1845908ae23323fac56507e60f042b18045007e1fd43fc8aa5155a164c2be84590ff9228e01684d50fb21bd4115822f2326113c54e48998bc2176414c82910ac62a445468a7314fe150c13688a5114e228c2c9846b11511bc62b28b6d07e60f0420b864d09322ce40008a8b01a62b0c37886fb1132295c59d8aef154e034c2cb8b2d04da231a577cb6d07e6226432684990aca0f0420b8b39151600040698ac31dda1c9402380df15de04b457b8b1b841a3ac2577ce39000122663268b6d07e612642b283c1082e2ce4545800101a62b0c7768b4b005a2df458f8a67203a2cb444c87a4958702748c9807d154e179c5774899951617842e9856315862bdc177910d04c22d6c58d823311312c7e59c8a8b1696299c5be8b6f008a0004069802d0aca2db41f983c1082e193424c803b00962d5c55380df0bce25d45778b3b00fa07dc04e8b1f0dea01445a781ba96af034c01685630ace464c37a81df169f07940ff8af722b92d2e2b28b6d07e60f0420b85630afa28a421c86fd154d2ce650e8b6c95672acc578816515892ace0b5817d15652b362b18aef15ce2b3401881f30082066c24f84a71bda2bb2575caeb02d605a45ae4aeb95e2060c5754b2b94e62a2c5468a771512179c2a184a7016e29e2593c0d701a62a0258fcadb1e021b9c776809d16332a2c2a18a8c94cf299c5b783e916e92b6e09f813115b527f64fe90fb155a2a9c5548a9d14e62a5c55283e9027e150c0f980d3094e066a57cc04500862caa51fca3f16e12bde09f8ad5827a2d3a4fec031005a29f24fdcb7d204a2dd24f9cae107c62b62189c56313e627f4189859f13f502de07984a08003000405b8b0e95a308347174ab785ea41f2536c3651f4129962ad878a9453111c2be49fd8ac627f44f949d393a625a205bcb6d016e2abc1f98a630c9a12642b283c10bce3aaa05bc0e914c628a2000cb6d0002299405b8a6c954707a4118826d215902de5b685df0c9a298c05b8499140213ea19cc12f067129c688c87ec853f01ec14f40b796da298c05b8a6f8aa6) (ReplayFast.packedGroup 6 0x3e8c1ec47eb8262296a3d2cef303251d6624686568e9308fc7d447098a6a3da237ec64b0a1a14b42df90a48deb14342ae42818bbe0a0437a85530ab213ea37ac281019612f4326828100020ed44eb849a8de7054c2abc55703451bae22180b08d5f00041da864d093500e632880390989120e2ec85d322ea190a140c005161d074600083b50c9a12520cec4a5016d00e61f690f6800b015c065800101a6033c002819d14e602844ba8a9114fe074454483ad0ae60a0453b86af14f203cc01c84830792418c87e448383a22a2400083b50bbe12ac2538a8f1516112c2a783f9090e448201cc19d01a60a0453b8057019e29cc002897514fe028454881d1151215cc01c8001075a011c06586550ac6193453a8483094e2a2c1fc8ed903ba2a0c17e8a7d05b20c1c4f046af8002074454483ad0bce474453a8a8f0956120e8c287b28503034c0ce800501422a440678a7312ea29fc0e88a890ae600e402388d1050100e6000856300721bcc4324281833a034c00280cf14e625d453f80a1152207445448573008e000432885e10caa158c53c8483006e050c3758a8506a6250c19b8a87050230fc8ac84bf1d7a080c35746f38ad229f2375c19d01a600140678a7312ea29fc0508a9103a22a242b98001048e29f42b4856312dd120e069819d000a033c539897514fe028454881d1151215cc06580010ac6120c12386af94fa15a44b7448394f229d40b285e10caa193454283530906007c7c281dd05f2446443c44838fe62a1c19b887c833b033c0ce8aae83a3111c058419d833a470c2ef91d109f5067604085df22221402058c5630aca469a050c3fb14ad027e1d683c6813b074408f400581ae2d12000cb6d0002001404e8a1d164d02760ce800116da027c24584831672305c51680b110be001420b853f013a1bac54988a701420fd60f281f703f207cc3578b36813b2ce442f8b6d013e120c2458a2d082e000404e88a7151e1fac544409d80022db404f848b09062ce460b809d0e2628b442f84170ac622641fa80ef207a1c2c87e86f7093e464c6f68a8887eb2db404f83f50de62dcc5228ade8de71fac56c913b15d91bae00080b10a7e2db404f848b09062ce460b809d145a217c09b802f082e011437383e31526229c050c0a10dea1c2481e8b8915c644ec57a40a180022db404f8483091628b420b885f01622a4c453853f182e00142b39193014208ac3758f0b24b11bae5798aad23a22e1a0cecb6d013e120c5c2409d96da027c42f80010e0e4194241848b145a105c04e903d143a02c45b6809f090600045468a7914ee14fc89d8a8e8163000442f8137005e00145b6809f0906122c5168417143a2c9c60b80b10dd606743928727013a2a0445d8a88833b00045b6809f0916120c50e8c17000a2c9c42f813703391bae0588b6d013e120c2458a2d0ac615f46f6845908ae13744e940b180022db404f848b0906287460b8005164e217c09b80b10dd645a40008b6d013e122c2418c17000a2c9c42f8137145a105c383809d02222a0c16982d920fa29f2375c00116da027c2458483143a305c0028b2710be04dc5168417152202748b440b1813e20f45c5409d9dda1c1c833809c800b2db404f848b07ea00ec0758a57000a2b243758ac1016207e40f68abd22da2ae2375cb3916da027c245800514ea120c5168759082e158c2be8a2908721bf454a40b1800200145b6809f09161bac55e813d167229d4069802d07ea295c56480b10eb201144d946eb80022ce45b6809f0916001453a80d3005a0fd42418a2d14ae2b240758759082e00ec4178ed9152a012401e804d23262ac456086f50262412a002c0b116da027c1fa8483091628b459c8a57000219542b1864d000a034c0678a9114e628a44ba882f151229fc0ee82fd150615cc53e82d913da11ac2738312800b1d640028001026e02c4379400581622db404f8483091628b459c87590ac61fd43a4800515121fe42be40058fea1d243d28001026e1bac5b6809f07ea120c2458a2d14ae1d6420b803b114e464c04e8079000a002c88a889922ce228c0248a451cd2040457648a38ac627cc5148a969133027c5b68563114628a444c8aec91472a943f58aaa9133158c51491d116e51fd63758b6d013e0fd4241848b145a2ce452b8759082e000401d8a91114e464c5798aad008e47444688b8722ce2b823a4c045000204dc0178b6d013e120c2458a2d167203ac3ac841707ea00ec1f187a50e921b9c88a87070016044404e82d314ee293c0248a7d1db2471454147a596da027c59c80eb07ea00ec0fc81f303da1e94541916d14fd1e965b6809f07ea120c2458a2d14ae1d6420b80012326028411592c3164225d454e46eb96da027c1fa8483091628b459c8a570eb2105c0008ac5151a2e0c3d2813701a62dc402283e30dd6464c04e80a11552002c1158975222a4b0c59046eb96da027c241848b1672000454680d3158a04dc05887590de502c659c8b6d013e120c2458a2d082e000442f80b1151a034c3d28b710dd6226457847a596da027c2418b39151a122c5168759082e158c2be8a2908721bf455446eb80022db404f8483167202c454680d307ea122c5168a571706217c09b802f0eb2105c1f186eb1552464c37a8eed22ba1e940fc8b2f13ce2d42375cb6d013e120c1fa8b3914ae02c45c18a8d10be)) (q (ReplayFast.packedGroup 6 0x92e0d4827f00960fdc227824b164a425276cc0ef21f9391e83d90c69aa324c418b897e986f01c4942498b804a007c11442d180420b424c4c9891315266e0d881de87832f4461b837106ce198428a8be3078246746a88a4b0d62266c24a4a4b89da13ac7138a4a9aa3387c34f84989973246449f88f90f36258a64bccb90612354241ec83d192d2fae03a847e8783391c2e9851517a230dc1b883670cc23cdc6928beb13363cd41e04beb892a1274276915297c7145472385d50a012f36012811a942719ec33b86791425266e61b8bd1213e0d9c28a919c9317262c4cd4ba397462f8c16c8bcc81bb036c06e83a685a3007c1684bcb8096080403b474f890e42820d6c1ad0391118e16183590e9d1176231845d00ed289e2ea85d1008e01342294237853608da50bc5d70ba20a441c882968ea728b43a98dc2941708cc2b4c56911f5272e20189de932b01bc03a82bc8e2b1a1c38a498d97d608b46b74915922a0dfc482498b93160dfc4ca4989931226324dec033006200b45e549b7936e289c50b8379139526de4db89bd06fe282a4dbc37d06f626da76bc37b1225254e87381cb05520a3a185c67b061520e641c85250a46254a692c02700520b424cbc2891ea217924c6c99706f226324c4c37d06f626224f6c35b13d931ae6928d7305b231aa20ac413082a00aa765c2c903892d462ad81a1033e11c45a84ec588e611c455086b10c820e9a760c657092a0ed40004ebd9f8e3c5275cc5930e611a6630892448ceb0c5c33a86989d6f076c0ff82010d5539e61b38eb29cef01cc7da4e73840e083417e42a5817a0a9495349b1a56a1262201c40306f60dfc4d841d3842e074a3f5c0d302ce1faa738c209040a0962737c2f90592076a121c0ef206d02ce0728243013b450c8c7401181e60572005c1e900221bfc059800b001a0272735c0cd245e231a734d1c31b9d396e1be90049ca70e84728c20305f138a61108381052538961f684472365170630685c09c470d9c28d4e078cce126a700c3fb08fd16062c08e009bff0a6c9094407880e0eca6fbc3831e5d2fce5f98bd50ae62fe26fac66309ce1a0c3564def97622fdc2538bf49bb3020c0b14dab87e611e26a9c0e305792c661bf8b189a8f0cc4197846698771a9c1d44c378cc2145435e4c3182660c1408f91231c49120e183900c806f00dc2414c21806e3af2468c03711a1306601b91748b9b00dc2e64c17806e42125c3c03720352e0601b920c96fb00dc87f45a5806e16925bdc0371ce12de601b9282879f00dc1e74467806e119a5b9c03724052db601b920096d700dc8fc4b61806e3b8a5afc03723712d7601b91ae96b700dc76c4b57806e37d25a8c03721b52d3e01b8f6c969700dc7604b41806e3d1259ec0371ead2cee01b8f52967300dc75b4b31806e3baa277c03709dd2cb601b8ed6965700dc73b440d806e1032593c0371ce52c9601b8e6e964300dc7344b1f806e38a2015c037005501de01b80769633073c58c4231846238b2506cbef045e34a24dcc9b906fe0df45064b1da3b6000258cce531cd6149a3dfc55f0cbe0b043df4b17806e0fe4765411f8266047a3bbc1530eed1fae07987ea9357034c4d547678bf21d9a558c08f15612c4e0a281a295ef158c598442586f21092085c12f02152ab60788aac8823037c83b409f87be027a05fc411017d217e13e885e95e714d47c048c7819a231a578c66b1f650be633582f885ff19ac17f42fb8cd60bea577c53321752bb615a836523ed1a5e335869695cf46fc71146058c0a396a56cc66b2409056e35a815a8c5f197c3174acd8cba4062256c3fb09592b26019914e958b00dc1fe820b1dd5042e077810a958719ac1804ac18492472255fc12f01de12ac00791068d830d9c3604abd89ba19ca55cc06100be068a559c64b09892ac601b822523592ab60b7903685fb19ac17e4aa9827e05ac2a18194954f051c0928129097641ea2d4c5a91e412a8601b8df681173d4406380c308fa11dc045861f236123ae01b88ea8eef3a3427843c797ca2ffc3498bf6801f1c043bb80b5001e0f1a54fc13905b20c7a54ec3ad07be0eea54cd1872222125a0cdc1350a7a066a54bc6871e192a562ba877d087919ce331849881f3034c07c44818bd219cc26684808c1319cc26690b8833318243c6877f03312a3604487d4951709bc1368d46950f308460c826b18612a06343866322f929f61518fe9051a39048e04a7785820c5c5164a7398de05e45f74a6787ca0ee2051c5ff043a028c12e4a63826a048205fc223017e024a52fc0371df5296e2fe825904be06ac0e34a57806e03ac6fa8ed90d551b8e1828f12846f08441ae82370dc60cf2522cc411b4e09c46a9474fa13206dc6f7874e947f357c5ee82331a3109ce10a8272945b197c7f24a1d839e394a4fec5f50c36190a4fdc7df0f1a18ca4f9c16d199127b6161902a93c3186485349b38c0e18c24bac6850b4e1aa240ac16702ca2e9a01bc0371029239e2868500919b143424b48bb836e2f3a454c52511b900ee28f8f68806f00dc01d86671151228e45184369153145424e48a78c96126a452c64b0939228e202847c91332e7c62b8167189921962908daa8a6f0e1429b485f81ba495a417c0df105d06fe1f581be907b08bc646482f87da111c23c47f9805a00fc88147f59c863fa40ed47f39c0e) (ReplayFast.packedGroup 6 0x2e4262cc17f02f62e9a62bc55508e9313662c816702ca2e725fcc2e71ed2139c1738e0918990d162df8f7085e70b9c9088f7085cf18b417982e7068a14b44f1434589ce13ac1a242e785e60b9c2a789e285cf14d4179848718ae122c273862d09d612243418c4917f229bc0a782e70751315e62b8d30a1430bc486b4bf9829e2fe284ac6cf0cad31e64b78c7917fd0bce296853505e531e60bc8c7885e70bcc14a862d24410bce29682f2a10b060c6374cd1831233fa179c62d07f20bcc1a2c53520ad0bce1fc868319a218b433182f3212a3b3429a85b708f90bce3318cd10d0618b484a86830cc61aac19483c105e633441fc862d0dae14d427a84f90bb211f432b83451ab90bce1fc8cd10c5a0bcc84285350911421635386630d0618b484290958da60e0c27a8535163a127423a842d2455421650083a685e7198c1fc868319a218b43558329065e42141c8838b07062d0412c903f05e63cda842c6d70a6a17442ee85d90cae1224364825ca0ef0d246ec4fc9a0ee0e8a645c17917b9002e6798c131f92322c0058ce8859b0b34015507791860e9a839c6830cc60e4c3554fc999f2322c1838ce89d8b3f247628c7702d6314a834c1af03b5419e0b2817b19a541762ff82450bc9412e0978139194533467558cd0967b193432a8b3c95374adc54d4bdb970a2c3c0b58af4971f035c5c747599d8a2f6c3ac5025845a21d27e4cec502ca05f466c4ec59d8a3302628c16d02de2fba5ddcc51030a2eea795c5ff04bd34460bc8bbc83a7074c37c825c863f344462f8d4b1a7e325416c831e9d970c241838d7c9b7732cc64a83031945365e19482f89ac314d423a4c5789ce14d46264bb7976e3c5467f47599b3205a466c42e7a2a60b9c3ac448d891a315a6abc06500c213c2668ccd11a6318b41fc854f1a4339dc2784d1d8cd60bbc3554d13849a4852683cdbb1ae133b61fc847e8f873b6c3e14cd1a522139c626c62d08e92ece5f48cf28f871f0c6844a8b8b5a01da543ca8b150e2ecc6b04be998c205946644bdb82fa060c0b58c4c97b3167c4454bbf8236454c00f8e0518912ee65dc8bbf03062f6a5dfcbbf031633c25dccd5b19da06045ec4b0182662c025dbcbb9176e2fa40b38cd0977305a40c18bb899fb29e444c4345868a0dd2636c58f23c606c47074c4f91ea0a6c4834c498ba6177c21b4b2598920bea1decb25077a345a624cecb05ed2f6e0bf8bda976709c46984b218caa2c825d0cb5f05f52c06183800a95af2b5c5804b9b80822e6a55fc2c905f925c64b88d211a2607cc6ab47c38f86313c0b38ba09133055419947bd8f7a226455f8bb3189131665da81791895283e1ad8a0e94f301d482e4a759e5629ec9628a7502ca29e25dbc18102d62eda62bc75905d64092622cded11492ee60bf8bb896132c2457f817715c92a2e5458a8684c3174c2f0826097f334748a94bed847e09442f24bc78ba6178412f4bc58032058a5e1cbc3178a2fb40c18bf8978b05fc0c08d9697872f1c67e818b1a0d2e7e2ea8fc89733174492e401d973e2f0c00e8b99031631625cfcb9f02fe05ec0c18ba0973f31b40be8181173d00760c4801d17892f0e5e1801d18ad23a631688e8949b311452648e9a20a23a21f7c3ef07b140960a78f789ae706ac0e44d39993635cc1848d3884ab09548c847378baa1cda68bc3b30055310e0e390392095301e0ff899a973701146034a4da04a310c0998c5492e3348468b4031805e00c40168b9a92df29344b8859b12dd2c763268b1c949b167c5264b21820e2c8278cc5651e31324e0208c92988b04dc6224ce183de07d46704d2183ee07bc0fa90431a41345e8218d16835b06b40e4904b8ace195a821c3011a5d345e0f881f91a2d40360f882d92019324e0228043192540de02581fd00ed37a63058de89ff73fec6645025827204dc0978c82a0432d1432b4c0d8406082417b4b91972230340668bbe9cd704c47354c45827a04c4622501d808e036403b4b9181a6033c5c8501b94261b324e6c6070b92284c4e648a3914611fa80cc1f5201b04e48398322a00b10bc84f43eb809a0fac03b5001826e064a603c03f180d2e3e06880d5171d3fb67cd849c9fcb31e47c48cba9faf159c32a81c505f91ff602287fc9e43037c7904fc780fe057252ac3e914a93ed6072847e9f67300c61c83f9093530c60798c309f2704dc0b28e3d20c93e26278849f1f031ecc7b6d00b20793d5e0a484f09ca700cc7c94d3d894e216269ac3251ca534761758758815709240554d159a2a35540f78d1c9a2b07c40fa8d149a5f34d469781f703d234f2697cd351a5e07b46ab4d3583d607e40fa8d349a370b5c16d8d1a9ea7414454e46e383fa076a18fc12f060a1b8c891831e9e8b222c04c88fe8f7b22640bf87bc997f1a342624abf82de05cc5cc4899997e2262005c26d001528fe21d8abe941b07c40fa8d18845b28fc1168a0c93e727cc5ee43bd877a00aa790c3f308fd275679089d5111e0dec43d49d59e423d141bb865313a93d1643b837910f53c86163887c9e2b34240c58bc89d8b34240b88c5a89df3b14238847309de2a8415c83a69e1b1574785c15101d223aa77dc66b249d3bce28a8dcc9d87178c7614c21808e3082775c13301de0b5c0874ee387e6416a45fc02f117d3b7e07283f322f11e2609f878884ff03ac32083fb08f1))) (q (q (ReplayFast.packedGroup 6 0x96413188b888ab005422a908502f603f470f87af029a46941928a0f07e635747174a0f8722376412c417b97f234240bd8c7691430ca470f867288ab02cc22a83a50546445c39ad08b1b4511564ef8db70cd2008c1c490531cee3b948d242b7a16e09ee33390870929005600a8e79004642dc3338ee5092909de43b8a69111d00561d180151ee602cc4ef83a9053203ac6db8e150a3e19a429c8a0f07020aa413b827b0c02115421a86b10b1a0adc8428bc50e6a22845e14a0f81d6277c47682bd0712382410181fd02c2057c1a58b4b036600ac216840693bf10242078474802b00541d149af9446283c4ef837d135d277e50789de8cd3112429c40158cd217fc6db83a90a72112457380eb055e115408080fd02ae00525f5c0e50e652286450897c8cd302cc73b83a91dc64692037c06f0cd125de7f28982856f25dc4bf82b71a9a150c7bb4bc5978a31125b6cb6d01ae033c60f4b6d99de0344607480f805a2fcc4074ad19cee4a7c5f5833291db265482d48b9a4e21a3a059c8ed117202cc595815f241636dc29c861d08be11947ff8443218e007456883a316da18fc1d44ed384420e0476950c7a4c62232059c5f9056a3a240594dd78cca194c6eb504987e60fb41d94fff88ca117c5508b9f0d613ede0ec8290973f19041d448b9917223b67b484590a7122e682488b9055a36dc5cf86390c7e13e48df90df0452009493248b9973e3edc6db48b7917222dc4764fb79f6e19ac24a849907e6046429c84651ffe0ea27dbc53908be008c1d48e1f1f6d43161488388a1773ba44a450b98bae0a42824d0b90bf20ad4059c53909f6176c0599048a17317e430e8b9f0046499407e8497215b116477248ad915a4a8c4e04a6194c226122dbc5b71c01421e8ce8ee4a10b42146cc4db7a10e36da853c66309290cae196832a95a33df47178ad11f5a07fc94a868e88d311bc2348076899f01cc2674db79a1236c42a08db6973f288427e40b381662e7a845cda10a863402844c0fd24c9421e8438d0b0a8636ca843c53d0a7e3412842cd950a8633fa777c0df0b413a062fc8e8094c329844a44a3393ba3bbc5194fff864a01da478c24510d2109c2f248b7916e23c23cbc03512590b863ee87510fbe3bd40db8dc30f2e0b826e3d0991b8e3ffa045c0df011536a61f183e71b513fd630f92749fe718742294daf80020f9c1ef8b7491df0bf447786aa8d973b2436542b79b5e421c6a742b185620adc03b4fe5928a0df4486432b865601da14fc26f053d3e766e38e5a997700847ce44638be2118a141c30518d109de13b82830bc92d3665d8d0d169a337279fced706fe242263cc5630c5a23a49344c739e7e09ac1378c1c93e731c45f8816d19a9136e4f98c60832f31e426e862d18e616cc26d862d032e315a76cc0df19d90f261d683df0791322e6458c60836306c475b4e998eea0f2263cc4df1e3a136c26e83f9090e18b46018c7308ea14547fa896f1a1a31e44464e7d9db2337e388872323bd31ce28984da86c30d844c2400f8f66003c38b4bf598e605e45fa41218e461c943888eed22aa04825ecc0f321f9136e26d84dd0ac618b44b7926889b718b426e8e7d09b51e868a280fd0f420e9a26dce9917b2136c31680e520ae3ed421984050892337a5eccbd909623a663168e9897b32f6426f8f1c988314fc4424bd98c5a3a6426e84af091a293426f84db17b12d365a68c4097b3221c5ec8fe49cfb16cc7f9904d040239f283bc88b111e21f401a887a9f87033c0ca4edb9f863b6a76bc3791dad39a67348dca9bff17b46ff4a9f83e22a7a7eec12f1fb92bbe0a5845a8b9b2bbc2e648d1808e23420cdc0410335295e1fc8a56952b085c844460f8c1e2a52661cbbd045e330a82ec343074d337e8a18cdea0874a7c8cc4e999b9e3a6423a4fe78bf617927f0c0e908f93d366b28c99060a35624b8d04312e1002e6798c1301a2002a008c07f002133ae9168f4d09fd33867368df32341337e82e8e0494632f740c38c60944314e42078500914b45441d788a48f6f1edc2b649db99c2337c0f88cea937326e44ed8a3106f228824edc9b913b53f7e323911322c244e42028fe69cab397c4d9ce5513650a3e2e885d7051d3c9609b810c9727033c0698b929db71be40f182c905f138261a483889b9b080c5be4d31a3920072690c43322863812688c9091dae241a20ac4150a0133467558474988b181c5098633a11618ca5e2c5e90bda23ea5c8c35d12012df659281ca948f00840d787d08fe7378c7d483508fab037c7c742f3a38e34245fd816719b10b9e17382f3090e053c27e80fd1c4e3f7c242cbc516f90d1619483a885e70bcc523862d068a10c45c8434585ce3e8c1fc8345188a1fca1a2c3f905ce291c0728fa31ece444c2428627068912161fc82e7148e03943168479084e13ea1a2d0c50faa02a2179c2e7148e1a0c7b885d91fc20d141798485207e41dc32b434585ce0d125fccbf9210a316a5fcc17d19a117f62fe8e44948f291c1738f68949b3b6c9214a479f8a2fe4523862d17223732523c62d148e2fe43168b911a220b9c7d18f670c5a34841fc84791ec601b406581e11f4a223400e838b149a3b6c920800a9a430b9c2df4d1197f245322dfc5bf0db5291e1fc8a46932f265c0464a7394e633fa5c8c3f90aaa348240acf25102a34446294b8f971e) (ReplayFast.packedGroup 6 0x253e7a2894e9a7323dc48188f5006a23fa696c2592516097a693c0e125012ba6232845901512aee55d8afb02ca2ba25efccf521cd28ce5198bde85130a241c44b8792de25fc4988983006a25124f6cf7d003e2e1a48ec983121a24744f6894499f3354448e4b87a53e02a2263c4c7170e130a54bd129037e2a5a4c4cc75131227ca5d4cbd124e62ea267bc1f103f234b2678c3091a7d2ef65de929b19812ef60b4817f1779336667c8ccf02ce2f9266bc0d51c5931a66c38c69030e2f9263bc7e118a7363c66c8ba7831606245d3417799ae31dc0bb818918a533a610d8fa899b32fbc0c38c6e99af334c63781711b3132968e18a72937726ec69c8ca5060e3502189d269249a0c4a62cd06702de3302539ca7318b22f240c28c5a991305a46294c5f998e317c0b68bd698ef31dc66c816f1b3130f60298c8895372a6c57d4bcd83c2078c0388bcc82fb3184679817d1ad91c0e609870319d12fee321861d08ed0a7e6b68c3d17f60a7c6d14c9198e6359469b82711849312e27a8a4c988b3b2c6a54c0582ce3dda5ddc58918e92ea62fa86430c3a168423b83f31c0d2e3603a847693f32eec0ed4097971a025c11789f918092e365c68c45175126be2a38d6483a717e44d781d3177716a40f14bb5996e353c6c38d6d160230f25d2cc7f02ce2ec25ceccd702ce2fda523cbd117cd26de07189b6946728cc0b98185189528ce5ce816f176927765dd816f02e62e924ddcd39060a0c0c64849b78e92485a4d7c1af247526360ff87f48c4726ec4ee409d81ca02722b4cd9b1a4e36244c685688a8f26dc3118546880726e420189ae93830a3495791388faf1abc8a14403862e100a3c9c14d1e1d19a67cb86f9148d1156334818f08a9095683e82548c471e4c3eb8ee70c4628cc36389c099cf091412b85e4820f0b3c0834c678c96130a0bacc6719ce05d40b88b9c99cf2ed40c38c4a9913085c6c9825c896712cc32b4c119822339c6448cf7160233c2666c0df1999364e7f48e41051919a609f8668939701cc08d498993962622666c4471b25272e1ae835f139530560dc8c14951733342d58a8a9a87409c57f4d1b80c601841994c659a4241341994c5d9a36317416a8c64995706a45234bf9851a03848bd8fa917f130b66168d43195536ce7489232984f011401f8c269b270fb423e4cad9b26129c656474981c61d242144d5b98d2333c0b68be498eb334c6288c6e9413450c54c4239836e17c411c49e59b6236cc63a8bf709ea05b466b4675899a19d2170c65f05c11b2e1be86cb06350fbe1f78a08937726ec4e04999a0222f9c7624589933216244f2499986be0d6c4cc4ca9894612ac65447b78bd21eda6a1cd5b1602350a5f3c0ad0f3e02ba5d6c59b1bfd282676883da93d70d9493049e9975a2f9a4d6ca0906be26b24cec9e906be26724cfc9eb06be267a149c62505253b9667f8bef02ce334a10fc21f1f6d363e5fd8d99030a31da4c9cbf11b46061c63846239dd228ca2c4c35b06ba264a1e5c623079616ac2c441d58d0a16b40ea914883af075c2d68ccc93b30dbc59c8344937726ec01a89d89b1b09741ba4ca79b1e36342528ca68f770d6c3dd4dffa46a1e446ff4ee38c46333273cc6530d59343e1bf81b71a1d39866ca8caf094a36720ccc5eb0331183e1e2860e9af7198c3544c4da0b646ec1d34b53989a2d4a699d1bf249123c62fc88f097832f4468942b188ca18745e082b121064a3a65eca5915fd32c66378cff02ca334a62ac01d05e52fe60108e4305251eee1be8f9d0f752c2e79e8cf2931f2fbc4c78d98958f2c2c5638179151d0ac65e082b108b248525e0c459221d2d4e62a8bc102da32f20bdcbf902f6366259fccd319fe419c0b58c6f090e366257bc4ed09d62d3a56fcd7b1a6632c2043cf690e6602a4043850295572d4c5558b3f15be2c0457b4cb597e2359406a8cb49a670c1c6a44b0181a22c02137c26f04e234ca05dce4301750b7628a82dc9b0b19ac17d86530d55332e75591ba996b35946598c351afa2c046a5440d881a345a631c5db0a012f7e5ef8c6302da332a24ecded0939176e2ea85db0812485a551c07b15451fae65a8d0519ae36846c283050fd538ae0f581f51a6d353611380929a4301cc035847c9a1300041da8c4899eb085c4aa423183ea08c20d5c1ab246d33be7f985a71eb1339603e807f1729336e7a8863f0c7246a2641ccc10a82336a622c07f13f1307e511892087ef0fdc5e54c0f81d619047004bf38d461a7432b4b6d8022433c80f47eb996a1fac5fb4b4ba1be11d2534c305023d288e48083591291283e0e8801493df086c4ad46c987020a8c7d0839f0d92096215bc49901fa121200ac0151cf20ada34bc59f0d2d0ade15b801493433bdc80f4015802a25aa4c7c18119fd235661b839e917310b44c748a1934223541af89ee8cd304d4334475d84aa1cd60728d21092519a60a08c8288ab2db46778c0f19ea321c5808ce486930c9c03b40b3856a17e43ae825f1ce208640e3401d9d56494200ac0150166277c2804015803a0f0400a80b3216e4a74568401d803a3dcc446908504c73c540bf818317f5007605989df002a11546db86691cc239dc5f58263003a1ebc8d28ee304b1098e00a88a108aa057c0b080b313be00546db8fd90a7219a413b84431cc238ac39a8beb15a20e441a48e71182e)) (q (ReplayFast.packedGroup 6 0x23c48f98bba91e3002415a82ad048a0e6c189839513111fd629a8fe0862700243fa91c9048a0ad412484f9073a3a3418981d317d91fd627a84bb801209141cd8c52848b091425d85db996231646448c5a8977091412ac4f502f50916004824506ea2f040424245849a02166258814801300240428d27048a387c75589ec848b02140048255253e091412bceab015d09160048257010a14d44398255048a09043ac4257801221cc12a8085048a0e943ac838909e6300c10b85f9258247b2122c255010a095c12285db1d890916042825706e60024439929f1a36095425d84f308621fd4122487380e601d419947f587f240cc5fd479f938600722edc0e5086208a467684490d5e282225dcebb0bb6140212ac08509ea13e400482550a6a319430d929f0e6646643018d8319ce05ea12ac0850012095427a8c65187214c467e849684ab021427c800909760e9494f83890e66466430f8217255617dc12a825a897702140418cbb09ea00241c58f7306e62ba4323898d1daa191c25d817c810b021429a879f00121fd470f8cd08feb00246a080091f72312a3cfc0850a6a002494f879f1c3e05347558b8d06651e7e0048085253e4a042998cfd0a6a1e7c3de838b1e22192c3ebceab09360fcc23b479fa502312a051d0bb10e50216042800901463aac56840a380123ee404280090f3e028c0a68eab17c60dd41d283890e8e0ccc03a81ff236a285a3cfc085001217e40518eab0e8f053494f8793066601d45fd40a3902a02160048e1f09ea02141cc8c52810b002470f8c4a8013002404280a30a6a3c7475584ce845310c423a40a381460214004853519a10326064879f018d028e004861b0752028c4fe928f06e9028e00483a9074e1b441c2861b010a14d429983fb014613cc1148241886221a2051c3fb1d76028c4788734845318ec40a8229048201b4755927284830fec1e98f170bca41a452e422989223c62051d19d0f86140420484cf023600941fd83d308ee01b46de4085801214d40428e8d1fc208a400485330a6a0214746904f0fc213d430d85c30e9632ec78e9135099e190c6848cfb1a5a028a114c0090a6614d40428e8d0fc213d47f0838f1d1a413c82a8f10810b0ea465d84f509f2002404282411a1a020c1d386d3070a1d1c1ba80ad045226d47f3474784a60c4c6734241810a13d400485351a42389c5264085997613d427c80090c360e9c1c2824106ea02146868b1d19cd1cde1ef83e516dd09062fa8373136a34ca051d1bf0451021600483a70c3613d41ba85f91896438c07e81d115cd0026004808501463a3466540a3814625c400441d388923f82051c4f5010a00247468fc1014646ec5b08fe123a2280422481d30fae314a0e9ccbb18a6342470d8fc1071e0dcc3fa8bb5097628c2042c0090146074c0428240887f3aec63140859d1a3f0421f87370a02270c88885f9004202140e3825a8e6f03840d18061097a3a34122837313861402122c3750bf2091428091110862008400f88690d5e16920d7c1af13f11cb63a384da8483432412045478042070a120c5470482074c0518bba8a8f09041d08e19071109060e980091f82028c1c78375168209043968505031a147c2a389f284831cdc1208e9f1b92260e2678f1c8e6f1cdc28041d38012074c4b8c0a301c212f43a5c0831531074e0e984f50146314a0e9c1d30c4743241ba41d389ea028c629800909f2028c28f8373071e3f045a091ed21c206340e984bb146226ba25dcc730c45002625d800909ea028c52644bb801213d425d85310146376400d874b23320a5450787d79d060dd23a5c0a3097600243a5840f0752094c189844919cd1d2e22c8bea8013028c40a80090752165e5f183748013002425d80a307520e9c129824504ae0c4c7ae8388801312ec29880a30c5a187422c845f089611942218493015240bc11585f90042000455d87d7006629e42789219038e04b414089711b5e002225dc0a3097613d452684bb0146020c2cb905707f22a622cbc4bb074e191c5f58f730712187c32480fb254d12ee05188150b2e277c23a84310a010ede25d83b68b2f028c2cb88148bb703942ed4597874e0ea45f183750bf2094c75582450b2d1cb62fc861f255e2f7c54a42a18e0e3baa004c2a11c5a1d2c3968045007e00246138c15180102e618189068147028c05c87e121c6389c01184f909ea03f403981d102c6023c1d4876706ea133c7408e768ecf199c7cc40b993ae02e23a3c38918e6344465a40b997c60ea41ba822b074e028c3b3898319b22c2c0fa838904ca02e414ec44b08e902e65858b8f053a1d1c23a86fb087202e46098b879816059c5ca498387520dd405187670bf2260c955861f152a0fec8da8301254d260e1c483a681473aac3f08e2701fa2f44051491d92fe260c337891c81470ea4038816306ea00840e380a28ecf2bbc6868be70752091412b87671b1e2e1c23a8d938ac6103c8044b879a1a2bbc3b38d8f17ce0ea412b8245074e0e2423a8f5d170e49a23b3cd0d17ce2bbc1d48257048a094c1d38d8f0b2f0e24955861f0ece165c8a192bd1d3e21a26c7cd0d1d553626036807121f12f9e7558be69a1b03f46ec4cdd81ce286a5ffcbff1a1a059c66e4d51849a291c1ba4d4f872a0e343de495f929e37bc4af4b4d8d2613345a64d419f7220525decbbd1dc9) (ReplayFast.packedGroup 6 0xe1c00a8dc8870f00c400a83870012443c5954455a02202bc90a83bda53e0e9a1c3c00900620d9400a8dc91331072e7b98beb0436411200ac031002a116c0a987e10e9500560188009002a0e0c0e540158062002400a81cb9f92387c94f919906ca095200ac1cb00120d0c27a817b1c4e438c039806100d60054298847c839700c400481cb13d6410c7e441cb801200c41a184f5070e2bb415a81cb1c220ea21c3d1c9255246620e5c009068605ea018c0310caa072c00485e106a60d541c7816795262c3c0b38af483872c2c66c87f508aa002a018c031039600240e18de3077a3f042c68e971f720e1a2c6c3bd13ae00c40048367077a0e641cd81cb03863a846f18fc113e6356c26d8cf90b1a08841aa82cf1f6224d41828bb118fe05b4623458d83b6313c1818c5e877b072c00481c31bc600c41de8e970f7a0d3c3278653059e3de47be88d486830d041828303175631ec0b38c8086830d041838bd319c6059c662449189223de21dec00906ce072c1de839719b224d44c2831712410ef600481cb0062070c1b38815074e05343c98f7d253e21cc5ff82cf163e26044b783550bba3194221858c8387072c00483bd1f820e3c1c9839520ea02e40e1822d11ea23cc47f831717ca333c0b98d78877b002401881cb177a0e041b2836707160e3466c8b0b13a233e21c3c3a103c7039c15e40b9838e0962018c0310c36072c0048fbf0706194c344900306aa175c05c8e8d1f820e6c2dc86428173002401881cb070e0e0c7df865306aa175c34490030d16186c2d280b9072e1e4c32140b980a2072c0048ea103c60bcc66c84870fd602e40838dbb060a3112083c933099a24aa05cc92d12d20c5c48c40318c46275c0188009039602e483a8623020e0d3c1a883bd0c9e194c167822705762c4c25e81a3098a01847e5802a820f00240e590751f823a341ca8b61020e184c3c58eb50c9e2acc1a98e8f079e16e48ff4613839600244f7851f06ee06346e5870318ea2e9c4d6899d0c263752018c62313ae02e40e580090c463a3482789ef1d2e147c0bb850500620d3c3278eb50e0631d44f289f3133e26b42668ff08063072c05c80090c4614e474690751f823a5c0ed83950062187475a85f50886192c52e8642806314e4311839508b2072c05c800913de05dc28290751f82070c018861d201e3a348278e9703b63ee4316851f0e8e0d4c3278653093606fc649858f0b723c74697812d18ea27744cf822d13ca136c1f48cd71bdd1d1e0e580b9001227bc3118fb91d2e41d47e081db1d1a413c8078703072a14e40bb8505038600c4519861d0c5a147c2eb8465011a3c742218b9b025a31d44cf8e2b045a279426d8def0996335a381c8a118e9188e0e580b91779165e0998141190d0d066428baf02ce31f219fc3f91ead032634989848173072c004836501923a8419f8e8d1f820e6c1cc81c316c2275c4f98d5b09b6283405c831f8896022a05ccea11da6076c18f8c7301710cfe064800903960cfc1cb88151efa0b3c75583550bae1d1a19fc00906ce03242cb81cb074e205402884870fd633644c286930c822ffa064c00906ca18b40e58381067e0d041c5838f071a165c2d2805119b22c2c0fa87670a720324311868d179a1fd46608ce50e051fd65d28b871602331c0b38bd68ecf072c243805109e6372c30e85e508b2336431d8bff0886257c7bb86931739188e24886568b4b072c40a459783960bca25dcb3314f62bfc0c28ab48397072c27a84bb0fc22c722becf170c8512ee60481d0839713d40e5440581d238521decfc11d4a0e820e5c1cb18ee072c131c263131d072e27a81ca853f1a4c6dc41cb83960ef474687e100120d1c50091bb1fc2101445c8496839713d41de8e8d0fc200240e58fbf0d16192c82784988397474400483bd07320e6c1b383651f823a343f081cb0c32187429c8a0120aa125c2be8b610989072e3168fc10fc200241a1834719f6072c6348a0d053e10fe4b5850712a10ef6004843f06860d1c1b383651896389c70f83a700e201ac15e829900c201cc004815f02c2147c8e8905b1a42385429a853108920ef414b81d913022f144c3443f89f2312c70f800906860d1c86f83a6843b008400c801f043a1692201c3ed048109162fc861b01ca485a11ecd4b1d9632ca047cac916b100261228403047a023c5f3800919ba2ef2201c08f047a091471390e30fc2343401184f500e6100c2c4898e811f091400482b3087e023c15a8eab0152007c73b811a887f091411e80090566286c0478bbc8627121c21f8bb6811f091400482b3056a03f471390e31a1a13d427c816300e60744047847d08fe22e48fd423d8626165c1898009048a35441cd82b5047a14d4179851308e908f600482451aa20e6c18982b505e6093c289823d05660a8c23a8e011b262ffc4b7891c8627091471390e3004613d4039831306ea100e5e8876686270024122831301fa058c04784f521c60744713806b00e613e46a8838d072e093c626847d1172228a189c2b50c45095e7559214848b00242018257048a0c4c1cd8e8d180605da12bc2450012039c1898403056a095a201c313048a00241cd840317c62eea201c8f1048a3a343fa88f10976091474684030a2e46ea201c009048a0e6c151839d062628cc1ca89f3080631d2478c009048a0e6c1898395056a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1d280090386002c018801d01260e241178389014e01b483c861f1d5602b401082230522077c1d490290bb508be27991ec83c30394218902e838700c404985391d561874072902e803b024c01881c3056a00720e1c00b001219ac75a809314421d640189079045e0e241cf9047205207840e18dc9087d08be30f80e51b9240ba049c0090cd6024c1638031045e38c427a8083230e1252117c5390c3a072a049c0310106002c004866b09ea058c0118d0d00360b2c0498ba0838727040e14093893226c40aa8092843f0d744a44031801600c45de41d392d221842ca886283872a1c4838909122600d4487403189ea098c005c03103a62bbc00580310012074c17a81c30ac616cc00083b506de0e6c0ecc9a724b223ea0e9c00b006200247e0836f07323f5a0e1c00b0062065e2ec85d307363a347e0857c82f309344e141678bb2174c6c1864282cb01940318f1682672c3c565816502f22bd44618a928193032457e8133159d0326098813d15a500c6018800906e21244005409789ea059a018c031012e12c4005800906de19ac064879f213a29d2064c6510caa13d4760409780160024064803106de00041da85df00720fe40cb84f51ee6025c15d9120832f3aec3cf848714e903262988031801619440188f110a72002c0e18009032e03220e1cd831db9065e61f836f0caa159c17e913f03890326005865100623c44033800906de195404b8397048e0ab422c82fd092619f405089a50896278c6d78b9b21ea3fc456b4097801600c4042c5d90ba6190c6c183a6806300c429980090016174c2ec838d0c8648641fd806d01f60d8c1b78001076a02142ec85e108964312018c00b0ba617641c686430012486403683fb06de00041da8031010b281c23b40318a6a14e400585d900120e342f080fb08960a4470b400b801600c4746831e8063021429980090016021433581c300163f0474680c900120e3c042839b043e00c404b81d31efd025e146866b0d1a0a4c0ec8223197e195c16583ce8063002c1cd8009071e0e6404280311f82087c5fc828d00a60d8c33582d31c62065c257848d05920b2c17480971c86499210fc00b00120e641cd8363006208bc4eb8fc1001219ac10f86f9157e076a117c0c90012002c1c78399010a0e6c1b180310cd60b4c25e8e31032e12bc24680e105d225dc04b84f513250326042800b071e46ac042800b001219ac06481c3828a0eda064c0090062002c1b1838f07360e640e18fc1019207841178288843f126427a821f0e590a26004866b01d2286c24c84f513861cb2117c78b0015070e0428031001600241b1838f07360e64298866b05a61a3430c86571df60b2c1758fb10c5a3c7489a873524ca025a064c0531fe9021600580c9010a275c29a81c2843f3aac80841c380121ddc33580e90fad0326064844b0a7106465f88d2b045e3592064c00b13ae002c004838f07360e640428363006219ac064865305d2391c7558e8d2022064431691ba8323002416980979ab627cc26d8d39141a330c618809681931ddc29c8fc11d1a002433582fd1d56126c8dd91b7215902160058a6f001219ac3bb84b8809f458c8289060802b402c7ee400b80160054755400b802a002404282ef00160dc4018804f071a344c84e82f3090e13cc0648cd90fd625ac47682ab0322217c144419188ea303c70a84391b962d344af40c9832233643f580c917fd064631b863c809f0054004808505ea0bac177800b06c60dc4018866b074e0e1c02740939c6213c2027d09d001219ac62a848709e6195c08b848f009e0a741d3896b092611d404981c31b961124221804b0d1e103410f8388809f013c83c89bd0c5a0e9c71291b508963d8c31a83dd04ca0a2c6498d2f12d63364585858d0e9a03540c88bc8809f002416984930c6a33645c78b0b137a07d42c6804f17fe295408346cf857211a2311cdbb060a33c200ac08500120d8c17582ef001619ac27a84f90cae188c00a85330a6a1b4436789e3085a1252367cb4b074d188e004836306e20ef65308986810b00c404289c31ee63b12083cb9d1a09002e2ee80310e6a1774004836300160214177909d077a165c31182750dae1a2c1798487020e0d0466c4107925a041c3f54623801202141de82ef074d165e2ee85d721110ef60058009010a0bac33583878da2195a0d7c5d7035d002e0058009070e0ef41b882ef0b2d169679f8ed71295165e84e84f5074e336413a8289868224d2005c009070e0ef41778363071a0a2427a909d1616121c1c4828719b216343fa800a8b1b04f42cb433f89620cfa1dec38709ea20521c3c2f300120d8c2ee85d7237e058c07e8a4c80630dbc0044015802a40fc3678e20802b425493240098062005432a85e100120e1c1a98f73002a0e1c6ed83bd0923158c1b09268877b176495f82b520fa4a3a1c3c015070e00c400483bd13863aea1dec3431186466c1de9198870f0d9400440158b1a00540048387006216943118be704360d4c329849100e6300a311cbe715de086c15a8353059e3df41d445a5870e00c4218858d0062169480880af242a4aa2309c35f124116961c38009006200542c6821b06a6193c7d9858d002a002410d8353070e13cc7408aed056a193c2d283a91f8240e22d2c739253e22643eb458d8b1a0054755458d806200241b28492870f) (ReplayFast.packedGroup 6 0xea4886825b13860502022c0050ac616cc0b383a88073143405381c3000a002c1458167156e121c90c88350dd608bc022806d00e22be414e808509ea09844e182eb05de4274002828b010a486403680390626045c59d4313889645ca177c00100660dd408d838110ee007c0608eaf153509862f085d306de09742188d88838700140058260814f070c42181c30a1a00146ed86af0ca217642e980a707f20cfc3218f17138601b45d4844b09ea2cf2053c0050016029a0e1c6af03860bb60a982c98a1a3c72130c5630b660a2a0ecc6550ace07640e441c38592098414584f503850b2613086af000a158c1fe82b1a2960ea2130c2610a1a0a5e002800b051700142ec85d30c8643ba130c0050d5e0ff478b82070caa39cc2868a790ac616cc19f85df010a13d4590826106ea270c1c091591a99098628685e10ba609747348240844744341264133800a04cc87741d985920bea053c5630b6643ba01fcb0f16ca05a457a4037848e19541cb82fd05d9001601b8223000900de32686510d5a00dc030801b000a029c1cc83290fca1fb408d80b0806f00145329277000a03a401b83f9154100de002815101d223ac7a74005800a00fc2b381d90caa00dc17c90150bc220cc4ad92c2806f00dc030801b023600fc52781d9006e00140538a70806f00dc276803f0ca219340ec86ab006e0ff4145424d84c204f20ecc03f041200dc0aa83110532001405386510bb2178432a85630c9a03ac1fc89e714ae30841c8834d052e201c3f787e90eae1fea09ec00116ca2e2c5498a0b164502c65b28acb05b62c8a01fc00507520ca401b8155007e00041da80b11892039400285d30ca217843f2825b177e2c74058c005075200142f085d3007e10c412f80370d4e02c2064c9a711b100fe0648005027a1944326803f0d5644342e985e104b6050446f8eba827b2c74064c03f006e194432686ab07f2174c2ec8643000a17842aa8fb504be02c61648140807f001461d8036800b00dc00083b50ca202c40028313029e00fc62480eb0142093468e8bbe807f00146898037016200041da86510ba6193417783f9014203ac4518edd0d55001605886510c9a076401b84dd0d4e0c4c01f84170ac615944e28ab7045e2ddc5878001006600148a7813d16a900fe1898ab7006e053c35382ef0ac6159426e89c5000216dc31685b1184200fc5bb83df01620ac4175822f006e1a442ef85650c9a3aec27d8a4b22760b4c0648368862702c458e42b1a21e03ea0ecc6ab163a451475d40fb8b0a3aea058c037090e194432680b1063e03ea0e5c253138503ee2ec80fb03963dc207dc0670ca2193405886ab006e15540ec85b109ba0fe42ec85df0bc2195407d81cb09da3084677829110723f1455541cb81620f04328864d0d5600dc2aa81d90b6213741fc80a709ea13b461082b11f8a072a158c9c3056209020ecc6510c9a1aac01b85632446081c0ec42ef89ce00da176c5e10caa0dd41c6835483b3029c34886510caa19348108acb16aa493480c417385da05062f085d304ba00041da81d8824f17643268fb30862270c689928e8163158c2b2803709ba271435382ed014e00041da89e710de269c46b4037a4ee1abc0a689cf1d761abc0a6883b13ce2cd4021910d0ca2193435480a1168a05cc0538313024e158c7c1862d05d6174c35d80010066200419480371ffe014406f80b102820a747578a9b0e99049e189910d0ca217842e9864d0d52028412e83c105de178432a81268627444400f83291ef90bb6328864d040a0bb462142eb800a2bec06a8a7a8593159c10281c4853b1cdc000422f853a49fc0f78b1482832b6c117404582822b54583403f808a00fc55241cb8fce2cf2093c1cb06e9029e16480a70f16049a111c2c90f15049e0538223024e0bac17ac48704c50bae0538223024e121c17a865505d60c4c5608d968627049c1a242f595d62c22175c0a70446039409391010625049e0538223029e137419582eb022e049c11180a706560bac17780c90ac6159416484dd138a43ec1408001090e0e1c1ef82f505a60ed42ef85d3086e1a443288d1d014216dc316836913b6345493f818115050e1e5828a8903022dc21b4c00100661bb43ad8323166e4a34716432b814e088c19590e311be0da4686432b8446029c2438bda8447088c25d81c323862c7218fc0a10d55088e58e83c1063e088c5638a750bb23dc403385630aca029c16484dd138a0fe432885df0caa193441c8453008e1f5406f8289070e0cac47743878ca2174c326837515422a5483e86aa8447088c18fc0a705920fe44e18c030482376c27682b085d7121c60442e9840e0be2053c2e90ca2193435686af014e0ca470f40a7a4ee1abc88685e10caa174c17580a705de0f041c5839706aa3632175cebb0d5e0534328864d0d5210c4072910f11d50ba607482c90ca2193494086ac8593139c28681d08283050409f8afc853b49fc59b428b965a20ca144c5df0ace15940b08b5c845f2c1c09a8ace844713d453a41cb87160d520e1ccbd14b22b940b78ab482e707bc0f48b10814f409c6a18a7b02e62b92049c06500be11fa018c1011bb1007600e861b006203948178eab0012002c30d81cb0106186c0b18d0d09f20b2c3ae82fe803b024c018800b00120074163921f1d561f1a00ec01d012600c415a8256803b)) (q (ReplayFast.packedGroup 6 0x410e41e1800207821e7c0010c690276000809c848b000412243b78002165a00ec00100390e7e000923c870f0004259436980021d221aec001136d0cfe0008cda8657000451e431f80023a7a189c00124c90bf6000899685df000491542eb80023882125c00104950b960008aa681170004045429d800240ba14bc00123510a2e00088b2851300041e8428180023a5213cc0010c91098600091be84bb000467d425b800247b2126c0011d11048e0008122848f00047d6422f80021102111c00104f10776000915283b3000481f41d780020b920e9c00121bd07460008ff88387000483d41af800241e20d5c00120a5066e0008428832f0004822408d800202320c7c0011e6d05e60008e3682e70004718416d80022b9a0b3c0010bc9059600086568177427454b408f811e02ea0a4c325064e297a0a0c613120104f6209850282670d8c578412b842a084447b4127945e0d744d440b18162261a05dc11902ad02be000814d1f2a2fca010c0af242a01b401040ad8802183a010d161015a02bc1468021017503ee3278e788193094490a40b192ae25844888935163225ea053c0010d462a9a050c6150d95025e5a884ee811f04ac56c408784ea06ba042c3650d91019e1b289ee808b18940eb403f847606aa01ec2c7182d00e6252819a806f35cc4a940059a621d62000c0390002054c0338f1c8003001400083b50ac6159c0228063009601340b28037140a2c344338b03038a376c4354037808a00142b18087006e1fdc3ff85950ff500de022804b000a059400083b5006e019c0e88d57093e00f4043856303a6021462486f1082e0a0401f804d0306063c005808e810b017c026804b003200042b180850152141c20d8a7f151215cc3fd4087808a0124140800502ca0134025803700020ed45708b750262021c20b8c490de22b22043c045000a019c01b81d11aae127c01e803f0a3e059402f8019000202a454880c908361fc201ec00502ca01346d780490502012c01e8037000200cc56e8b2f16e22e0c09881ed075a15cc74c86e4808b00dc00083b5008a312405380371639011601b8067008a028458e80050002177c053809714f6106c043818b01622bfa04bc03700ce01140508b1d014e000404b853f0192021c20d8a92819300140c18181150a002c547409780ce00dc00280010bbe025c064841b03062a14058c00b09f502860508b8a814f00dc07d40a1800a00e401b8b1d00ce278c0588dcf24e5025e00289690ac628dc2ca8a38810f22f400288c0810b00142b1884d1096165442440678072153c2ef803709f5011601b8b848073074401bc03700c200e402f8557008900e628a80370a1a00e401f4045806e28440028165009a012c024856316fe2b8c4378d3d16ed00fe0028165009a012c02486510ac6426c6ab858710b6215442b88590b2a2da45024039807200dc00c9111012d00e64008037807e00dc2868cdd0142019c022803700721434002808704460212050c03f073600fc1cb8067008a00e42868005010b43d40a0896880cf028401f4045890e00da01fc0370a1a275c01f80370072143400285d90ba6190c587848717122e2c5bf854113a500fe02280050ac616cc042803f06c600142ec88350072194436a85e1006e177c28185e7218900fe00280370072194490c80710caa19347138e74806f029c0438037007e0e740ee839b049900fe03385e10ba6021c12f80a703b217642e98643007d019e01b80390a1a021c0538005000200cc32885d90caa174c32686d50516190c0b98067171240845658b8b15262d541f383f513a603540b681390a4a148c57a89a3166a010c26a8ead0dfe1c5c8b887b3155e234457140a7806e14340028fc1243100de0538087006e04f4357814903ba093201bc0a7048e19540b382fd026600e404386510bb200dc36a83672316049a01bc03705120dd2099c0a7027a0ad40994167872e029a0a0cb89161e15045bf413d800a29043574127800a41da064c00511a5021e07280868163001494940a78a1a17642e9864d014e02c4321803f03b23ecc5e340b1800a158c2d98d83173d029e053850d024e462c14540a7800a486410386551ce6360c0538ddb138649348c592591121029e0029219040e01b404385e10ba609748c59259113d021e01c8086807f2e2c0028001076a19542b189a705fe02c44f84039807204f4527850d000a002401f839d0282029c0648cdd223104f601c803f0a1a0e740a0865519ba0bea064ca4f00020ed44d388ae807f00fc01c8179090e050405380c902ce4b0c24381670ace4054002856318f243d4471897f1c324a644558b35039e22d2064c03f014e00e40bc8141221a04f4886800500020ed463c82b5019104f64e1813c807f050427a803e82f300e40a080a70caa05e40cb82fb03ba2ca409e419780721abc0a4c0eb029105e6286864d13860ad47d9414180720e6c01c850d000a002c0538141072e121c1238167800a00041da90f5134e236a0a0c4f5028105261fc8b5a8283029c01c81790ca204cc15c82ad0d5e2c5c0a491591679029e0508039807214342e9864d014e0a5c35d40a78072143400285630c9a16cc75a80050ac616cc0cb80050ac616cc6ed800b010a1b7c1bb83670b2221e444388750f3621f201cc0a70072052c16440398072029c2f085d3008a) (ReplayFast.packedGroup 6 0x31840778a42841b0604297888c826f01540c08879030604dc6309145253a223209bc18100aa01bc44288790a9e35bc09b8109030601540c08d6d0cd608347f58c990672042c25587071ad21c941ea8c25088e3fb2106c49f06723e1c64c406f80de32646b68d6b0a8604fc02a8183030206343f388850aba474461280cf032a1c943948eed0e0e042c630814d228a1ebc68c8ecf1ae223ac0728bdd045a21b2037cd6d1ad6150c02a81830302063443c866b110a0b942ae4055830606046b682d31c3e318409b820d1ad6150c02a87250e4e1c1c77c903d193201240a38feb093e2af424b84d107d20f846b88d69163601bc0df420d841a104e06980cf08262f72106c4c7093e060c1698e1f18c204dc017818103261c8c39487110f66326425a8d6909ba137c0f2820d0ffa35c226fc8990305131e0c1815505a6387c630813703023fac64c84c70716357c16d8d19040a137c0678c211849131e0c1815505a6387c6308d65098e3c4c1848d3709c2032c1fc8b1e89c3318409b818109bf064c0e4c1c90e49131e63081811ed90726383903c830706341fa8181030632ec44682d31cae07244438f1f10e9060e0c0818d075221e41b8888c830335b40c6817d030605ac0c08d5f19921e845ee44b981a6033c5ee905918491266225854b07e6022a244c3e507c2359c6b483af2061030e065844b018511fe0988137193211b684e8c60882706bc612429d9992470c6b6424181ca10bc14e4001a222270c60182410bf20002129cfdd1dd60b4c6af8e0d04a6151a1ecc1a30aa613f21eac53f1f850af623f8c9e85132ff45e4854117ed09ce0d0819f00ed07f6270868703fa27fc358847108e62a820fec5290a1a13842d785b10aba2d8435941bb8d06023c788412b861211b48a0408f83fa04ac1c8838d070a0e0c1ca829906ee06ec0478fa305120af41ec82731d36174485a83d487b33e8c14c90cd07ab307c20942739f460a6461b899502520f642448df5227a1bd42788c1f05ce09cc48642bd811e06ec15e8395056a430437a84e909ca2ce2144c08f1f4606ec1c283830cd6126425c868b03a20a2416583d505660abc26f8125098d137e33584df023236ca1eac995027a0f5225cc499011e06ec1c68395218244f437a82e7130112264ca84888933023c7d181fd02560e341c28299056a43342098b911119023e24c91dd072213cc24c86d1057a12e41ca808f003a0e34866888c811f0ae41c8838d072a0da40478a5e89e7126436882bd07221b4c0fe812b06ee0ad425c90a5001221e444388752512222a278c2c50d6e25744bc88fd12361a0418b865d21320d6464d8b491aea1d8425487c089331b4436981bb07220e341c2849909e23acc4c044f185ce271c27889951cc64294279866b1f1611d2279c009111913c6852848889331b4c91f4413922209cc4bd435d921609cc4b241bb837614d41ae41bb870a06ec9488dac86bb0d74579436988e213a4596435d81d60fb420941fd83fa432449a41fd83fa08561e0893483fb07f42e5893483fb0e340fe8eb3142907f64988385071a04ac0fe85e9125d07f64978935126624c4483859f0abe1adc14c82150c1618c43dc87b50f061824495828512521eac85b892682570e0c4928391070604ac0fe89451e761a0c17389c683fb0af409583910d0612e20e7c1fd093103261ae8369019104ae1c1894707060e141c6812b12863e8c4848299039e25244a089450c16393c49e913d09e224fc49c860921520252278d097001221f20e7c39507060e34095894312923e8c931850d003a21f2095c385070624241c189470c22073c1c8838d07060e541bb8949128247bc3d486e1096604ac93e82b5122e251418b82c11d8d0af61c1880707220e341c28395100a42c425d805f00c613cc27882bd106113ce02f806310d60af63338eb51ba20af2278c215039e184425987411cb220448f7880c89770f0440c44b99e823e34596417982f21d3a00ac0150f6512ce1d183a906ee3c9a229cf2108a50f3630b86b70b890b562f5922885a319bc34b83cc832300dc803819083c33b4c7a8828083b31a1c0c740ad8c320782011c0ad0d1237e47de866717c6145470780231976076429782d116d502b605685331f4902b605682d51de6231216ac3c1015a238c86488e11192172c467848111ad02b643d90c9078219fc25c82d510ee37e47b38f650c96147c6f3889b113a225c2cd8bd1112614d4056889485ab12e425982c521920f041bc84bb12fe22746f3927d0cb222c447488db1e623f5471f87a305aa3c0a25dc379058a12ec2cd8fd5062e21e4277d27d10e912ee8648ddd113512e625990c9078212e443b837909761cfc44444bb86f2084c4bf829b0c0a236a25ccdf90c9612e479c887e897343247b385cb082e3582259cfbd10f9078636f85f506e6395c15a85a903c2296a257c52d1cda1bf428682b689331be473744918a32199c35c85d50d7a2f442748fd106e2199c28c88e7233a389c4c8406f88de01ba246c13501de40ea23fc4a7094a3602220c1ff1afd096e12d8f511da909161228492886f32942ed4429994e32a46564413a52245941428fa31ece0e0c7c7813d07ae2bca206c25b071104f6011813c85c71a1c33586ad05c605921fec391072e0d321fad05d07510f462b082150f5908761b183a48003))) (q (q (ReplayFast.packedGroup 6 0x10e00880b719e500c60088cf302a602da008c011199200c46b580431c963262021c0311ad601bc2438c6100aa2f74069804300f30724800406f80220f5202ac0111992015400891c31991010e0088cc9006235ac0c0848703550046209800700f2060444280311ad60fe40188d6b0086056403c848b1ace06046b6806f184a01fc00380a7187e32645b6801108721c8437b8dc922b621a45ee40a780f235b429f8d6f006235ac0c0806f184a01fc23f849f09621c7c64c4079806235ac243804280df010c0188d6b02b2001c1fc8f51025a121c27f40439f263182018c0310972030c630806f199203c40218d6d0a86447a021c06f199202bc01880f50086057424c8ce5014e222a021c06f1992030c63080f1008602bc07a8d6707ca04ec24f90c301ee326403c807f094e30942088d688087010c77040c38062030c66484f500a9030e0038183006212e402180f508fe001c0c6819301862f720c9d1110002007c4e5418d815e03d44458043031a0d120b4c2592049030e0c681930e4a3bb4528822b045a42841d440af800e03d401888850a8613346b680af18c212e47c981ca815f03d400388850a8600c423f909d1932030c5ec87110e4638e45ee80af0325030e0e58d6c808703d401880070086030c5ee80d302d2060c442909d1116133464c81e717b2072a0f3c47f0f4905a663080f50062001c44285431ada05a483281cb89ea33220b4c0c317ba034c07a847f1c79030e07a8007110a150c6b6815d039600041fd8d07110d02be0678c250102030a021c0af00de332405381af008502be5ee806f199201f4053c00701ea22142a18d6d00621324331816911062a043438f3b014e02bc24d84c5085606fa0b4c663000e332401884c9093e03dc630909d1932129c6b484430f9625d466840f781ea03c48cb906480df00c426484f500dd03d6018818d030203d427a8b0a81eb060401884c9000e03d46648be902d2357c00591110002007c1fd91470d6103d627a8180806306346b780f5093e129464c8c3f01ee2ecc6458feb07ea00c207bcd6f0a82001c44240f59ade1504264847f000e256407a8d6909820f84120878909a2034c067878517ba30943ba815d0c8e359c21c809e81eb35bc2a08007078622140038d6f0a822564264847f168e2d0c0c082411932079c38a8969091e130c6b3866d0d161a341f2896d12ca13442508787002603d407b876b07761ba432d86ee83cf06040c681e6848306040c6909d03cf2ecc0d5d1c31915061e20b83ab14cd05f63838725200105c60d4858282bb001c09fcedf18721874120412d8896022a088c145016f001c78e403984b22e6467a40078a1a02dc8578007025a00e40948c98816f001c09680391c9a3262003c50d016e33cc1ea80071ad614ec05b8cf30a1a060409f8147184a05640884147819e26847e1413f8a1a001c6b5854f1ade056405b8cf3030200e464c853b0222309403f8fc308761c8c6b4871d206a03b40ae41118a9e037c67540b7800e35ac01c8c99016e392c66440b7816e14340ac90ae800f00e464c846d099214346b68039193214ec0848007028e0444679855d02fa12e4244911d1e0e03c409f4111800e14346b684c900723264024853b0aa63c346b883e90222127c8968f871991044601c90c31931010e03f8c24800f14346b68043239e3324003803923463262003c0431ab21434084802f099200e464c853b19e615740be8f25097212240888007032a3c04393831d1f21010e08484c90a1a14ec3838725008633cc2ae817d09720652021cd59030e2f7429d870f0ef2472c6b8870b0e5e00e464c814501c205c41fd8b61179607941038d371a32010c16c8b9703ce359c115842f23b105c60c38bdd007232642868d6d0a761c3c3bc87690e0a1c7402b84d1093e2864664817101e214346b6853b0a12105c8b08fc71849061e38787690a1a35b40c3853b0a1504fe24f8ffa816f00e48078c98807300e428680b6826f0bc4180407580ea07941e983ab1ca5048e21c901e807314ec2a9855b0ab235bc6b58d6d026a129401c8d6707ca067466484a1002644cc20b841b22fe2f7201cc5531ade156c6b584a50ab235b401c8c61224a332409f8bdd030e123201cc137075e154c08e803914524624346873a807303a40a58559184a0f6409b80e902960fac0f283af009a0fcc2ac8d6d0ab635ac2a98d6f01fa1f8409f8bdd005a033401c83e91ae241ac70983f70af609840158b5f024606cc2bf85e31c3a0f5a09fc42f22fd04de2a98d6f0ab635ac25281350a7635a41f08ce1184a1284268843b002649ec3c240b799e6131c2a780b71ad6359c29484b4816f00cc2638cf3026206040208d6d0a76153c6b583e5016e309406787d9032a1e247808c610e4a1c9c25381e5026e3be46b48bdd1e0a01341f680e500aa38bc6648d59063244ba05bc4c70a9e35ac679853b23a2112c664813f016e2f7424f84a7221235a43e583ed0c4a0ec48b081ab2271131e679855d00aa153c27e44b59ada150c02a8cc9041a35a41f084a7016d0f5602a8cc8827f35b409f85430302034c0ca8725026e359c38387230e22473c630909d193203cc7849137093e35a4106c4431f35060e6b685430302221209bc3e5103901560c08d6d0306015403781370a7e35bc89d91d119323094067820d1c3e) (ReplayFast.packedGroup 6 0xd6600c8a8a869300644ec434180322bda19cc019250d0c6e00c8a0e85c7006423442dd80321052166c0191a2d0a8600c845c812f006404b429d80322d42148c0191a8d0a1e00c8ab084a7006458b424180322b1211bc01911d5083e00c8c18807b006401e41e780322e020e5c01916f5072600c8466837f00645b941ab8032297a0cdc01916bd064e00c8b5c831b00647af417580322d5a049c0191d6101fe00c8b4e80ef006459c406580322cc2031c0191655018600c8b2680bf0064717402b803200aa025c01900ed011e00c8aa080373cbc0058e8a8033018c40c804b003600640238ebf02c5011e03180611032011c02f8065245a11e4204820e80c70184288881880c3011c40c80930a2e011c04988190bf61b0402388190126006c00c81631bd5013621b817a8097011c02680931ed2011c026805f00ca11f4025801b0032058c1a5809308920bac2fd8818809b012c023805f0036006403281631032388c724852b08f1012e023804b103201342a98559037e0e3c35f404d9572012e3f3806100be006c00c80630236013440c83730095018e0318819008e3f8c72b851d0125018e03183711031018e3f3805f003238145de404d8fce1ef43ac8431221d012e7028814808f011c8698818809313dc0e940478976206402586df008e1f9c024881f009a20944118829104242c41ad8317084a209a025c6df0032018c72b8373056a444452d4049900a1b7c02f80190456381403180610666006c0b1811b0bea01fc0248e45034501263f3804b00920d045a9407f8dbe1f9c02f801904563814031801b02c6018408d80651a9e0e2485885b913f9011e3f3806100be006c00c8063031a07247028163009a011c423883f07821b7c422811b066620dc18b881502ea15640d1404d905a20ac41183c10395011e0c681ab097601843f3805f0326066c0d18047055a012c30f82910bc60ddc026801d03ce37c4404807f0dbe204440185251b8d066e02382ad0096187c14885e3003600640b1819b03ce083e288850083370ab4023804b0c3e0a44230820f03260ddc1e0819b10a50866303863283fb17a420f41e79082211c01a88708397209401a88288393085c153861f1e9506fe02f8065144e17ec23c41ab80c2017c03180651035066e02689e110d6158423581fd109e21740ad87df0a4d064e025804724bd063630d90b1008e018c15683851efd02ee2998f6901761c520c4d055092e06fc25f41838cfe1a62082c105059a058a0c0c9d1130105a63448c6c82bb37b4229412b8bfe08640b341258c36097208fca0f0fc219ca088c4c118ce4ac424a41098c5638a2050c359111e21f4050887681ef137417140f5873e0c4a078c00b1d6502be26e82e680df24b40568885015e25a400480f112da00d449f8fcf12160dfc0378ddd12d501be03788f9053642444b140f1910a02b4057800912d224b403780f1127e3eac7e7824711f2242c3448bad12c903c644280ad015e0024335800b01e2242c1c2896b17a2379c4a688f900424a5a078c92d110a02b405780090cd601bc4b58bd11bce253411b88f8818714cc17340ad92d601fe03f836705b901fe1e0896900fe030c4b6407f8cce01bc4428de71f7a2f4447c893f125a3d9c4a68237121501be053896d12ce221403f80ad127e01bc4858dfb00163d9a056c61b216643741b1800880ff259c053896d125a221405688f900fe186c40580f1121601bc49f838321664374754900323563f34004801d010e3a348cd89bb16f227a404c894c81e337ec2e18f67001200741938f1c80df259c053896d125a221405688f900fe0994037859101e20a640478ecd06b903c6053896d12ce27f44b5406f92ce24b40568379066a01bc65c40ad92ce029c4b6861b110a17e415a8643125a478449f80f1058a3c446fc8377121602b43b1831b06b625ac93e8918815b16443d38f3112ca02b44b540f18c96379c4b540c38f2e24fa053c96712d6029c869893e816f0d8c1638d96815f0f044b540a792d60f043cb896880ff0d7c48c806f8dbe25aa035c145213a049416582fa80ab0e846ae8348808705ac78440318c961252008cf530219001e0088cf3000e00c44eb8c60806300446798007006235ac0888c990086357c02a8bdd030a22140b4806b05a60b5c6ac92811c060e4c06580db184a01ec0958d3703522634873406b821221e419c8dd7099a222a02ac0431abe004467980071f8200c40888c9901c2349c6ac83a100aa0c1c69b8cab00d6076c3588381070a41dc0c4816f053901ae0088cf3000e349c6ac81111932010c6af8055060e34dc16b83a101c20424035866905ee0a1c43c915f02de3322035c01119e6001c6938d590222326401880431abe01541838d3707422b0c37c8e410b020e041c282870d5a41dc0c4816f1ada33240cd917e80ab03bc08f82a10e25010e0088cf30222326407780071f820e641c78d591aca3d3453487190e261d6c3838a9f1a32010c0358253002233cc0038399071e04447a680311ad632640778d591aca29a438c875b153e34640848e8d17ba01bc612808b0896111c02a8d6f0982136c252888280df00446798111193203bc6ac8d6514d21c5c380807b019a04ac4638d3704ca1be202ac01119e6001c1cc8111071e3d3474680311ad6326404591d1088e35bc26084a51255)) (q (ReplayFast.packedGroup 6 0x31bc07784ab19be43f2019cd9d018a32bc0198d910956232a019cd99002600cc6208cfe80670fe40a9904f01d2012c33188a51fda127422281d506b2011475b402d87f600b2009c01302963c740098a6f006603142ad913d1cc22582019c0130296017401980430fc219ac1648494808701746c580331b2a0f940628caf19a6010c6ce819d0026052c29d8f1c80671364019405d8916123c06280431b9e0442021ca6f002500ce4eb80138052009c0218d95029e122c6c580e500260f9c1ef8d9f095a3642009c0431b2a053c0148cff01ca0fe402581e50916362c0198027026a031465781310082135402e86ff0ee6004c20b8367077236441d591568027010c6ca8cff07f2009c09a8029002645845f58869185e048c669404399fe004c0218d8b091e36642a1806e808733fc01381350052010c6af80e300fa020c6bc814d046e367c0f981ed1a5204dc6a24083805207c40f58d291a8a0924227404399fe035c03e81f5008635e203ec029002603146578cff026201045cb871700de150c6cc91c319a6000407983ed226e3642021c1f703de07a46948d4505e203b47be402980522ef413b4029805213d4013402999fe004c6cc8263015a009c2458d8b19fe36645f7841b04c60314657802919a603cc03e902d01f100a667f80d3018a32bc09891d1185e38ec8c94013804e14340098bef04c6153c6cc8cff015614ec28f80c5195e04c46ca802923a2334c021918d093e129c20d8d9100e308346c54029818a32bc67f813116ce2d8c6178e6b00f6065439187250df63bb405a91930136100430b841d0422173c3cc843d07c2129c3c440139b3233fc055853b004e031465781310a9e3654014804319a6020c5f59187082e362c89983e500261282014c0270a9e36540728d9919fe02ac0628caf0262010424f84a71b22083422183ed1b160f4c01983e500520eac768866b0cc604846698beb1c3e389c20b846b1af201c472985bd038e33da090ccff015614ec0628caf026201040b58aa91e0244bc39381e51df2017c26b83191af102b66ca85431109009e67f8d9d03ae02b40e184d919fe070c0628caf026204840cd802701fa46248b58cd3167e30bc21c81468337070c09084870916362c272814f023647f48c4916b185e10e4100819b167e09da100cd9917de098c83f41218386121c6cc848b1b16139467f80ab029e36740628caf1b2212ac0218cd321c604845f584070337020c0cd8200824336640628caf19fe04c45f782631356106c090420181ca0db402541c38dea02b2067c0d303862fba055c0d701a6033c1008d5f17de30bc22b80aa818b4274062820b809a09da100c0d701a6033c6af8bef185e458488484270866088a0ebc53f0a8236642438d948353111c6c8414580023142062c0c501d22c4a062c1a9018a156495640c5818a05142a98f1c8353468c66941a79af207c40d48d28818b031413b413581a6033c5f79059185d031684e82550bb500b609a84a71b16367c1f1802d0082069c6af81d7153a408c3b687730eea0f2404f85710ae6167421c8d45018a01720ebc0411b3e362c2538135034e357c26483e3005a075c3ba878509a6494c2d186e501a60e7467f41d7834e357c1f1802d0792027c2b885730b2a166421c8d451ffa031606280cd185d069e1f1802d01aa07dc37386e51ffa1dac3ba8a9d0b2a0f2206ccc6f0a761564629912a8157401c115808101b202ac11f82511a5208bc884827f04ca0a9c13e8d9f1b5620bc6a28d8b1b22069c8e9872b20dd070e06b80cf1abe30bc8b091390bfe109c11f822f044644220d4cd7903d607d40fc8d451abe367c428824b0596045c17d416587c20f946c883af1b1503b66cf858103522b0c10080ed038632bc0eb8165133640cc2c185711b2a082c6c841d78b02075a1b6c3250a920be21b3c3ad07be0ee20e8c4b703a101961018064841744dc83184a70791024e105809285cb198c00b816485b31a142d38f5a845312fc17284c482173bf40308e6c80b303242248228801b01040f882d9117e042c02c870b001a29aa177c66305dd0d76153821724b506fe33181bf1d550bf6232820e81e303c47d241898efa16d20a1c4d91dfe14a46f98e6d0a1a04440c481431c99064e0b08192854b18ac15242df81be0bf2161c381012d0a6e1ae91fe852337cc0374277814222320adc3811f9e0a8c53e81af00710286011888f053601bc0508881052221dc13b88790782222c45487df1dea1e346ee88750422221c2af8dc305be056c1da8889140e21fa050c0a11bba21d2050c27710f20db443e82c300460a441b380a086db008c447829110ee09dc43c83c11116221c43d8acd21a622221b3c51f1ed50a461b3802305210d9e1b3887506da08841c082a31bc23f7c53e436784ee21e41e083670702222c7bd888710f6193c3e48eb511110a6e1e0829b1b6a222214dc88b110e008c447860704ee21e432e85fd10ea167c0db87b685230f0483b427789de008c44786df0782222444590771f9e21dc13b829b2122221a048c6850522272200cd1fd09fa13ec0b2809100310dc63358494802f3aac0b08017003106fe30d85f71e2206fc17741058a1a01ba011c0231119006600c8104823f006408f436980320da2139c01904e5015600c8054829300640a4435f80321b3a1aec0191e15) (ReplayFast.packedGroup 6 0x1a4c6d34057872a3b341ce8f6f072a005402087e10736067c08d80ff069e039c009801f0182013c01281db227a003c60f8277056a01645154041809e09cc2728057095e010202cc96f148a22b2020c04f04e601641df8057073644f400a8013072a1434007827718a645fc0204059809e09cc27288cc80af013c1cd839504e6139402b404f873644f400a819f072a0abc02787e1023603fc1a78042809f0abc1cd913d002a039c1ca804300b21bcc027919b0fe501661ca839b002a44f4157804300af039c2868e93069a33a4027cc5304ed0116022891e809b0d3c1678fb08083028c020404598ba31aa021cc1f0001010666a816f18e100665f8818518e100562868019002a0dc200cc39d073619ac07384e50de615440329093003100560cf801507e601da01fca1f137208f2017c3071a950056073819f01260e6c89e839d072a0054247848b005e09cc69a82c7213a010401f901123363aaa020c39b072a09cc69a80e7033e40dc1ce86b113aa35f46d08cb31a96369c7658693116900be073819f01260e7400a848b0d62123c1cd913d00260e544ca83bf005e424c1238f11116e404401fc6b1001e049c1e3818b1b0e0a7c6d8402f873644f41ca803f1f4e09dc016800e802b0e6c1ce82f7181a2df2009c27700220e541cd8013240e0054151802d843e240200ac39b2279004e1cd913d05460e6c0088c1f1d2e466c3f082770a1a314a008c39b0003000400780cf19fd003e00080330026003c61780cd01a22fbc6af80110aa6005409f8496802b032431c8058802300040078c2f01a2357c0668bef00ae00cc6ca80c5195e004c63780ef025e36747308a630e361de40088d99138609241ce8f2d0029004629e84d0801f06bc0008bef01aa357c02b80331b2a004c0628caf18de03bc0078e6101b23a3419f808b1ea233348dd844d09820a5c2fd8960801f112c2a98e8d011500060168c2f00b614ec0198d95018a32bc0098c6f01de04bc000800f1b2200446ce8e610a8214f45318cff1b321c4c38b871b01d2100c3838779002a2fbc02284d30ff20c749408d7880230314657801318de03bc097801119fe0134021401180b614ec000800f1b220fb40198d95018a32bc0098c6f01de04bc02080e9080a11dc2fb84170022127c2658f9b07a61f2c1d88d8b0756186403a8e530772059c025877302a21c3c6bc810f03ea07e41698f2d1abe367c11d90a280230314657801318de3e0402d853b001e364420280e9006636540628caf002631bc077812f0082017401792811af207d40fc8d5f0c82367a007c001005a30bc02d853b006636540628caf002631bc077812f00820f842538a3f1b3a00bc00780e900e2362c0088983082e4184027876b05a61e1c004869109a500460198d95018a32bc25383e1002631bc077812f027641c400884170b4649cc6cf400f802631bc0628caf009a3e02000c02d018a00cc6ca8caf000236442538439185e004c637807b001d00be0178ffd0d2201e2000c439005a30bc02d853b006636540628caf002631bc07783ed08863674730853d14c6366438b870122e200045f7407b80b600cc6ca801318de031465784cb00ba3e02016c05b0a7600cc6ca802d07ba0f840d4808a805b00cc6ca805b005a367406f854119fe03147308caf002631bc077812f005e010403d8439088e364403e809f1b1601c4372871114c501f601980c5005a39846ca8caf002631bc077876f0e36298a03dc01318de031465791a10c8e334c6288f8080e30fcc0384045818a32bc0098c6f01de04bc02e810c805b016c022802d1b2101c60f281a702a2012a016c0331b2a0314657853b0896191c0968bef07e600b2022c05b002631bc0628caf008a3e0402284510a7600cc6ca80c5195e004c63780ef025e127c88d8d8b021a1c2c3b880df07da46240c38476808b004c02691d10aa60fb4022405b818a01c402d80331cc201ec009810502f501ee2a9806e80e3016c0198d95018a32bc0098c6f01de128402ec0331b2a004c1f283e902ca362c6cf909f200a10ac629405b80ba00cc6ca80c5195e004c63780ef025e010424f8e61094e3644086870b00b62e5c038405b818a32bc0098c6f01de04bc086870f0ef200cc6ca84a71b22016c26b807b19fe27d418c8d79073a01f203dc0c5195e004c3ec8c6e80670314657801318de03bc019853b00f633fc055911d006601ec009850d02f501f600381e903ee07bc6a28d9f02e234a203dc55b006501e601791151d5a00243859182806701e467f80330026033c6698f9318dd01e61fc8033008a004c63780c5195e054c0748f89008e35e41fc80e902a6012c0198045018a32bc0098c6f01de3e2434880791a8a120c1838f2d0642081c6cf40798d2235e4025801318de07ec8068d28808b334c0098c6f028a05da019c013008a00cc24f805d802631bc0628f81195d00ce00980450066017414a8bd1219a33b202ec013008a00cc02e8cff18de031465786611ba6432c7b091c318ae3b645f78439185e2e4c03d904080bb0fe41e0904e808b1e2c02640338066280467f80cf018a32bc009807918dd010e0be810c806700cc1768033110a470c5f78d9d018a32bc0098c6f01de04bc02180451b22148408687050df645c461785131c49011667f80c5195e004c73e8c6e808733fc0628caf0026)))) (q (q (q (ReplayFast.packedGroup 6 0x1f441e5926e80631d645db807d1efa1a7c018801f230d022e199808387823a5c021407d83ba1d6203dc00d072643940ed81df04423a5c14991a101b60f2c025405f982230a46bb8be11a7635540bf8aa2805309dc02482b900be01ec014800d149901ee15d82b5242a3814205802900924724008800d09fe0da400e400580920ae400682b50052001402fc14f04a5012601482b505720aec008800d0092007431f846b08e2124c31c81ab00fa0ce402f811300f60ae400680110092007401481ab056a18fc23584930c7201f402f811306c60c4c179407d801a00143e1839702ae040427c80f480f70e8c0b68bb680bf00340088049003a00a423882bb06720ae40d5863908d60ad4249863f1b6a045402f816d05d60c4c1a3802680bf00345db82dd071a3a841ba4049805200342ae8db700dd00a6156807b09ee017c014800d056a29cc31f8639073e012203dc05f0052003440a405f856a472412b40498c7201f40e9402980520ad41568083090e143403791bd148e012428b805e80530034008807b01060ad40a08049138600a4021838d03cd020e02482ad056a14340378487138646f402f811906bd017e006801100f60ad41448107177a253c641839718090126286806f01fa0ae415d863f0c720984024805f07e60fb427b81d307660b341438cba80930034243863f0c7203f402483a309ee03d2024c00d002201ec31f863900920d2c189407d93160c4a03dc50d003901260248db680f3007413b407580220e9a038c47308e2011a035c50d051201ba032c68505c901862878ec280b7163c8f5858a80b301bc248827a80870dd40214057818e1874046404d8652004402683a9004e0a7401a82650712275c099404d84ca0ca41b1804d0d62004401a8389074e025c3c5404d86c60d5c01a804d0b4e015c49b404d86c60f044a4835706c6099407b8011065200d41c483a7053a18b41e0837d014e08542d38a130c2a164402c8f31009a294c19e85230ec9016630a87a31cb21d7c3ee833d144a406a02bc59100ae1e8c798897c80af1d7c19e894a80a335246b1826d1865013e0088363068900d602780350b4e16443418ea31bf60f0402886b712e624d4488897b0bde18441e884010a6a255a028cdf70782252201ac03520e63cba027c3c1009e2542026c5910b4e423a01ac04f006a0f046fd8df70d063a8c49a852d0a6a47740c7806f009a3ca402889091272250c49d893d03122872028c97312a224444ab8f430bde10041e6403580a2186c6fb801107820d5c1a283a9183e4a3c01a80e5046d014634183311e81013e34181be802306ec008404d8c9e06c2022c62102d1010608e82bc807f0dec75e4035865202ca017c0610325009e1d0800d0745006612c8568802b0354118401185760ae4008801389d613b402540118022190435840118576011c2d7833106520e441cb801105720ad41e0800d0356094c22f83f300263cd44538539183e009a009cf35114e194c70f834e80230aec79d80470b5e2a02006c39b1d6624d4006814b00263fba007c6230479003601f839b073a0e5402780110266439400a800f1afa412c659823d04ea1b8c13e804106a20a8c61a8d2b23362fc400c9209019a003200ad1a30099004600a82ad0026039c0d18e8d005e00d40088691244d00d61e090ec80230054151839b0022015c0214011805e004c746801505460ab41ca85bb1d9a004409388b6805f039c00984bd002a0a8c154804f07360e741ca86b100b237345928044802b004c017804f073a0e546be839b0002013c01f839b073a0e5400a806505ae245a00ac03f05ae04e4028804f072a0b1402d8071002a073437c86e31a5600940d281f11f6232cc035870b0e1a1cbc3ad81b9064608ac01a856e802b0b5c09c8d4b002a07ac8d18cd5155a1c343ad8323006a248a038cecd1bfa005436c900e80d70b5c14c8aad0486382c2c48763056a37a4501405b809e0e6c1ce839500c90146027839b073a0e54028805b002222b4032c1cf00d6005202dc013005f3f04333802e80af0e6c1ce8d850482375a028c04f073a0e546be404f8736039c1ce8395009e014402b800100b6468c7d8801f020603041a78d3f199e30ac19b82711211016e1ca839d0736013c028805719e2328a02bc6e31bfa439476685a480a30e6c00082a305520e6c1ce8b250546013c01f839d00a20b6c691804123ae34fc01283091f62328a028c2a307360e741ca80570d86014447990e51d2e475c8cd8d2304662f9202bc39b0546004c4918f671f7637ec00480a1183d013e01f839b073a0e54182804f0546004416b805700b604cc8728e9723ae466c4798c8f04662ec202dc39d0736013c009805b1ece37ec6fc865305f60176004827680b70e741cd803f00220b5c028804f05520a8c5924057a346403c0358e971eca014648b837b1245013e01f804f05ae0042027c303060a0e6c1ce8395009e04cc87289150dc6248c80191a31929013e1cd839d072a01441bc8ed71d9a24146fe804e80a30e6c1ce8395122e073c027c06b1b7500fe01f801301ce2c4a020c6f90546439a01fc39518e2311c1ce8282805f0e6c6f38eb503c500560178cb28027067c0ba8395002a01043f0839b033e046c07f834f0026013c01281db00a209cc272913d073a3dbc02b800f014600fc02ccd7d1b42) (ReplayFast.packedGroup 6 0x1b7482f864b00c6057407e849a803718a41c287090035007602a801d1ed214cc0598535015a186c75581590a26097405180eb0152021c00d80ab0f621b443b187a7143a02848ce805a803b09dc02c80610c3648fc059804900de00d4028801d099a3e8c09e80a100560f6c43280ac80c3012403086891e3a133c015c535005501860248dc51305016630d923f0092016401a877680b3012402c8ea3006a007202cc61b247e01243418689003a00ac14a85a080930cec059827700c227dc2968e6d1be61bf4286800b0d121214056804901420fbc07e9017048a0f1402c4091815a029c00c80ef015a024404980a7016603b433184e71cce19143ef80a10f1a1a147cf82d4812303b405380b3003202b40778e670fbe1e9c04880a114920222077c05111ba1f7c3c680890bd2167c2e440ed8c5a14e486040eb870a18a400d40e98c42006a036c21700d9039e1c180e280f30e34003405580163efa00dc0e300de1b5c34586830036008e028809f016602b4240808880371b6c36b868301c601e407186d70d061b6c00680231f823a3400d80550011038e286852d0b7d03867c387d31f09002e1c1800b20da14b4005c00b0151003e00783f480bb035413b400f9bfa003a005c0e70d06002c002805c8017194c07086890d06002c7d080e28017039c341800b0045039e86e865301c23d9c344868301c7027c02880a1011a2eb405540e187063eba04ec61f0bf2085c04e835c81bf05e424d40d981ca035e1fc8046803300647a440d580320502016c0190059034e00c81808163006405840d180322e42067c019087d033600c8c1e8197006453040c980322742063c01906c1031600c8a22818300644df40b98032205a05ac019102502ce00c8960815b00644ab40ab80322442054c0191269029e00c8986814700644a440a1803225ea04fc0191301026e00c8374812f0064490409380322542046c0191201022e00c8600811300644b940838cf640aa030c0610249020600c83bc80f7006490d400586c60012036c61f032e3862033cda11b4a150468040638c4e14d40b18089151a0fb4579405f8cee3ae47998ea680b32fd468140578fbe17b4846405180322612025c2491aa5012615b8e6c8083017c028402f8082327c65084a3193900ae7b38285252204f43ea8f7515e500665e8827700320f0407840198a763f4428c8058802b3d4406f828100ad0016163800505f6082c0068393053638d2002c2c7000a0c941b6804905f2154c0de810a800b00140a581ab1e39001600a800502921bd428681ab004e0ea403181130c7218fc0b6400580960b1c747802b005e005429c831b039613dc888806704ee123c002821d0752379417883cf00da0064035817f1a1501b641c822d1205012e232846108be012408c804a80930b1c7e0836c805f0b1c1c18e7f09c6009c69a8d5d0bc60c9c0259049050d00ae01782c700560d4c0248aed12b6070407282e30e6500be163802b005e03a407280eb06d60d4c1fa820b05e208b4480402f80920b1c01583531c9a0054017832506da2bc45378f1d05921184088402f80920b1c01583531c9a19ac00a804b07e60fb426084f5092900ae02482c70bc6089c10d8225005e03ac03d804b038a412417c82ff00560e4407e84e2805f0b1c2ee85d7009201b4040802f01d20e4c02582e923fd00be163866b1eaa1a342ee85d7010200bc15891fe81030fec321406d809201b40d58f1d074901b6024806d208e068c0a4802680bf09bc60d826b1845012600a83270266052c1d4804904ed013e8e8808908221302017c02f065a2bc40a5804e805f0ca40178015041e1ac2017c0e9009d00561fc82c7002a0bec0aa82ff040a012c074820a802b0fe431682c70cd60b4c0a780830102121c045804b05c606ac61080cb01d203944f1848b022e05cc0e8838721a202341a991fd1d6a3f3c76d802f036643c417882771a5e2e6c5dc8bc3087e32dc4078c111b52017c0988c2d226200541838bd4811b178c11382250599022e1638f1b06d9020e03d825281033c6c027407b84123942029c50704ed000e0a88002808701c435840318ba242e2001c0030086116c8bf80310391010e00187e107320b24629401fa1ca02e2001c00300620e6469380e105920724054801f023605da001c03106660e64001807b07260034040808300a6010c5cc901323e2028c4f94083a1aa3df2040c399001a0964029804380f60502018c04300f600c2021c39900021f840ff8fc1040a01b41cc8393010239c402181411c9215346ef4081801a466c8bf915f035e146c10d8217010500c619781ff00da0e641c9800d01021fcc01891130002020e64888ac81030ccc1cc8e710282000203dc39907820ccc89e8fc080a70e64000403187320e4c00682051f8207fc14786950002391460f400380a60e4c0068003044201f4199803100f60a3203ec06d0881000e65d800d072601f49408fc101b64a7c001828d03be390c34282ee80fb00343f0839300720004021cc1f0a22314a018c00d072600e419983c101b600c40298d7f0442010a029c333001a0e4c01c808280630ccc006839300720f0403d804280070e4c0068333051e014c03d80db0096000c65d91a10796077a001c2c90666022c10b82a300620e4c53e80db0096000c12c8b9912a9000e04086470006)) (q (ReplayFast.packedGroup 6 0xaac05e81088047137400c401b8032137400e806f004602ac00c801b0d4e0c4405180a9058a002c053837b0cf602cc2918e5b0fba1d5418581cd00f63b8c29c8da480470064273801b0652025c00c869f0d4a028c054802f00460232017c02f0032006c19482a301b200e2017c01b0652025c00c869f0d4a1a9c051800b01520e5c26e8023011a4aac04f83f9008e03b405e8a3a8047002c053837b08c6022200dc0a30016029c054837b0032009c1ab84dd0166006c055801d00de148c011808d23ca00969528ec9013e1f8c2e082d90141008e15183a7097a054c7468fc1031a037461e401d89ce006200dc2c50016020c053401980463cec011801906ee006c00580a701520dec1bf80a30156088400e8031180e076200ec0190016029c054837b014600741bf80ab00461a1c1bb801b014200940e68578804b088401283fd06aa013c14640258d0e193c35484c507e23e0a011c0190036002c05380b3004601bc291802f0652430c054837b06fe028c05580251f423a5c6038c9709ea047a018c0111d39009600c800b014e00bc054837f01560dec05182210652025c160831106ee006c1ab839706ca02343318031013e3a7404490eb0ea600941da9147093500c60178329012e02a400580a700360284011806f016600641bd80a306ca0234291805f011100be00c8377004e010c04b80fb0d6202cc00580a7004601bc291801b01520dec1bf80a3015608845368355011a3a1c4e38031001a1f848cd9055224e13d46f690a3005e2e8c182883c80631ac42c880b30016029c011806f0a4600641bb801b014219dc03a83a7013e0a6475385ed1365008e00c83770016008c0138043012e00c403a86f5013e011629580908087006400580a706c602a41bd80a2806302a414e809f03420034358859101f600641bb801b0142002c053837b06fe028c055822114da0d540468d7f039a1f143d180890f3a3ae2011c32f066201c404f800b0542024200cc0190cc6008c28692b28047006c01180a90d620ca404b82c10016029c18880a104ee000c01880b3008617043ee8755061601ec3ef878d003201cc094806f008a14e422f809f03fa0222022c06707da0e041c580a306b610a2021c51f0a46070a018ca81004700642d7809f011217a42c8801b00d2027c00589cd014d0066054800b014e006c050860d0cee008c35880fb0b223cec05980190b821f7c3ed87a70ebe1f342bb85751e6202b40e6807b078618ac0188097018209dc85e808d042e0c7c1b782e9086900c60118f3b0166002c053801b01421ac400c85c10b221f7c3d387cd015a18342bb807b0cee15d41e181cd0fb61d7c0228df3081e0b4c315800b089600c47558c0f02124a9c021403189ea429c339811f01fa03d4216863b0116093c01840459be6103c3158dc11ed237c4743908115be18ec16f40198166002c053852305220062011c00b014e006c050860d0cee0c441948331008e025c16080230b221a743518fd50156011402487df0f4e15d41e1822880930cc400580a70036028430686770d9a147c14586b2808b01fc2c8800b014e006c050860d0cee02cc022901b1cbe006417e809e808b002c053860d0fbe1f6c3d3875f0f9a15dc05681cd017a0a940848043811a00d684c80a280470ca404b82c10622002c053801b0142183433b86b50112197c54080b30046027c72f85930fbe1f743d387551fa615d4254830c8047011c00d80a10016029c021806f08de11942918093015a17043c085b480371a1400d8d7a803b02a400580a706ee0dfc07082210155006e7ed80970d0a002c05385910b4e16ac04f80890bd2197c00d80a90cf6007472f87df1dea1cc42b6808d036a271c1b28331008e01dc0728258803b3f6c04b801b01520b0404485ab0b5a164400580a706ee0dfc0558625003a0c44198804700fe1d1480e80db010a0e9404683570c5d007634289c680373f6c04b80a30112197c2d3809f0bd21644342800b014e02a433d837b1cbe1f7c77a856b076a198c06f84948017002c3d3801d013e006c05580a900563e8c01180350a6a03a201ac0a900161e9c00e809f003600ac05540238152002c3d3801d013e006c0558023005702848f380888047007400d808f000e034c1c186d30da2147c005801b003a027c29a8533018602b40cc80930bfe1024095816723c63e6c7558513076e125a005c01b01561d8c005806f01ce028c05487b102b214b4736400b8056147c3b1801b0156007404f82770016028c01180b30a4202b401a86830d12370402880a90142056477840359b8a02b2011c01b015602a419e87b106b605642e68096801700ac28f87cf0016091c04b8f690126007404f801b0156182c1c190bf0dba417c0288023018e02b4050865d0ce21e4416a402b8a76007401580a3001609dc1c186dd08ea00261238f6905ca0022015c53b0f2a00740158545006a014451a80b30a663da41428474806b13243418335031e198c15f86a90b2200d41f886651b8a349405d83d28057007404f850500561a0c719818f0cc602bc05d8495057e1aa47cd8591006b007404f80af0cc61a0c00d80ab138e02a4022831106f23f54050402b80a214143e7801d013e014c049919f01661824044401b8c52006c0058e7a803703ac29b801b0c52007404f82e7070a038c29a840f1b82) (ReplayFast.packedGroup 5 0x940558615003e1b3400887de803f002c1c4806f014e147c29181cb016638240ec40118046004c169805d0112006c5b1873d1dea008c046800f0026009405582110016029c30a801900220fe400e86b50be2370c11c878f0832024c237801e804b02a4160862d011a0ddc00580a7016a02e4132838101460314044821323ca1e6c0db85f10ec61d8477a873d0ea2370c7a38235145a0f9c0fb83150e99008e00c84dd004600442fc8f230142006c00e806f001e002c05980250126116403680b0804b002c05383770a4617043ef877f0b6a02b4207824d0819008e00e806f001e0ddc00c84c90016029c04f80230166148c012809300a611ea012c01900360074019801309da13ac03b827706b6028c10d8f2b014a007e02384bd0751006e00982d3003a01bc00783770032132400580a706ae13741c680b30cf2148c00d836504ee028c3dd80ab0152007c04f803f02b23aac067847a803f085c18f809d04f2187c7779254803702cc169806f0036007c1c0809a803f02a4160800b014e02cc291867907160ddc35a80ab0c2a1b343ef87dd0fb61e9c3aa82d9014201ec0c1830f09521efc044401b811a01bc1bb800b014e027c47280790fb6034c3af83810069004e0078097003602ac026801306de034c03c401384ee025c00d80ab009a0ca400c8033003e0d14009802d016e04cc101804b05e9004e15782b30025007e00e878b0031006e00780a904ca0304194801d00de0ddc00c800b014e09dc26e84ed09d602cc291801b1e3a0d2200dc00b014e023406880252179003e00c84e70036006400f8097001e1a9c0138365011a1a8434d8591004602cc054800b014e00c41d384bd01ba00bc76985a7011206b4055807b24d6343a017c00b013e03b4003802f01a500c6037800b014e0a64008809f0c0e015c472401f86520d8c013400f8016029c01c80ab0c2a00c400c801b00463f1405980a90cf6007403785230d9a1f7c3c6801f05320044006809f012a024c17280651d561a7c007401f804602cc00580a7003a01bc291801b01520b041698039015600c400c8041000e010c069832f01b20d9400f40418cf6185436687dd0eaa0fe4276804306220cbc023830b184211940e685390081010e3c583a680730064273801b0062008c059800b014e006403785231b4a14e401784bd01ae0d041d340318032006c0118fc5016602a419a800b014e0dfc05580c10442025c01c80110586187c12d8ed307f200c43018089060201bc0468eef017a04b40db8523008e347c1828c8c8073027c00d80a90016029c1bf80ab0032008c01c802f01ae0d0427384bd074d00e60058090805f))) (q (q (ReplayFast.packedGroup 4 0x264006809704ee02a400c8051062e2fc41bf80ab17ca451c0018023149a226427a806a800f003420b8089000e171c20080ad005a00bc13b808d001e02647e78381012e00dc22a88ba800f02242f784170152006400385d10bae009c046801106ee0dfc7d380ab012e00dc01a81b7200e004c5e74011800e009c04685d10112157c0148335003202a433d8dbf015603041c081910069001e044855f0052001c00c80a90cf61ad40058039015618541bf801121560d9410d825f23ea1f7c88986f90f1e09a41338c1c808702843428050808337cc0484005800a027a00ac015013d00fe235809e8073078404f40298052027a01aced3013d00ce195809e806317cc04f402f849a027a016c61d013d009e2fc809e804b17dc04f4023841201f200fc0cb003100761b2815a8037181c00740198016029a009c09904ed00460538615001f003c055800b014e02a41bf800d01020234028866f1cba1f743a88277000a025c06a8a770111003e055800b014e02a41bf800d011a0144337809f01a6397c2f689fa801b002c0538019001e0ddc00982d30036008c0468011013e181c2f68033019a0e0405480ab01a619ec86c8211000e39543ef8391001a16443a1878d096648740e6807b1dc602b2008c0230036004c00e800f06ee002c05380a90cf6) (ReplayFast.packedGroup 3 0x62000c0190016001c3038001001e147c00181430089003e0f381cb07020d940074003882e09dc0678007000217ac00c80a90cf63a1410c87df05321dec0018365011a032404c8e6504420e042118421015a00841aa81e71d420ffc1da80bf02120b3c22882cc8007006400380a90cf617ac10c80011d2e02ac064921f0022025a000c0070bd60064054867b02be05840018001003a02ac1bf90ab0fbe1e9c0098097058e00f404491e705a2010a009c0ab000e0046054801906fe19ec85587dd0f06003402891e90111000600182770032001c303800f00023f3c06a400384ee057c20b836506c60d1c1a1808d2416)) (q (ReplayFast.packedGroup 2 0x24c01d80010126006430380a90cf6002c3628003000e050c020400781520d8c04b82c106ca02341ab82770a260024044864b05c1000e0008093000e000c00b8fa0800f000404980190c0e02a433d86c50fbe1e9c00e80070bfe086c00c80a9003a02ac1bf80891fee01940284007815600ac05440038036) (q (ReplayFast.packedGroup 1 0x1d540068051004a0064160865d062e491c2c8803f011201bc2ca8675014202cc01881cd002a0c2c01a837f0155001e00c86c70156088401940038002) (ReplayFast.packedGroup 0 0x4006801e8003000c0008005012d000605480010126000c00387dd0f06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27432 : (runProg 6 (evenMask 217) (s27432,get4 s27432 0) p27432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h79 h91 h96 h104 h106 h109 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s27432 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4044 u62 62) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z5412,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z6894,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,Z5982,Z1163,Z1163⟩,⟨(R (R Z2105 u42 42) u45 45),Z7189,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4919 u15 15) u62 62) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,Z6314,Z1340,Z1340⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z7460 u64 64) u128 128),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3386⟩,⟨⟨Z667,(R (R (R Z5052 u15 15) u62 62) u79 79),Z667,Z667⟩,⟨(R u96 Z1581 96),Z6690,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2648,Z7715,Z2648,Z2648⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5507 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1946 u40 40),Z6978,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u117 Z2843 117)⟩,⟨⟨Z254,(R Z4767 u78 78),Z254,Z254⟩,⟨(R Z1208 u32 32),Z6058,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,Z7245,Z2193,Z2193⟩,Z3092⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4950 u15 15) u62 62) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1419 u32 32),Z6394,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z7520,Z2406,Z2406⟩,Z3446⟩,⟨⟨(R u96 Z804 96),(R Z5176 u62 62),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6744,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2680,(R (R Z7790 u64 64) u128 128),Z2680,Z2680⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4364 u62 62) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,Z5701,Z1107,Z1107⟩,⟨(R u104 Z2007 104),(R (R Z7036 u64 64) u128 128),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u104 Z2904 104)⟩,⟨⟨(R Z328 u79 79),(R Z4846 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),Z6142,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u105 105),(R (R Z7306 u64 64) u128 128),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,Z6486,Z1475,Z1475⟩,⟨Z2461,Z7588,Z2461,Z2461⟩,Z3539⟩,⟨⟨Z901,(R Z5233 u62 62),Z901,Z901⟩,⟨(R Z1761 u114 114),Z6782,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u53 Z2724 53),Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4652 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R (R Z5858 u62 62) u114 114),Z1127,Z1127⟩,⟨(R u104 Z2064 104),(R (R Z7117 u64 64) u128 128),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z371 68),(R Z4894 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,Z6226,Z1313,Z1313⟩,⟨Z2274,Z7400,Z2274,Z2274⟩,Z3339⟩,⟨⟨(R u109 Z645 109),(R (R (R Z5027 u15 15) u62 62) u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1526 u32 32) u62 62),Z6562,(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7656,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨(R Z968 u91 91),(R Z5322 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),Z6835,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2748 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4080 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1013 68),(R Z5417 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6916 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,Z6002,Z1169,Z1169⟩,⟨(R u106 Z2176 106),Z7198,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z3036 121)⟩,⟨⟨Z440,(R (R Z4923 u15 15) u79 79),Z440,Z440⟩,⟨Z1358,Z6334,Z1358,Z1358⟩,⟨(R (R Z2370 u42 42) u45 45),(R (R Z7485 u64 64) u128 128),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3415⟩,⟨⟨Z671,(R Z5058 u91 91),Z671,Z671⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6706 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2660,Z7745,Z2660,Z2660⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4180,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5576 u114 114),Z1070,Z1070⟩,⟨Z1959,Z6988,Z1959,Z1959⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z276 u78 78),(R Z4780 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1213 96),Z6086,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2204,Z7252,Z2204,Z2204⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4955 u15 15) u79 79) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1433 96),Z6414,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2428 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R Z5190 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6748,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2699,Z7799,Z2699,Z2699⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4492 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5741 u62 62) u114 114),Z1114,Z1114⟩,⟨(R u104 Z2011 104),Z7053,(R u104 Z2011 104),(R u104 Z2011 104)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z333 u79 79),(R Z4871 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),Z6162,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R (R Z7342 u64 64) u128 128),Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,Z6493,Z1485,Z1485⟩,⟨(R (R Z2480 u40 40) u64 64),Z7602,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3546⟩,⟨⟨(R Z915 u114 114),(R Z5283 u62 62),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1789,(R (R Z6792 u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2729 53),Z3859⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4683 u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1132,(R Z5864 u62 62),Z1132,Z1132⟩,⟨(R u104 Z2068 104),(R (R Z7127 u64 64) u128 128),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4898 u78 78),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1319,Z6246,Z1319,Z1319⟩,⟨(R u106 Z2281 106),(R (R Z7422 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3353⟩,⟨⟨Z655,(R (R Z5039 u15 15) u79 79),Z655,Z655⟩,⟨Z1531,Z6594,Z1531,Z1531⟩,⟨Z2576,(R (R Z7672 u64 64) u128 128),Z2576,Z2576⟩,Z3613⟩,⟨⟨(R u4 Z976 4),(R Z5371 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z6844,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2754 53),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4112 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5430 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z6942,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z219 65),(R Z4752 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,Z6022,Z1178,Z1178⟩,⟨(R u106 Z2181 106),Z7217,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3052⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4935 u15 15) u62 62) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1394,Z6350,Z1394,Z1394⟩,⟨(R u109 Z2377 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3422⟩,⟨⟨Z773,Z5084,Z773,Z773⟩,⟨(R u96 Z1637 96),Z6719,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2666,(R (R Z7753 u64 64) u128 128),Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4248 u62 62),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z5585,Z1090,Z1090⟩,⟨(R u104 Z1965 104),Z7005,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R Z2881 u64 64)⟩,⟨⟨Z281,(R Z4796 u78 78),Z281,Z281⟩,⟨Z1221,Z6102,Z1221,Z1221⟩,⟨Z2222,Z7262,Z2222,Z2222⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1439 96),Z6438,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u109 Z2438 109),Z7574,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3495⟩,⟨⟨(R u65 Z851 65),Z5194,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z6763 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2710,(R (R Z7845 u64 64) u128 128),Z2710,Z2710⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4546 u62 62),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1118,Z5808,Z1118,Z1118⟩,⟨Z2021,Z7066,Z2021,Z2021⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z340 4),(R Z4885 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),Z6182,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2264 u42 42),Z7358,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3256⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5000 u15 15) u62 62) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u125 125),Z6518,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2487,(R (R Z7631 u64 64) u128 128),Z2487,Z2487⟩,Z3566⟩,⟨⟨Z938,(R Z5305 u62 62),Z938,Z938⟩,⟨Z1808,Z6808,Z1808,Z1808⟩,(R u117 Z2737 117),Z3866⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4724 u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R Z5871 u62 62),Z1146,Z1146⟩,⟨(R u104 Z2073 104),(R (R Z7144 u64 64) u128 128),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4903 u62 62) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z6278,Z1328,Z1328⟩,⟨Z2293,Z7430,Z2293,Z2293⟩,Z3372⟩,⟨⟨Z659,(R (R (R Z5044 u15 15) u79 79) u114 114),Z659,Z659⟩,⟨(R u96 Z1539 96),Z6638,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2613,(R (R Z7687 u64 64) u128 128),Z2613,Z2613⟩,Z3637⟩,⟨⟨(R u4 Z984 4),(R Z5403 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2760 53),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R Z5498 u91 91) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6967,Z1931,Z1931⟩,(R u117 Z2833 117)⟩,⟨⟨Z248,(R Z4763 u78 78),Z248,Z248⟩,⟨Z1182,Z6038,Z1182,Z1182⟩,⟨(R u106 (R Z2185 u105 105) 106),(R (R Z7237 u64 64) u128 128),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u106 Z482 106),(R (R Z4945 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1403,Z6366,Z1403,Z1403⟩,⟨(R u106 Z2386 106),(R (R Z7511 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3428⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5113 u62 62),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1644 96),Z6733,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2670,(R (R Z7765 u64 64) u128 128),Z2670,Z2670⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4291 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z5688,Z1101,Z1101⟩,⟨Z1977,(R (R Z7021 u64 64) u128 128),Z1977,Z1977⟩,(R u104 Z2895 104)⟩,⟨⟨(R Z306 u15 15),(R (R Z4824 u62 62) u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1226 96),Z6118,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2233,(R (R Z7291 u64 64) u128 128),Z2233,Z2233⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u4 Z560 4),(R (R Z4967 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z6454,Z1469,Z1469⟩,⟨(R Z2452 u79 79),Z7578,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3505⟩,⟨⟨Z885,(R Z5219 u91 91),Z885,Z885⟩,⟨(R Z1734 u42 42),Z6775,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2716 u114 114),(R (R Z7851 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4604,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R Z5839 u114 114),Z1123,Z1123⟩,⟨(R u104 Z2059 104),Z7078,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2946⟩,⟨⟨(R u68 Z361 68),(R (R Z4890 u78 78) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,Z6206,Z1302,Z1302⟩,⟨(R u106 Z2269 106),(R (R Z7394 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z599,(R (R Z5022 u15 15) u79 79),Z599,Z599⟩,⟨Z1505,Z6542,Z1505,Z1505⟩,⟨(R u104 Z2495 104),(R (R Z7642 u64 64) u128 128),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3585⟩,⟨⟨Z956,(R Z5310 u62 62),Z956,Z956⟩,⟨Z1816,Z6819,Z1816,Z1816⟩,(R u117 Z2742 117),Z3881⟩⟩,⟨⟨⟨Z175,(R (R (R Z4735 u15 15) u78 78) u79 79),Z175,Z175⟩,⟨Z1158,Z5966,Z1158,Z1158⟩,⟨(R u104 Z2079 104),(R (R Z7172 u64 64) u128 128),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z405 1),(R (R Z4914 u15 15) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1336,Z6298,Z1336,Z1336⟩,⟨(R u109 Z2336 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3378⟩,⟨⟨Z663,(R (R Z5048 u15 15) u79 79),Z663,Z663⟩,⟨Z1564,Z6674,Z1564,Z1564⟩,⟨Z2639,(R (R Z7696 u64 64) u128 128),Z2639,Z2639⟩,Z3651⟩,⟨⟨(R u4 Z990 4),(R Z5407 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6879,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2783 117),(R Z4031 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4060 u15 15) u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z5413 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),(R (R Z6900 u64 64) u128 128),(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2806⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,Z5986,Z1164,Z1164⟩,⟨(R u106 Z2173 106),Z7191,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4920 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,Z6318,Z1346,Z1346⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R Z7473 u64 64) u128 128),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3388⟩,⟨⟨Z668,(R (R Z5053 u15 15) u79 79),Z668,Z668⟩,⟨(R u96 Z1583 96),Z6694,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2649,Z7724,Z2649,Z2649⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4132 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R Z5508 u62 62) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u40 40),Z6979,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u117 Z2844 117)⟩,⟨⟨Z264,(R Z4777 u78 78),Z264,Z264⟩,⟨(R u96 Z1210 96),Z6062,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2194,(R (R Z7247 u64 64) u128 128),Z2194,Z2194⟩,Z3093⟩,⟨⟨Z517,(R (R Z4951 u15 15) u79 79),Z517,Z517⟩,⟨(R Z1420 u32 32),(R (R Z6398 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,(R (R Z7521 u64 64) u128 128),Z2407,Z2407⟩,Z3469⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5182 u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6745,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2681,(R (R Z7793 u64 64) u128 128),Z2681,Z2681⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4368 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z5703 u62 62),Z1108,Z1108⟩,⟨(R u104 Z2008 104),Z7038,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R Z2907 u128 128)⟩,⟨⟨(R Z329 u79 79),(R (R Z4847 u62 62) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),Z6150,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u105 105),(R (R Z7319 u64 64) u128 128),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3211⟩,⟨⟨(R u68 Z574 68),(R (R Z4974 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R (R Z6489 u64 64) u128 128),Z1476,Z1476⟩,⟨Z2467,Z7593,Z2467,Z2467⟩,Z3540⟩,⟨⟨Z911,Z5234,Z911,Z911⟩,⟨Z1765,Z6783,Z1765,Z1765⟩,(R u53 Z2725 53),Z3839⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4656,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R Z5859 u114 114),Z1128,Z1128⟩,⟨(R u104 Z2065 104),Z7118,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z372 68),(R Z4895 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R (R Z6230 u64 64) u128 128),Z1315,Z1315⟩,⟨Z2276,Z7414,Z2276,Z2276⟩,Z3341⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5036 u15 15) u79 79) u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),(R (R Z6565 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7657,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨(R Z969 u91 91),(R Z5326 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),Z6836,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2751 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4096 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z5424 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R (R Z6931 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,Z6010,Z1172,Z1172⟩,⟨(R u106 Z2177 106),(R (R Z7201 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z461,(R (R Z4930 u15 15) u79 79),Z461,Z461⟩,⟨Z1363,Z6338,Z1363,Z1363⟩,⟨(R (R (R Z2371 u42 42) u45 45) u62 62),(R (R Z7487 u64 64) u128 128),(R (R (R Z2371 u42 42) u45 45) u62 62),(R (R (R Z2371 u42 42) u45 45) u62 62)⟩,Z3417⟩,⟨⟨Z672,Z5059,Z672,Z672⟩,⟨(R u96 Z1633 96),(R (R Z6710 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2661,(R (R Z7747 u64 64) u128 128),Z2661,Z2661⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5582 u62 62),Z1076,Z1076⟩,⟨(R u104 Z1961 104),(R (R Z6991 u64 64) u128 128),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u117 Z2848 117)⟩,⟨⟨Z277,(R Z4781 u78 78),Z277,Z277⟩,⟨(R u96 Z1216 96),Z6090,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2207,Z7253,Z2207,Z2207⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4957 u15 15) u79 79) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1435,Z6422,Z1435,Z1435⟩,⟨(R u109 Z2429 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3488⟩,⟨⟨(R u65 Z843 65),Z5191,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,⟨Z2700,Z7824,Z2700,Z2700⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4496,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z5745 u62 62),Z1115,Z1115⟩,⟨(R u104 Z2012 104),Z7057,(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R u121 Z2930 121)⟩,⟨⟨Z334,(R (R Z4874 u62 62) u78 78),Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z6166 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z7343,Z2247,Z2247⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z4978 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,Z6494,Z1487,Z1487⟩,⟨(R u104 Z2482 104),(R (R Z7604 u64 64) u128 128),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3547⟩,⟨⟨(R Z916 u114 114),Z5297,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1797,Z6798,Z1797,Z1797⟩,(R u53 Z2732 53),Z3860⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4704 u62 62),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,Z5865,Z1134,Z1134⟩,⟨(R u104 Z2070 104),Z7128,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4899 u62 62) u78 78),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1320,Z6254,Z1320,Z1320⟩,⟨(R u106 Z2282 106),Z7423,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3355⟩,⟨⟨Z656,(R (R (R Z5040 u15 15) u62 62) u79 79),Z656,Z656⟩,⟨Z1533,(R (R Z6598 u64 64) u128 128),Z1533,Z1533⟩,⟨Z2581,(R (R Z7681 u64 64) u128 128),Z2581,Z2581⟩,Z3620⟩,⟨⟨(R u4 Z978 4),(R Z5388 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6845,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2756 53),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4113 u15 15) u62 62) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5476 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6945 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2820 53)⟩,⟨⟨Z225,(R Z4756 u78 78),Z225,Z225⟩,⟨Z1179,(R (R Z6026 u64 64) u128 128),Z1179,Z1179⟩,⟨(R u106 Z2182 106),Z7220,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3072⟩,⟨⟨Z469,(R (R Z4936 u15 15) u79 79),Z469,Z469⟩,⟨Z1396,Z6354,Z1396,Z1396⟩,⟨(R u109 (R u106 Z2379 106) 109),Z7501,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3424⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5086 u62 62),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1638 96),Z6721,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2667,Z7760,Z2667,Z2667⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4250,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R Z5586 u62 62),Z1093,Z1093⟩,⟨(R u104 Z1966 104),Z7006,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z2883 u40 40) u64 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z4797 u62 62) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1222 96),Z6106,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2223,(R (R Z7264 u64 64) u128 128),Z2223,Z2223⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1444 u91 91),Z6442,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u109 Z2439 109),Z7575,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3498⟩,⟨⟨Z859,(R Z5206 u62 62),Z859,Z859⟩,⟨(R Z1706 u105 105),Z6764,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2713 u114 114),(R (R Z7847 u64 64) u128 128),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4548 u62 62),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1119,(R Z5809 u62 62),Z1119,Z1119⟩,⟨Z2029,(R (R Z7067 u64 64) u128 128),Z2029,Z2029⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z345 4),(R Z4886 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z6190,Z1288,Z1288⟩,⟨(R Z2266 u42 42),(R (R Z7361 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3257⟩,⟨⟨(R u68 Z590 68),(R (R Z5003 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u125 125),Z6522,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u104 Z2489 104),(R (R Z7632 u64 64) u128 128),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3568⟩,⟨⟨Z940,Z5306,Z940,Z940⟩,⟨Z1813,Z6809,Z1813,Z1813⟩,(R u117 Z2738 117),Z3868⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4732 u62 62),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z5954,Z1151,Z1151⟩,⟨(R u104 Z2076 104),(R (R Z7157 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4905 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,Z6286,Z1329,Z1329⟩,⟨(R u109 Z2323 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩,⟨⟨Z660,(R (R (R (R Z5045 u15 15) u62 62) u79 79) u114 114),Z660,Z660⟩,⟨(R u96 Z1541 96),Z6642,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2623,Z7688,Z2623,Z2623⟩,Z3641⟩,⟨⟨(R u4 Z986 4),(R Z5404 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6865,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u53 Z2763 53),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4118 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z5502 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6968,Z1942,Z1942⟩,(R u117 Z2834 117)⟩,⟨⟨Z249,(R Z4764 u78 78),Z249,Z249⟩,⟨Z1186,Z6042,Z1186,Z1186⟩,⟨(R u106 (R Z2186 u105 105) 106),Z7238,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3086⟩,⟨⟨(R Z487 u78 78),(R (R Z4947 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1404,Z6382,Z1404,Z1404⟩,⟨Z2388,Z7513,Z2388,Z2388⟩,Z3430⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5114,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),Z6734,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2671,Z7766,Z2671,Z2671⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4303,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R Z5691 u62 62),Z1103,Z1103⟩,⟨Z1995,(R (R Z7030 u64 64) u128 128),Z1995,Z1995⟩,(R u104 Z2897 104)⟩,⟨⟨Z310,(R Z4825 u78 78),Z310,Z310⟩,⟨(R u96 Z1228 96),Z6122,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2234,(R (R Z7292 u64 64) u128 128),Z2234,Z2234⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4968 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,Z6474,Z1470,Z1470⟩,⟨Z2454,Z7584,Z2454,Z2454⟩,Z3527⟩,⟨⟨Z887,(R (R Z5220 u62 62) u91 91),Z887,Z887⟩,⟨(R Z1736 u42 42),Z6777,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2717,Z3829⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4612,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,Z5843,Z1124,Z1124⟩,⟨(R u104 Z2060 104),(R (R Z7081 u64 64) u128 128),(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4891 u78 78) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,Z6214,Z1305,Z1305⟩,⟨(R u106 Z2270 106),(R (R Z7396 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z605,(R (R (R Z5023 u15 15) u79 79) u114 114),Z605,Z605⟩,⟨Z1506,Z6550,Z1506,Z1506⟩,⟨(R u104 Z2498 104),Z7648,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3586⟩,⟨⟨(R Z964 u91 91),Z5311,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,Z6825,Z1817,Z1817⟩,(R u117 Z2744 117),Z3882⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z5970,Z1160,Z1160⟩,⟨(R u104 Z2080 104),Z7175,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,Z6302,Z1337,Z1337⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z7449,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3382⟩,⟨⟨Z664,(R (R (R Z5049 u15 15) u62 62) u79 79),Z664,Z664⟩,⟨Z1566,Z6678,Z1566,Z1566⟩,⟨Z2645,Z7702,Z2645,Z2645⟩,Z3675⟩,⟨⟨(R u68 Z999 68),Z5408,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z6880 u64 64) u128 128),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2787 117),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5414,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z6903,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,Z5990,Z1165,Z1165⟩,⟨(R u106 Z2174 106),Z7193,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4921 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z6322,Z1347,Z1347⟩,⟨Z2348,(R (R Z7482 u64 64) u128 128),Z2348,Z2348⟩,Z3412⟩,⟨⟨Z669,(R (R (R Z5054 u15 15) u62 62) u79 79),Z669,Z669⟩,⟨(R u96 Z1588 96),(R (R Z6698 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2658,(R (R Z7726 u64 64) u128 128),Z2658,Z2658⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5557 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u40 40),(R (R Z6981 u64 64) u128 128),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u117 Z2845 117)⟩,⟨⟨Z270,(R (R Z4778 u78 78) u114 114),Z270,Z270⟩,⟨Z1211,Z6074,Z1211,Z1211⟩,⟨Z2196,Z7248,Z2196,Z2196⟩,Z3094⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4952 u15 15) u79 79) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),Z6402,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2409,Z7522,Z2409,Z2409⟩,Z3470⟩,⟨⟨Z811,Z5186,Z811,Z811⟩,⟨(R (R u96 Z1656 96) u128 128),Z6746,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2684,(R (R Z7795 u64 64) u128 128),Z2684,Z2684⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4412,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,Z5706,Z1110,Z1110⟩,⟨(R u104 Z2009 104),Z7042,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u57 Z2920 57)⟩,⟨⟨Z330,(R Z4854 u78 78),Z330,Z330⟩,⟨(R u57 Z1248 57),Z6154,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u105 105),Z7323,(R Z2239 u105 105),(R Z2239 u105 105)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R Z4975 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,(R (R Z6490 u64 64) u128 128),Z1479,Z1479⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7596 u64 64) u128 128),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3543⟩,⟨⟨(R Z913 u114 114),(R Z5256 u62 62),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1782,Z6789,Z1782,Z1782⟩,(R u53 Z2726 53),Z3841⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4674 u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R Z5861 u114 114),Z1129,Z1129⟩,⟨(R u104 Z2066 104),Z7119,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4896 u62 62) u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1316,Z6234,Z1316,Z1316⟩,⟨(R u106 Z2279 106),Z7418,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3351⟩,⟨⟨Z653,(R (R Z5037 u15 15) u79 79),Z653,Z653⟩,⟨(R u96 Z1528 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7659 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨Z970,(R Z5338 u62 62),Z970,Z970⟩,⟨(R u4 Z1833 4),(R (R Z6838 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u117 Z2752 117) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R Z5428 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z6934,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z214 65),(R (R (R (R Z4749 u15 15) u62 62) u78 78) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,Z6014,Z1176,Z1176⟩,⟨(R u106 Z2178 106),Z7212,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z462 u42 42),(R (R Z4933 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1364,Z6342,Z1364,Z1364⟩,⟨(R u109 (R u106 Z2375 106) 109),(R (R Z7488 u64 64) u128 128),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,Z3418⟩,⟨⟨Z758,Z5072,Z758,Z758⟩,⟨(R u96 Z1634 96),Z6714,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2662,Z7749,Z2662,Z2662⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4188,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z5583,Z1087,Z1087⟩,⟨(R u104 Z1962 104),Z6997,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2859⟩,⟨⟨(R Z279 u78 78),(R (R Z4782 u62 62) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1217 96),Z6094,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,Z7254,Z2220,Z2220⟩,(R Z3101 u128 128)⟩,⟨⟨Z546,(R (R (R Z4959 u15 15) u79 79) u91 91),Z546,Z546⟩,⟨Z1436,Z6430,Z1436,Z1436⟩,⟨(R u109 Z2430 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3491⟩,⟨⟨(R u65 Z845 65),(R Z5192 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6754,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2701,(R (R Z7826 u64 64) u128 128),Z2701,Z2701⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4504,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z5748 u62 62),Z1116,Z1116⟩,⟨(R u104 Z2013 104),Z7058,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z4883 u78 78) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z6170,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z7349,Z2248,Z2248⟩,Z3237⟩,⟨⟨(R u68 Z586 68),(R (R Z4995 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u125 125),Z6498,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2484,(R (R Z7626 u64 64) u128 128),Z2484,Z2484⟩,Z3550⟩,⟨⟨Z917,(R (R Z5301 u62 62) u114 114),Z917,Z917⟩,⟨Z1799,Z6803,Z1799,Z1799⟩,(R u53 Z2735 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4706,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z5867,Z1135,Z1135⟩,⟨(R u104 Z2071 104),Z7133,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2999⟩,⟨⟨Z387,(R (R Z4901 u62 62) u78 78),Z387,Z387⟩,⟨Z1325,Z6266,Z1325,Z1325⟩,⟨(R u106 Z2284 106),Z7424,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3357⟩,⟨⟨Z657,(R (R Z5041 u15 15) u79 79),Z657,Z657⟩,⟨Z1535,(R (R Z6626 u64 64) u128 128),Z1535,Z1535⟩,⟨Z2582,(R (R Z7684 u64 64) u128 128),Z2582,Z2582⟩,Z3632⟩,⟨⟨(R u4 Z980 4),Z5398,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6846,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2757 53),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R Z5492 u62 62) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6952,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2821 53)⟩,⟨⟨Z228,(R Z4757 u78 78),Z228,Z228⟩,⟨Z1180,Z6030,Z1180,Z1180⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R Z7226 u64 64) u128 128),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u106 Z470 106),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1397,Z6358,Z1397,Z1397⟩,⟨(R u109 (R u106 Z2380 106) 109),Z7508,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3425⟩,⟨⟨(R Z780 u15 15),(R Z5088 u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1640 96),(R (R Z6730 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2668,(R (R Z7762 u64 64) u128 128),Z2668,Z2668⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4252,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z5661 u62 62),Z1098,Z1098⟩,⟨Z1970,(R (R Z7008 u64 64) u128 128),Z1970,Z1970⟩,(R u104 Z2891 104)⟩,⟨⟨(R Z303 u15 15),(R (R Z4810 u78 78) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1223 96),Z6110,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2224,(R (R Z7286 u64 64) u128 128),Z2224,Z2224⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R (R Z6446 u64 64) u128 128),Z1447,Z1447⟩,⟨(R u109 Z2441 109),Z7576,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3501⟩,⟨⟨Z864,Z5207,Z864,Z864⟩,⟨Z1712,Z6768,Z1712,Z1712⟩,⟨(R Z2714 u114 114),(R (R Z7848 u64 64) u128 128),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4596,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,Z5811,Z1121,Z1121⟩,⟨(R u104 Z2057 104),Z7071,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4887 u62 62) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z6194,Z1299,Z1299⟩,⟨Z2267,(R (R Z7369 u64 64) u128 128),Z2267,Z2267⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u68 Z592 68),(R (R Z5005 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u125 125),(R (R Z6530 u64 64) u128 128),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u104 Z2491 104),Z7639,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3575⟩,⟨⟨Z947,(R Z5308 u62 62),Z947,Z947⟩,⟨Z1814,Z6814,Z1814,Z1814⟩,(R u117 Z2740 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,Z5958,Z1156,Z1156⟩,⟨(R u104 Z2077 104),(R (R Z7166 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1331,(R (R Z6290 u64 64) u128 128),Z1331,Z1331⟩,⟨(R u109 Z2325 109),Z7439,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩,⟨⟨Z661,(R (R (R Z5046 u15 15) u79 79) u114 114),Z661,Z661⟩,⟨(R Z1551 u78 78),Z6646,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2634,Z7690,Z2634,Z2634⟩,Z3642⟩,⟨⟨(R u4 Z987 4),(R Z5405 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2781 117),(R (R Z4027 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4120 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R Z5505 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1944,(R (R Z6970 u64 64) u128 128),Z1944,Z1944⟩,(R u117 Z2835 117)⟩,⟨⟨Z250,(R Z4765 u78 78),Z250,Z250⟩,⟨(R Z1203 u32 32),Z6046,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z7241,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,Z3087⟩,⟨⟨Z493,(R (R Z4948 u15 15) u79 79),Z493,Z493⟩,⟨Z1409,Z6386,Z1409,Z1409⟩,⟨(R u106 Z2391 106),Z7518,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3441⟩,⟨⟨(R Z784 u32 32),(R Z5146 u62 62),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1649 96),Z6737,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2675,(R (R Z7767 u64 64) u128 128),Z2675,Z2675⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z4309,Z88,Z88⟩,⟨Z1104,(R (R Z5696 u62 62) u114 114),Z1104,Z1104⟩,⟨(R Z1998 u40 40),(R (R Z7033 u64 64) u128 128),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2898⟩,⟨⟨Z317,(R (R Z4843 u78 78) u114 114),Z317,Z317⟩,⟨Z1231,Z6126,Z1231,Z1231⟩,⟨Z2235,Z7296,Z2235,Z2235⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4970 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,Z6478,Z1473,Z1473⟩,⟨Z2455,Z7586,Z2455,Z2455⟩,Z3531⟩,⟨⟨Z892,Z5228,Z892,Z892⟩,⟨(R u106 Z1743 106),(R (R Z6778 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2718 u114 114),Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4616 u62 62),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z5855 u62 62) u114 114),Z1125,Z1125⟩,⟨(R u104 Z2061 104),Z7086,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4892 u62 62) u78 78) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,Z6218,Z1310,Z1310⟩,⟨(R u106 Z2271 106),(R (R Z7397 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z5024 u15 15) u79 79),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1508,Z6554,Z1508,Z1508⟩,⟨(R Z2503 u128 128),Z7649,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3589⟩,⟨⟨Z966,(R Z5312 u62 62),Z966,Z966⟩,⟨Z1818,(R (R Z6828 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2745 117),Z3883⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,Z5974,Z1161,Z1161⟩,⟨(R u104 Z2081 104),Z7179,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4916 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,Z6306,Z1338,Z1338⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z7451,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3384⟩,⟨⟨Z665,(R (R Z5050 u15 15) u79 79),Z665,Z665⟩,⟨Z1568,Z6682,Z1568,Z1568⟩,⟨Z2646,(R (R Z7704 u64 64) u128 128),Z2646,Z2646⟩,Z3683⟩,⟨⟨(R u68 Z1002 68),Z5409,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R (R Z6882 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2788 117),(R Z4035 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4068 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5416,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z6910,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z208 65),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1166,Z5994,Z1166,Z1166⟩,⟨(R u106 Z2175 106),Z7197,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z436 u105 105),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1349,Z6330,Z1349,Z1349⟩,⟨Z2363,Z7484,Z2363,Z2363⟩,Z3413⟩,⟨⟨Z670,(R (R (R Z5056 u15 15) u62 62) u79 79),Z670,Z670⟩,⟨Z1594,Z6702,Z1594,Z1594⟩,⟨Z2659,(R (R Z7729 u64 64) u128 128),Z2659,Z2659⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z5571,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z1954 104),Z6985,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z275 u78 78),(R Z4779 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1212,Z6082,Z1212,Z1212⟩,⟨Z2198,Z7250,Z2198,Z2198⟩,Z3098⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4954 u15 15) u79 79) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1432 96),Z6410,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2418,Z7528,Z2418,Z2418⟩,Z3471⟩,⟨⟨(R u1 Z814 1),Z5189,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6747 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2697,(R (R Z7796 u64 64) u128 128),Z2697,Z2697⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4416 u62 62),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z5736 u62 62),Z1113,Z1113⟩,⟨(R u104 Z2010 104),(R (R Z7052 u64 64) u128 128),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z332 u79 79),(R (R Z4857 u62 62) u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),Z6158,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u105 105),(R (R Z7331 u64 64) u128 128),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z4976 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,(R (R Z6491 u64 64) u128 128),Z1481,Z1481⟩,⟨(R (R Z2478 u40 40) u64 64),Z7601,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3545⟩,⟨⟨(R Z914 u114 114),(R Z5266 u62 62),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1787,Z6791,Z1787,Z1787⟩,(R u53 Z2728 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4676 u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1130,(R (R Z5862 u62 62) u114 114),Z1130,Z1130⟩,⟨(R u104 Z2067 104),Z7124,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z377 68),(R Z4897 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,Z6238,Z1317,Z1317⟩,⟨(R u106 Z2280 106),Z7419,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3352⟩,⟨⟨Z654,(R (R Z5038 u15 15) u79 79),Z654,Z654⟩,⟨(R u96 Z1530 96),(R (R Z6567 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3598⟩,⟨⟨(R u4 Z973 4),Z5339,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6839,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2753,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4101 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5429 u62 62) u91 91),Z1023,Z1023⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6941,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,Z6018,Z1177,Z1177⟩,⟨(R u106 Z2180 106),(R (R Z7214 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3050 u91 91)⟩,⟨⟨(R Z464 u42 42),(R (R Z4934 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1367,(R (R Z6346 u64 64) u128 128),Z1367,Z1367⟩,⟨(R u109 Z2376 109),Z7492,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3420⟩,⟨⟨Z771,(R Z5082 u114 114),Z771,Z771⟩,⟨(R u96 Z1635 96),Z6716,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2665,Z7751,Z2665,Z2665⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4246 u62 62),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z5584 u62 62),Z1088,Z1088⟩,⟨(R u104 Z1963 104),(R (R Z7000 u64 64) u128 128),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R Z2880 u40 40) u64 64)⟩,⟨⟨(R Z280 u78 78),(R (R Z4793 u78 78) u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,(R (R Z7256 u64 64) u128 128),Z2221,Z2221⟩,Z3102⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1438 96),Z6434,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2433,Z7567,Z2433,Z2433⟩,Z3493⟩,⟨⟨(R u65 Z849 65),(R Z5193 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R (R Z7829 u64 64) u128 128),Z2709,Z2709⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4508 u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1117,(R Z5804 u114 114),Z1117,Z1117⟩,⟨Z2014,Z7064,Z2014,Z2014⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z339 4),(R Z4884 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z6174,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R (R Z7352 u64 64) u128 128),Z2259,Z2259⟩,Z3254⟩,⟨⟨(R u68 Z587 68),(R (R Z4999 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u125 125),Z6514,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u104 Z2485 104),(R (R Z7629 u64 64) u128 128),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3563⟩,⟨⟨Z935,(R Z5302 u114 114),Z935,Z935⟩,⟨Z1805,(R (R Z6805 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2736 53),Z3862⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4708,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R Z5868 u62 62),Z1137,Z1137⟩,⟨(R u104 Z2072 104),(R (R Z7136 u64 64) u128 128),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z389 1),(R Z4902 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z6274,Z1326,Z1326⟩,⟨Z2287,Z7429,Z2287,Z2287⟩,Z3359⟩,⟨⟨Z658,(R (R (R Z5042 u15 15) u79 79) u114 114),Z658,Z658⟩,⟨(R u96 Z1537 96),Z6634,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2585,(R (R Z7686 u64 64) u128 128),Z2585,Z2585⟩,Z3633⟩,⟨⟨(R u4 Z982 4),(R Z5401 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R (R Z6847 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2759 53),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4115 u15 15) u62 62) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R Z5493 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R (R Z6958 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2822 53)⟩,⟨⟨Z236,(R Z4759 u78 78),Z236,Z236⟩,⟨Z1181,Z6034,Z1181,Z1181⟩,⟨(R u106 (R Z2184 u105 105) 106),Z7235,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u106 Z476 106),(R (R Z4938 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1398,Z6362,Z1398,Z1398⟩,⟨(R u109 Z2382 109),Z7510,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3427⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5101 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z6732,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2669,Z7764,Z2669,Z2669⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4260,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R Z5687 u114 114),Z1100,Z1100⟩,⟨Z1975,(R (R Z7015 u64 64) u128 128),Z1975,Z1975⟩,Z2892⟩,⟨⟨Z304,(R (R (R Z4811 u62 62) u78 78) u91 91),Z304,Z304⟩,⟨Z1224,Z6114,Z1224,Z1224⟩,⟨Z2225,(R (R Z7289 u64 64) u128 128),Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z6450,Z1450,Z1450⟩,⟨Z2444,(R (R Z7577 u64 64) u128 128),Z2444,Z2444⟩,Z3503⟩,⟨⟨Z882,(R Z5215 u91 91),Z882,Z882⟩,⟨Z1718,Z6769,Z1718,Z1718⟩,⟨(R Z2715 u114 114),(R (R Z7850 u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4600 u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1122,(R Z5838 u114 114),Z1122,Z1122⟩,⟨(R u104 Z2058 104),Z7072,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,⟨⟨(R u4 Z351 4),(R (R Z4889 u78 78) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,Z6198,Z1300,Z1300⟩,⟨(R Z2268 u42 42),(R (R Z7391 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z595,(R (R (R Z5010 u15 15) u62 62) u79 79),Z595,Z595⟩,⟨Z1500,Z6534,Z1500,Z1500⟩,⟨Z2493,Z7641,Z2493,Z2493⟩,Z3577⟩,⟨⟨Z950,Z5309,Z950,Z950⟩,⟨Z1815,(R (R Z6817 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2741 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1157,Z5962,Z1157,Z1157⟩,⟨(R u104 Z2078 104),(R (R Z7169 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z4907 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1335,Z6294,Z1335,Z1335⟩,⟨(R u109 Z2330 109),Z7440,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3376⟩,⟨⟨Z662,(R (R Z5047 u15 15) u79 79),Z662,Z662⟩,⟨Z1553,(R (R Z6650 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2635,Z7693,Z2635,Z2635⟩,Z3647⟩,⟨⟨(R u4 Z989 4),(R (R Z5406 u62 62) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2782 117),(R (R Z4028 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z5506 u62 62) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u40 40),Z6977,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u117 Z2836 117)⟩,⟨⟨Z251,(R (R Z4766 u62 62) u78 78),Z251,Z251⟩,⟨(R Z1207 u32 32),Z6050,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z7243,Z2189,Z2189⟩,Z3088⟩,⟨⟨(R Z514 u15 15),(R (R Z4949 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1415 u32 32),Z6390,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,Z7519,Z2401,Z2401⟩,Z3445⟩,⟨⟨(R u96 Z803 96),(R Z5163 u62 62),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1653 96),Z6738,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2677,(R (R Z7768 u64 64) u128 128),Z2677,Z2677⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4316 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R Z5697 u114 114),Z1105,Z1105⟩,⟨(R u104 Z2005 104),(R (R Z7035 u64 64) u128 128),(R u104 Z2005 104),(R u104 Z2005 104)⟩,(R u104 Z2901 104)⟩,⟨⟨Z323,(R Z4844 u78 78),Z323,Z323⟩,⟨Z1235,Z6130,Z1235,Z1235⟩,⟨(R Z2236 u105 105),Z7297,(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4972 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1474,Z6482,Z1474,Z1474⟩,⟨Z2458,(R (R Z7587 u64 64) u128 128),Z2458,Z2458⟩,Z3536⟩,⟨⟨Z895,Z5232,Z895,Z895⟩,⟨(R u106 Z1749 106),Z6781,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2721 53),Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4620,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R Z5856 u114 114),Z1126,Z1126⟩,⟨(R u104 Z2062 104),(R (R Z7106 u64 64) u128 128),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4893 u78 78) u114 114),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1311,Z6222,Z1311,Z1311⟩,⟨(R u106 Z2272 106),Z7399,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3337⟩,⟨⟨(R u109 Z644 109),(R (R Z5026 u15 15) u79 79),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1517,Z6558,Z1517,Z1517⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7651 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨(R Z967 u91 91),(R Z5313 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z6829,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2747 117),Z3884⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,Z5978,Z1162,Z1162⟩,⟨(R u104 Z2082 104),(R (R Z7187 u64 64) u128 128),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4918 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,Z6310,Z1339,Z1339⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z7452 u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3385⟩,⟨⟨Z666,(R (R Z5051 u15 15) u79 79),Z666,Z666⟩,⟨Z1571,(R (R Z6686 u64 64) u128 128),Z1571,Z1571⟩,⟨Z2647,Z7713,Z2647,Z2647⟩,Z3684⟩,⟨⟨(R u68 Z1004 68),Z5411,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R Z6883 u64 64) u128 128),Z1871,Z1871⟩,(R u117 Z2789 117),(R Z4040 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27432 ok27432)
