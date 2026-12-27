import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s36764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 999880490666328078) (lf 90117)) (node (lf 55528357437477) (lf 94561624227868) (lf 120959432949786) (lf 55528357437477)) (node (lf 1035945575462789254) (lf 8412670156396781273134) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 1044959918186889238) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 9060614172) (lf 999903580410855438) (lf 1646745)) (node (lf 24741897609229) (lf 116554675683356) (lf 999917875270189088) (lf 24741897609229)) (node (lf 12322920480632667160590) (lf 8456634422) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859763) (lf 138003474595878) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1035923578652311557) (lf 8560136008302017871892) (lf 14027202705)) (node (lf 97318524526737) (lf 8412553054010376405022) (lf 936852081955274808) (lf 97318524526737)) (node (lf 119311441649815) (lf 1035945568885194830) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326229) (lf 1022425980218163268) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236557) (lf 117656804573262) (lf 990896381692985366) (lf 18143888236557)) (node (lf 69823216705583) (lf 7822257251347178405932) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 138003474382860) (lf 843875) (lf 843875)) (node (lf 3293509) (lf 990874390789013516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 3408255) (lf 747675606019424270) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 954858784151683100) (lf 7010510433512864399392) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 918836583665713206) (lf 15638012103) (lf 15638012103)) (node (lf 893029) (lf 16846127130) (lf 893029) (lf 893029))) (node (node (lf 80999653353768227677749252) (lf 1026907583170199557) (lf 792714901499101204) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 125351037239324) (lf 6936768496512700645414) (lf 130304812916909)) (node (lf 14027423888) (lf 8043735281518988918842) (lf 14027423888) (lf 14027423888)) (node (lf 2023657) (lf 138003474677808) (lf 2023657) (lf 2023657))) (node (node (lf 10182981046451145187332) (lf 116557158711350) (lf 792716001010728982) (lf 10182981046451145187332)) (node (lf 12684927125) (lf 86869874950174) (lf 7231979464182001549372) (lf 12684927125)) (node (lf 53332287348809) (lf 116555749523540) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 1022435876628267088) (lf 3178785) (lf 3178785))) (node (node (lf 18144022421519) (lf 116557158940756) (lf 792721498568917018) (lf 18144022421519)) (node (lf 1564849) (lf 963864884700430380) (lf 1564849) (lf 1564849)) (node (lf 130307497435301) (lf 1022421578547707918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490127) (lf 6936696424625011425292) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 95666571690012) (lf 6936696425724523053070) (lf 1105927)) (node (lf 3825541157) (lf 126450682740764) (lf 972865486348288032) (lf 3825541157)) (node (lf 14698504331) (lf 112158642372662) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 972865487086747680) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 837764097616855084) (lf 7969714097152671875092) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 8043555122140730982430) (lf 7674692302657953431590) (lf 34637770711055)) (node (lf 1744981) (lf 102263037886522) (lf 1744981) (lf 1744981)) (node (lf 210015244632126) (lf 15235530808) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7895918115861830975622) (lf 918836587625283642) (lf 7674566193072293806102) (lf 7895918115861830975622)) (node (lf 1405154423445192728) (lf 1026907583170740254) (lf 7674728344649111994430) (lf 1405154423445192728)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 127558584352872) (lf 3457325) (lf 3457325))) (node (node (lf 105014031999119) (lf 126452897726560) (lf 882796790993436698) (lf 105014031999119)) (node (lf 1613893) (lf 918829986595913774) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 124804502323220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473755) (lf 7010555458514021908492) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598033) (lf 117656670355484) (lf 7010555459613533536270) (lf 598033)) (node (lf 3959808043) (lf 981896874993221660) (lf 999903581618815008) (lf 3959808043)) (node (lf 121510062301325) (lf 117655261069366) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 1022431475628900388) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 94566456066053) (lf 7674638249566820237332) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 783713205037154334) (lf 7674692308155511570480) (lf 7010555477762724118670)) (node (lf 972894631594852500) (lf 8486457149184428113996) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195149) (lf 124809335242812) (lf 3195149) (lf 3195149))) (node (node (lf 10805780631) (lf 102262098051079) (lf 6936768487716607623190) (lf 10805780631)) (node (lf 1126004372998078634) (lf 8486285994806401679404) (lf 990906280519008326) (lf 1126004372998078634)) (node (lf 14832845012) (lf 1130484879725854732) (lf 14832845012) (lf 14832845012)) (node (lf 3326265) (lf 7010429357724455305228) (lf 3326265) (lf 3326265))) (node (node (lf 53328528777233) (lf 8926511216) (lf 855787287454646298) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 837765195719196718) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 1022407285433204758) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539303) (lf 7674701295563557027852) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 6493929531958414721038) (lf 155659)) (node (lf 11342749859) (lf 954857684640038940) (lf 120960238354458) (lf 11342749859)) (node (lf 5436416071) (lf 963865985285799982) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 124805710135322) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 9060728860) (lf 8560226076996030562318) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 116556688949276) (lf 747687701855387684) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 918836585008037946) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 124806381371440) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 95666438127662) (lf 999903580813508628) (lf 1812111379)) (node (lf 11879686289) (lf 918821190637289502) (lf 1044938474622779448) (lf 11879686289)) (node (lf 118211661586583) (lf 119854284357710) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 1130522266879852612) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 125353386082382) (lf 7674737329858134196246) (lf 33537051025421)) (node (lf 69823216672799) (lf 8486340038001930223660) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 1022399588314824718) (lf 1892579) (lf 1892579)) (node (lf 3227975) (lf 792710503452590092) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3539327) (lf 855761998686928910) (lf 1597587)) (node (lf 127005338427555) (lf 1026916379263352860) (lf 792721499105919008) (lf 127005338427555)) (node (lf 14564335817) (lf 981886979388424246) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 1022407286104293408) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743115) (lf 1035914784774340638) (lf 936830091722440724) (lf 95117487743115)) (node (lf 130304812884109) (lf 1035953265466703900) (lf 999895885439959078) (lf 130304812884109)) (node (lf 5839167571) (lf 954865383100809274) (lf 5839167571) (lf 5839167571)) (node (lf 16510681304) (lf 103360737280056) (lf 16510681304) (lf 16510681304))) (node (node (lf 954846693886673028) (lf 8926265398) (lf 891795194289274902) (lf 954846693886673028)) (node (lf 103366039732372) (lf 8486457123895660675102) (lf 999903583497863228) (lf 103366039732372)) (node (lf 12691792317210438565912) (lf 116556689178708) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326241) (lf 122059750137936) (lf 3326241) (lf 3326241))) (node (node (lf 34636696870935) (lf 117656804655190) (lf 882793492458504218) (lf 34636696870935)) (node (lf 1548449) (lf 981879284283686956) (lf 1548449) (lf 1548449)) (node (lf 1062975421309026468) (lf 1022435872199081998) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490133) (lf 7969714092754625363980) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 102263507337244) (lf 7674566188674247294990) (lf 581639)) (node (lf 7046897705) (lf 102259816349724) (lf 7010609512704666730528) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 126450682937398) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 138003474546720) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365067) (lf 954857687928700972) (lf 6936714443421567451156) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 774706004842872862) (lf 7674701309857208188966) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 1035930176393625658) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326211) (lf 1022421581634715708) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 954865384510095418) (lf 8560009908611962896406) (lf 1253401)) (node (lf 34638710399003) (lf 1026907583976079390) (lf 999913479236878398) (lf 34638710399003)) (node (lf 1558295504352788506) (lf 125351842578528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 6493893502061884063756) (lf 3178801) (lf 3178801))) (node (node (lf 855771900802154638) (lf 9060728928) (lf 846773490995822618) (lf 855771900802154638)) (node (lf 97926090784102505085681668) (lf 95663954509870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 1022425976996937748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375457) (lf 999895883695128588) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187975) (lf 6442680325) (lf 999895883829346318) (lf 1187975)) (node (lf 12550774955) (lf 112157702848540) (lf 7969876233336327274528) (lf 12550774955)) (node (lf 130305886822541) (lf 1035947767908483126) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 1044959919126413348) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 95661135872007) (lf 855765297222058004) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 963857187447685150) (lf 7969849220534656024624) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 8412679180088710447180) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326221) (lf 1044938474623098940) (lf 3326221) (lf 3326221))) (node (node (lf 14563942553) (lf 102263037575175) (lf 846759197344727062) (lf 14563942553)) (node (lf 4094124061) (lf 918828887084285996) (lf 122060556255302) (lf 4094124061)) (node (lf 122610245099679) (lf 1022407284762116108) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473723) (lf 990873291277369356) (lf 3473723) (lf 3473723))) (node (node (lf 10625756950164884619280) (lf 86865042718748) (lf 120958896013338) (lf 10625756950164884619280)) (node (lf 47834058006599) (lf 7896125293534955274286) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 124804636540950) (lf 892971) (lf 892971)) (node (lf 3309929) (lf 999906878811570188) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7305586271203111387150) (lf 77978150488493595035746308)) (node (lf 11611218085) (lf 1026915279751708700) (lf 6493992592248802672672) (lf 11611218085)) (node (lf 5973286981) (lf 1035923578652721198) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 124807186710554) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 837756401169678366) (lf 675621311724306452) (lf 11476770955)) (node (lf 97318390292645) (lf 1035945568885194780) (lf 7674701308757696561188) (lf 97318390292645)) (node (lf 62127843418129) (lf 918836587021303866) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800663) (lf 1130507971886301232) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 102263507337270) (lf 999913476418306068) (lf 14161191059)) (node (lf 1532083) (lf 918821192918990878) (lf 120959567183928) (lf 1532083)) (node (lf 9076798002144061571270) (lf 126451354222670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 1044959921273897028) (lf 3195163) (lf 3195163))) (node (node (lf 33537050976269) (lf 7516831751) (lf 999913476552523798) (lf 33537050976269)) (node (lf 12819325103) (lf 7896125292435443646508) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 1022405085873045518) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375437) (lf 936825693675929612) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106501) (lf 86870344319004) (lf 972855590743392270) (lf 106501)) (node (lf 1035923583082487942) (lf 102258474139676) (lf 7674638256163890004000) (lf 1035923583082487942)) (node (lf 1663051) (lf 102262098051126) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 137999447162912) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 774698310208405636) (lf 86870345105438) (lf 1044916484389945364) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 126452293746716) (lf 882796790993584166) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 963872582355566650) (lf 14698586323) (lf 14698586323)) (node (lf 208914994790460) (lf 124807723647032) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47832447049751) (lf 8926396470) (lf 122055857225750) (lf 47832447049751)) (node (lf 65425170178103) (lf 963857188119035934) (lf 990900782289698876) (lf 65425170178103)) (node (lf 119311441764553) (lf 117655261151318) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260709) (lf 124809335472216) (lf 3260709) (lf 3260709))) (node (node (lf 10551816850933027127310) (lf 119855827910746) (lf 120957016735770) (lf 10551816850933027127310)) (node (lf 4765294659) (lf 94566456492076) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 138003608616974) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 7231862344203410636812) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 5234720773) (lf 8560009904213916385294) (lf 1630343)) (node (lf 11879653541) (lf 102261024309276) (lf 990895282852429856) (lf 11879653541)) (node (lf 114912724082829) (lf 116554675683382) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 1022408385884373028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 711647915559436422) (lf 1026915281966759980) (lf 999889287162134548) (lf 711647915559436422)) (node (lf 97318524477583) (lf 783713201815928862) (lf 990906278371524646) (lf 97318524477583)) (node (lf 121510330785941) (lf 963882476215320652) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 891816086956720188) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 981886982408585274) (lf 6936723451720333836310) (lf 5972893719)) (node (lf 11584834534455804051482) (lf 783720896786710572) (lf 122060556189758) (lf 11584834534455804051482)) (node (lf 122610245066955) (lf 1035953266137808996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 999877191997177868) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140627843072142) (lf 125353386180708) (lf 120958090608666) (lf 8191210140627843072142)) (node (lf 125907840311491) (lf 95665967775790) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282128667113555558440) (lf 138003474448404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 972854491232010252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 125351036682245) (lf 7010609502809062080526) (lf 1187973)) (node (lf 11745452171) (lf 119852807864348) (lf 7969885240535582031904) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 126450683084854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 1022420480646676518) (lf 2056439) (lf 2056439))) (node (node (lf 10805715087) (lf 837765197262700590) (lf 122055723253780) (lf 10805715087)) (node (lf 62125695688745) (lf 1035914782559354910) (lf 7969876242132420296752) (lf 62125695688745)) (node (lf 12618104419557713788950) (lf 112157703012428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260687) (lf 1022431477373730878) (lf 3260687) (lf 3260687))) (node (node (lf 50029859676187) (lf 981896877879017548) (lf 7010609507207108591638) (lf 50029859676187)) (node (lf 12685107373) (lf 981879282806997036) (lf 1044956073788506192) (lf 12685107373)) (node (lf 14967062686) (lf 846753702403866636) (lf 14967062686) (lf 14967062686)) (node (lf 3162431) (lf 5903633720499123699724) (lf 3162431) (lf 3162431))) (node (node (lf 88521290481808) (lf 954849988058529820) (lf 891817184522125338) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 95663954706478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 1022424877619511318) (lf 811083) (lf 811083)) (node (lf 3457387) (lf 122060555780108) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 999881590177972238) (lf 1597573)) (node (lf 8412490009117514285188) (lf 95661135872028) (lf 7231862355198526914592) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 1026916381008625710) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 124807857881114) (lf 7584194661) (lf 7584194661))) (node (node (lf 909820592747806859) (lf 963857187447488517) (lf 990874391325884436) (lf 909820592747806859)) (node (lf 103915728511141) (lf 1026940568519524380) (lf 990906278237306916) (lf 103915728511141)) (node (lf 101553901350691461298454544) (lf 1026922976333381690) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 1130517867491098672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 5234933765) (lf 1044956069761974292) (lf 1220629)) (node (lf 12550824083) (lf 86867861684254) (lf 122060286918712) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 963886876006727764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391773) (lf 124809335324742) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 9060728910) (lf 1044956069896192022) (lf 1302559)) (node (lf 105015844126878) (lf 8043735273822407524396) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076771388835266596) (lf 1022413881966198798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359055) (lf 1044912086343434252) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 94560953008135) (lf 6051252710184853962766) (lf 1155205)) (node (lf 3288670247) (lf 117653515976732) (lf 8560081971703559094304) (lf 3288670247)) (node (lf 13758980291) (lf 963882476215304246) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 1022424878290599968) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 783720902222528556) (lf 720657307998093332) (lf 918828891648401540)) (node (lf 26941189349391) (lf 6862963501421172195358) (lf 120957419585574) (lf 26941189349391)) (node (lf 14430134467) (lf 981886981804605498) (lf 14430134467) (lf 14430134467)) (node (lf 208914994790460) (lf 124809065988152) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517546408279848181766) (lf 8926511158) (lf 720658407509721110) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 981871586628550686) (lf 999917877149237308) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 1026940568519573594) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 1044959922616074328) (lf 3227943) (lf 3227943))) (node (node (lf 122606352326807) (lf 119855693938778) (lf 120957285203994) (lf 122606352326807)) (node (lf 14161584323) (lf 1035922479812231212) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1022407285298987028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293529) (lf 7010510422517748121612) (lf 3293529) (lf 3293529)))) (node (node (node (lf 335879) (lf 116557158711324) (lf 7969741115451901263886) (lf 335879)) (node (lf 1400875) (lf 102263037575196) (lf 7305766425083811184672) (lf 1400875)) (node (lf 121510062301381) (lf 981902372551442486) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312604388730732592) (lf 1022420480512458788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 1035922481221517356) (lf 792714902036152340) (lf 1187857)) (node (lf 105015105904783) (lf 783713203023888414) (lf 120958090674224) (lf 105015105904783)) (node (lf 119311307415701) (lf 1035940071326990412) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 972880880249536572) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 1026922978682372154) (lf 7969741119849947774998) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 7895990184446622285868) (lf 8560181070686570725444) (lf 9224227824150620029098)) (node (lf 1126020867820241098) (lf 138001326563388) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211577) (lf 6124985642184786214924) (lf 3211577) (lf 3211577))) (node (node (lf 18144022470673) (lf 126451354222599) (lf 114354578456602) (lf 18144022470673)) (node (lf 125908377215173) (lf 8043618181331607306286) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 124804636295190) (lf 15638257865) (lf 15638257865)) (node (lf 3359079) (lf 7674692288364302270476) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253521) (lf 126450682527749) (lf 999902480899211278) (lf 1253521)) (node (lf 1417261) (lf 7516831772) (lf 990906277968871456) (lf 1417261)) (node (lf 44535523106831) (lf 125351842578486) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056419) (lf 1022425978204897318) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 963865986695086126) (lf 7674692292762348781588) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 7822257243650597011486) (lf 990910677089189936) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 116554675683406) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195157) (lf 138003474792510) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707979) (lf 112157702848519) (lf 990895282181341206) (lf 50031738707979)) (node (lf 34638576148527) (lf 94565516623916) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556769312) (lf 1022425976460066828) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178821) (lf 6936651388628737638412) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 1026907583170199580) (lf 122058541875226) (lf 11476983971)) (node (lf 127008023044291) (lf 95665967972398) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 124809334931478) (lf 1958125) (lf 1958125)) (node (lf 3441009) (lf 6124985643284297842702) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3391859) (lf 675618011176157198) (lf 90119)) (node (lf 10773096719422698307588) (lf 837764092583575580) (lf 936857579513495578) (lf 10773096719422698307588)) (node (lf 1035945575395639430) (lf 954858786031042606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 124805307432986) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 8455946245) (lf 8560145012202737745934) (lf 1646761)) (node (lf 33538393350181) (lf 1026937269984591900) (lf 122060555943968) (lf 33538393350181)) (node (lf 1712209) (lf 918836583800078394) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 124809469280294) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252850316) (lf 95666438012974) (lf 7674701299961603538964) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 8486340030305348829214) (lf 972880879511109688) (lf 11879702697)) (node (lf 135804250415255) (lf 117655261069390) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 1022431477776384068) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477275) (lf 119855693643854) (lf 999903580947726358) (lf 33537319477275)) (node (lf 69823216705567) (lf 7896044227642150830124) (lf 69823216705567) (lf 69823216705567)) (node (lf 811075) (lf 124809469067276) (lf 811075) (lf 811075)) (node (lf 3342661) (lf 999881590043754508) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 3441023) (lf 792711602964217870) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 963865983540641820) (lf 7969741125347505913888) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 102259816349750) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 15235530778) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 1026907585519583262) (lf 81367618764820) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 126450683084828) (lf 7010555472807673069606) (lf 130304007577741)) (node (lf 14027391120) (lf 954865382027067450) (lf 14027391120) (lf 14027391120)) (node (lf 2023641) (lf 124809469362224) (lf 2023641) (lf 2023641))) (node (node (lf 10268876947) (lf 117656670355510) (lf 82467130392598) (lf 10268876947)) (node (lf 12617924772) (lf 8043735266125826129950) (lf 7305766440476973973564) (lf 12617924772)) (node (lf 53332287348761) (lf 116556689047636) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211553) (lf 120960238510160) (lf 3211553) (lf 3211553))) (node (node (lf 34636831121431) (lf 116557159055444) (lf 87964688580634) (lf 34636831121431)) (node (lf 1564833) (lf 8412679162496524402732) (lf 1564833) (lf 1564833)) (node (lf 1062977070778040516) (lf 1022424877082640398) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244369) (lf 7010483400919983849484) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 3624108037) (lf 7010483402019495477262) (lf 122887)) (node (lf 7046766629) (lf 7516635164) (lf 120957016932384) (lf 7046766629)) (node (lf 1679437) (lf 117653516173366) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1022435873407041568) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370651179753903570950) (lf 837764097751072812) (lf 990879888884105236) (lf 81605370651179753903570950)) (node (lf 91276186993368266130636814) (lf 774706003769131038) (lf 7969840207837843128358) (lf 91276186993368266130636814)) (node (lf 64327403610181) (lf 8486529196882861523002) (lf 64327403610181) (lf 64327403610181)) (node (lf 1720444884563640382) (lf 16846143544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963853893275631750) (lf 102259816349701) (lf 7969714098252183502870) (lf 963853893275631750)) (node (lf 171527639466008) (lf 86868935573534) (lf 990899682912272446) (lf 171527639466008)) (node (lf 190221619183690) (lf 1026940569324912730) (lf 190221619183690) (lf 190221619183690)) (node (lf 3522861) (lf 138004280361064) (lf 3522861) (lf 3522861))) (node (node (lf 122606218043535) (lf 8926396512) (lf 972868784883023898) (lf 122606218043535)) (node (lf 46734412161093) (lf 95662746550318) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 846758100450377748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 7674638245168773726220) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598041) (lf 117653515763719) (lf 7674638246268285353998) (lf 598041)) (node (lf 3154468875) (lf 112156629106716) (lf 8560145022098342395936) (lf 3154468875)) (node (lf 130306155323533) (lf 117656200593462) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 1022435873675477028) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 94566926499884) (lf 990888684977258516) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 837756396002263070) (lf 7969840213335401267248) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 954875278705459276) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 138003474776124) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 102263641997370) (lf 7010555464011580047382) (lf 14563877015)) (node (lf 1548349) (lf 783720900679024684) (lf 8560226107782356140102) (lf 1548349)) (node (lf 14832845004) (lf 1022399588180606988) (lf 14832845004) (lf 14832845004)) (node (lf 3359035) (lf 7231790286609372577804) (lf 3359035) (lf 3359035))) (node (node (lf 10625473221738958618640) (lf 8456634375) (lf 882808885621522458) (lf 10625473221738958618640)) (node (lf 8412670172895966150788) (lf 837765196658720814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909421) (lf 1022408384944848918) (lf 909421) (lf 909421)) (node (lf 3178857) (lf 7969849200743446724620) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 675618013189423118) (lf 286731)) (node (lf 11611185315) (lf 963864884028997660) (lf 120960775290906) (lf 11611185315)) (node (lf 5973286983) (lf 981880383795314734) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 124806381305882) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 774706006386376734) (lf 122060555796494) (lf 1812045835)) (node (lf 90673421184014633310388236) (lf 981902372551442460) (lf 6936723459416915230756) (lf 90673421184014633310388236)) (node (lf 62127843434513) (lf 8412634134196832010298) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564565) (lf 846773493613166640) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 95665967710215) (lf 990899680093700116) (lf 1812127763)) (node (lf 797232803100295312) (lf 7896125284738862252062) (lf 936853181466918968) (lf 797232803100295312)) (node (lf 122609976533143) (lf 7516979278) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 124809335308356) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 126450682937349) (lf 990900779739562006) (lf 18143888187405)) (node (lf 69823216607263) (lf 837764096207568940) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859779) (lf 1130485979371716622) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 76969572253708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 9060139013) (lf 882783596853805070) (lf 1597603)) (node (lf 783718705347707014) (lf 1035923578652311580) (lf 6936768493214165762080) (lf 783718705347707014)) (node (lf 15638077641) (lf 102261024309302) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 1022408385615937568) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787531) (lf 86868935032839) (lf 972858889278275604) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 125351842578460) (lf 8560081975002093977638) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 954865384040333370) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 124807186710584) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 9060483126) (lf 936831191234068502) (lf 1237015)) (node (lf 12617810068) (lf 954849989938020382) (lf 8560145037491505184828) (lf 12617810068)) (node (lf 12691760790363645214744) (lf 981902374027870294) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178789) (lf 124809469624400) (lf 3178789) (lf 3178789))) (node (node (lf 34636696870927) (lf 1035945568885194757) (lf 891800691847462938) (lf 34636696870927)) (node (lf 1450145) (lf 1026915279752134700) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 124809334865934) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 990879888347234316) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171591) (lf 102263641554972) (lf 7969714093854136991758) (lf 1171591)) (node (lf 11342766245) (lf 954865381221548060) (lf 7231970441589584003104) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 7516831798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040902830) (lf 124809469231136) (lf 16040902830) (lf 16040902830))) (node (node (lf 96217938927759) (lf 963864887183458348) (lf 7231862348601457147924) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 774706005782396958) (lf 7969849215037097885734) (lf 91277957943850287122137102)) (node (lf 12544308434414017740820) (lf 1035930177333149754) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 882808887701962812) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 954865384644313146) (lf 7674584207470803320854) (lf 1677910037)) (node (lf 33539064422427) (lf 1026907584915603486) (lf 8560226103384309628990) (lf 33539064422427)) (node (lf 122610379350227) (lf 125352782102624) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211569) (lf 7010402336126691033100) (lf 3211569) (lf 3211569))) (node (node (lf 999887088878010510) (lf 1035953265466703877) (lf 855780690384781338) (lf 999887088878010510)) (node (lf 97926681079912863791333380) (lf 1026916379263418414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 1022431474555158548) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 846753699786588172) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 8926265372) (lf 846754799298215950) (lf 1253511)) (node (lf 11611234443) (lf 112158642372636) (lf 999906880153747488) (lf 11611234443)) (node (lf 130306960629901) (lf 119854284357686) (lf 130306960629901) (lf 130306960629901)) (node (lf 811059) (lf 1022413883576811558) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 95666571755566) (lf 936830091722686484) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 981871586225602590) (lf 990896383437815856) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 963882477960216652) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 1044959920737026108) (lf 3162383) (lf 3162383))) (node (node (lf 972865490711134356) (lf 102263642112058) (lf 936831191234314262) (lf 972865490711134356)) (node (lf 4094009373) (lf 94563234922540) (lf 990910679236673616) (lf 4094009373)) (node (lf 14967062742) (lf 1022408384273760268) (lf 14967062742) (lf 14967062742)) (node (lf 3506491) (lf 999880490532110348) (lf 3506491) (lf 3506491))) (node (node (lf 10625756950164750401552) (lf 837756396002066460) (lf 122058407641114) (lf 10625756950164750401552)) (node (lf 56630687883331) (lf 918829987938271278) (lf 56630687883331) (lf 56630687883331)) (node (lf 909411) (lf 846759199962005526) (lf 909411) (lf 909411)) (node (lf 3342697) (lf 990906276626694156) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 7674521152677973508110) (lf 1138821)) (node (lf 125905692598437) (lf 1035922479140667420) (lf 738678303577374752) (lf 125905692598437)) (node (lf 7047028805) (lf 95665028595758) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 124807320944666) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 918821194462494750) (lf 6936651393026784149524) (lf 13624254603)) (node (lf 97318390292621) (lf 117655261069340) (lf 990896382632509476) (lf 97318390292621)) (node (lf 62128917192777) (lf 954865381221711930) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 1022424879364341808) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 102258474139655) (lf 8560226080294565445652) (lf 12013723795)) (node (lf 1466531) (lf 918821193858514974) (lf 120960238354488) (lf 1466531)) (node (lf 8191327264458147414166) (lf 126452293746766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 1022431477910601798) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438799962132) (lf 8456355845) (lf 8560226081394077073430) (lf 10478020867438799962132)) (node (lf 12819325087) (lf 8412634126500250615852) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 1130491476929937422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391821) (lf 972854491231764492) (lf 3391821) (lf 3391821)))) (node (node (node (lf 172037) (lf 86863432089607) (lf 120955808727054) (lf 172037)) (node (lf 1035923583015338118) (lf 112155286749212) (lf 7969786161343779700768) (lf 1035923583015338118)) (node (lf 5302231115) (lf 102263037575222) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 846764697520144416) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 86869874556935) (lf 6051252713483388846100) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 8456634396) (lf 891803990382542886) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 981886979791339578) (lf 14295916739) (lf 14295916739)) (node (lf 25502318652) (lf 124807857881144) (lf 25502318652) (lf 25502318652))) (node (node (lf 84022336846697872777953286) (lf 7516635143) (lf 1044917583901573142) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 8412679154799943008286) (lf 990906279847919676) (lf 31339772698647)) (node (lf 14564384981) (lf 117656200675414) (lf 14564384981) (lf 14564384981)) (node (lf 3309861) (lf 138003475005528) (lf 3309861) (lf 3309861))) (node (node (lf 10551816850933027094542) (lf 1035947767908483077) (lf 122056528363546) (lf 10551816850933027094542)) (node (lf 5033730115) (lf 8486529189186280128556) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563297027211302) (lf 1044959917650018318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211609) (lf 7305649320498383061004) (lf 3211609) (lf 3211609)))) (node (node (node (lf 57349) (lf 5234720775) (lf 747675607227482126) (lf 57349)) (node (lf 15637749925) (lf 1026922976333217820) (lf 999902482107170848) (lf 15637749925)) (node (lf 121509793849541) (lf 1026937269984591926) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 1022413883442593828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783705509597364358) (lf 1026915279751708679) (lf 747678905762365460) (lf 783705509597364358)) (node (lf 105015240155279) (lf 7822203200455068467230) (lf 122060555993126) (lf 105015240155279)) (node (lf 117112149942421) (lf 981896874993238092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 1022425979681292348) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 102263507648570) (lf 7010510428015306260502) (lf 2214797333)) (node (lf 11584834534455803985946) (lf 6862972516317008347180) (lf 1044956072580546622) (lf 11584834534455803985946)) (node (lf 9224371956933029675210) (lf 1035953267077333092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 666609712409772044) (lf 3424567) (lf 3424567))) (node (node (lf 999903581552427150) (lf 125353252077668) (lf 122057602236442) (lf 999903581552427150)) (node (lf 125908377182403) (lf 7527109347266800336942) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282160193960348811304) (lf 124809469132820) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391845) (lf 120955674755084) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253509) (lf 125353251864604) (lf 7674692289463813898254) (lf 1253509)) (node (lf 12550758563) (lf 6443089948) (lf 990900780410650656) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 7516979254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 1130506871703568422) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 918829990421299246) (lf 1044916484390191124) (lf 11879456911)) (node (lf 62125695672361) (lf 86868935229470) (lf 990900781484392496) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 112158642536524) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 1022435875420307518) (lf 3293455) (lf 3293455))) (node (node (lf 32437539397651) (lf 1026932874152804428) (lf 7231970436092025864214) (lf 32437539397651)) (node (lf 12685107373) (lf 94564442882092) (lf 122060556402776) (lf 12685107373)) (node (lf 14967029918) (lf 1022420478901846028) (lf 14967029918) (lf 14967029918)) (node (lf 3244351) (lf 6051207673089068548108) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 963857187447488540) (lf 936853181466918938) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1026916379263615022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 1022425977131155478) (lf 811051) (lf 811051)) (node (lf 3285391) (lf 1044956069225103372) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 8559964868217642598414) (lf 1138823)) (node (lf 1368103) (lf 837765192095219740) (lf 990882088712699936) (lf 1368103)) (node (lf 13490512069) (lf 1035923579323858990) (lf 13490512069) (lf 13490512069)) (node (lf 925805) (lf 124808529051674) (lf 925805) (lf 925805))) (node (node (lf 1155085) (lf 963857187447488519) (lf 720657306387431444) (lf 1155085)) (node (lf 97318390243469) (lf 1035947767908483100) (lf 122060555976740) (lf 97318390243469)) (node (lf 14027423944) (lf 1035930175722340410) (lf 14027423944) (lf 14027423944)) (node (lf 2023655) (lf 1022435874480783408) (lf 2023655) (lf 2023655))) (node (node (lf 10182728842672787832836) (lf 8926117942) (lf 1044957169273602068) (lf 10182728842672787832836)) (node (lf 12685041829) (lf 1026907583170592798) (lf 14899970104) (lf 12685041829)) (node (lf 9076798001593970114710) (lf 981901274516242516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 124809469542470) (lf 3490077) (lf 3490077))) (node (node (lf 18144022454295) (lf 116557293027412) (lf 1044957169407819798) (lf 18144022454295)) (node (lf 12819341473) (lf 954857685445673004) (lf 12819341473) (lf 12819341473)) (node (lf 130307766132933) (lf 124804099670030) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408207) (lf 6125039685380314759180) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 95660598853637) (lf 6125039686479826386958) (lf 1220741)) (node (lf 3825541159) (lf 119852807667740) (lf 846764694902865952) (lf 3825541159)) (node (lf 14698520779) (lf 112156629106742) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 1130511269347491872) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 94561624227845) (lf 6936696429023057936404) (lf 1171471)) (node (lf 34637904994343) (lf 7527046288075924013086) (lf 1044926379994841126) (lf 34637904994343)) (node (lf 14430134419) (lf 1026922976333529146) (lf 14430134419) (lf 14430134419)) (node (lf 210015244697710) (lf 138003205521464) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 118208171548823) (lf 8456159239) (lf 6936696430122569564182) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 8412697169198452523038) (lf 122060556173372) (lf 93696104730988573316399126)) (node (lf 14564368585) (lf 1035947767908532314) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 15235530972) (lf 3260711) (lf 3260711))) (node (node (lf 105014166282383) (lf 119855828156506) (lf 91263223513114) (lf 105014166282383)) (node (lf 13624729795) (lf 1035922480751755308) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1022408384810631188) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 7969741114352389636108) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598023) (lf 116553869918215) (lf 990883187016384526) (lf 598023)) (node (lf 3154485291) (lf 112155421147164) (lf 7674701306558673305632) (lf 3154485291)) (node (lf 130306155323589) (lf 117654187327542) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 1022421580024102948) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1035922479140667399) (lf 6936768486617095995412) (lf 1140973581)) (node (lf 105015105872015) (lf 8412499010814847860766) (lf 122057602302000) (lf 105015105872015)) (node (lf 121510330671253) (lf 112157702864972) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 1022435875286089788) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 1035930175722176517) (lf 990883187553255446) (lf 5972959257)) (node (lf 1126004373065261234) (lf 8043564137036567134252) (lf 990906280384790596) (lf 1126004373065261234)) (node (lf 1126021967331868874) (lf 1022395190134030348) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227961) (lf 6493920523659648335884) (lf 3227961) (lf 3227961))) (node (node (lf 53328528793629) (lf 126452897808486) (lf 118753161838618) (lf 53328528793629)) (node (lf 125908377247941) (lf 837765194645454894) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257833) (lf 137998775828502) (lf 15638257833) (lf 15638257833)) (node (lf 3408231) (lf 7969840193544191967244) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384593) (lf 126452897726492) (lf 7674701296663068655630) (lf 1384593)) (node (lf 26941055131685) (lf 8456355868) (lf 999913477223612448) (lf 26941055131685)) (node (lf 12322920481182758551622) (lf 125352782102582) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056403) (lf 1022431475763118118) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 981880385338818606) (lf 7969840197942238478356) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 7896044219945569435678) (lf 999917876343930928) (lf 11216124826914660876304)) (node (lf 135804653084887) (lf 116556688949326) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227925) (lf 124809469476926) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 112159112544332) (lf 999902481436082198) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 94566456148012) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556703776) (lf 1022431474018287628) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195205) (lf 7010438364923710062604) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 86868935032860) (lf 1044939574134423578) (lf 12013854883)) (node (lf 963880284776317062) (lf 7896161322331974303790) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 138003474464790) (lf 1941731) (lf 1941731)) (node (lf 3457393) (lf 6936642382528994508814) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286727) (lf 3424627) (lf 5903633721598635327502) (lf 286727)) (node (lf 88255274378863047984037892) (lf 918828887084204060) (lf 120959567183898) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8043744282121173909550) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 137999446966298) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 8926511132) (lf 990900779202691086) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1035944469373550620) (lf 1044956070567280672) (lf 26941055082509)) (node (lf 53331750412365) (lf 7822338323837052616762) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126035161941164210) (lf 138003608813606) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 95666572230702) (lf 7969849205141493235732) (lf 1204243)) (node (lf 11879702673) (lf 837756399626174494) (lf 120958896013368) (lf 11879702673)) (node (lf 122609976631495) (lf 117656200593486) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 1130517868833275972) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 119855827861582) (lf 8560145016600784257046) (lf 15944730714125)) (node (lf 34638307647519) (lf 837764095133827116) (lf 34638307647519) (lf 34638307647519)) (node (lf 811043) (lf 138003608600588) (lf 811043) (lf 811043)) (node (lf 3162439) (lf 720652908340920332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3473791) (lf 78069083881486) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 981880382318559260) (lf 990883188224344096) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 954865381221548086) (lf 14564270277) (lf 14564270277)) (node (lf 893005) (lf 16846143514) (lf 893005) (lf 893005))) (node (node (lf 81000834017446539126980612) (lf 1035914782559158277) (lf 846758097832853524) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 7516979228) (lf 7674638259462424887334) (lf 103915460010125)) (node (lf 114912656949392) (lf 8412670162993851039802) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577798361) (lf 138003608895536) (lf 16577798361) (lf 16577798361))) (node (node (lf 14295408787) (lf 119855693643830) (lf 846759197344481302) (lf 14295408787)) (node (lf 12617924756) (lf 954849988864278558) (lf 7674701321951836094524) (lf 12617924756)) (node (lf 12691792317210438565960) (lf 1026937270790029396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244321) (lf 124809335406672) (lf 3244321) (lf 3244321))) (node (node (lf 34636831121423) (lf 116557293273172) (lf 846764694902669338) (lf 34636831121423)) (node (lf 12685025441) (lf 963864885774172204) (lf 12685025441) (lf 12685025441)) (node (lf 1062977070778040484) (lf 1022425976594284558) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375445) (lf 7231844329804901122060) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 8925921308) (lf 7231844330904412749838) (lf 188423)) (node (lf 3825606697) (lf 8456159260) (lf 122056528560160) (lf 3825606697)) (node (lf 44535388921869) (lf 6443089974) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 1130522264463933472) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 918828890909671468) (lf 999887088138846228) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 8412490003615593103390) (lf 999902482509824038) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 1026922977138868282) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 127558583386168) (lf 3162371) (lf 3162371))) (node (node (lf 963857191877664902) (lf 102259816349703) (lf 990879889018322966) (lf 963857191877664902)) (node (lf 1531963) (lf 86869875097630) (lf 990900782423916606) (lf 1531963)) (node (lf 190221619183642) (lf 119855224062042) (lf 190221619183642) (lf 190221619183642)) (node (lf 3457327) (lf 5903597691702104670220) (lf 3457327) (lf 3457327))) (node (node (lf 122608365592727) (lf 9060614240) (lf 120957419438106) (lf 122608365592727)) (node (lf 55531042054213) (lf 954858784151748654) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1022420479438716948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 7969786150348663422988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 117656804573212) (lf 7969786151448175050766) (lf 598057)) (node (lf 11745468587) (lf 1026932871938015260) (lf 7305793446681575456800) (lf 11745468587)) (node (lf 130306960629957) (lf 119853210615862) (lf 130306960629957) (lf 130306960629957)) (node (lf 974931) (lf 124809335046180) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 94566456066055) (lf 999895884231999508) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 86866653528094) (lf 990895283926171696) (lf 8781442908838841073806)) (node (lf 990910679573102740) (lf 954875279644983372) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260685) (lf 122058407960636) (lf 3260685) (lf 3260685))) (node (node (lf 10805780629) (lf 102263037575173) (lf 990888685111476246) (lf 10805780629)) (node (lf 33539064438813) (lf 783720901618548780) (lf 990910678565584966) (lf 33539064438813)) (node (lf 121510666338508) (lf 124803965206540) (lf 121510666338508) (lf 121510666338508)) (node (lf 3391803) (lf 7674512144379207122956) (lf 3391803) (lf 3391803))) (node (node (lf 87046200935750735069642768) (lf 9060728944) (lf 936852081955274778) (lf 87046200935750735069642768)) (node (lf 8412670172896167501956) (lf 918829986730311726) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 893027) (lf 1130494776001740822) (lf 893027) (lf 893027)) (node (lf 3211625) (lf 990896381021896716) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 6936651389728249266190) (lf 548875)) (node (lf 125905692565667) (lf 981879282806915100) (lf 14899970074) (lf 125905692565667)) (node (lf 7047028807) (lf 981880384734838830) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 15234170906) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 86870344515614) (lf 5903633724897170210836) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 117654187327516) (lf 7674638258362913259556) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 8486421110491804434490) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1022420481317765168) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 95666572345390) (lf 999906879348441108) (lf 10134659219)) (node (lf 1466419) (lf 918821191845249054) (lf 972881979022753848) (lf 1466419)) (node (lf 135804653068439) (lf 8456503374) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326231) (lf 124809469526084) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477269) (lf 126452763508814) (lf 999907978994302998) (lf 33537319477269)) (node (lf 11732696719070832541726) (lf 837764097147093036) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1859747) (lf 124804099424270) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 846753699786342412) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 8926396423) (lf 891790796242763790) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 95665028186140) (lf 7010555469509138186272) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1026922976333217846) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 1022413883174158368) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 86870479208478) (lf 120956211380244) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 125352782102556) (lf 846767993437749286) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 963872581281824826) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 138001326243896) (lf 2056379) (lf 2056379))) (node (node (lf 47832447000599) (lf 125353251864630) (lf 972859988789903382) (lf 47832447000599)) (node (lf 34638441930791) (lf 954849990877544478) (lf 7969876248729490063420) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 1026938369496318038) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195173) (lf 138003609157712) (lf 3195173) (lf 3195173))) (node (node (lf 34636696838159) (lf 117656670568534) (lf 936836688792256538) (lf 34636696838159)) (node (lf 104466222547104) (lf 1035922479141093420) (lf 104466222547104) (lf 104466222547104)) (node (lf 57731273252903) (lf 138003474399246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 999887087601975308) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 112155286536199) (lf 990879888481452046) (lf 1237127)) (node (lf 11879653543) (lf 963872580610506780) (lf 7674692299359418548256) (lf 11879653543)) (node (lf 12249124497688531386380) (lf 8456355894) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913457) (lf 138003608764448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938911371) (lf 981879285692973100) (lf 7969732111551181389844) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 783713200205316126) (lf 990896382766727206) (lf 91277957943849737030778894)) (node (lf 121510599237843) (lf 102263038017594) (lf 121510599237843) (lf 121510599237843)) (node (lf 3514795) (lf 1022424880169648188) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 963872583899070522) (lf 999889287296352278) (lf 2214797335)) (node (lf 34638576050203) (lf 1035914783230836766) (lf 990910678028714046) (lf 34638576050203)) (node (lf 122610379350219) (lf 126452293746784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 7969633027961332547596) (lf 3244337) (lf 3244337))) (node (node (lf 999903581619609750) (lf 125353251962980) (lf 882802288551657498) (lf 999903581619609750)) (node (lf 97926681115941660810297348) (lf 1035923578652377134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 1022435872601735188) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473761) (lf 855760899175546892) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384583) (lf 6442680327) (lf 855761998687174670) (lf 1384583)) (node (lf 11745452195) (lf 116553870327836) (lf 8560172043696106668064) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 119855223881782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 124805710282790) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 837765197128482862) (lf 972858889278521364) (lf 5436219409)) (node (lf 1450033) (lf 86867861487646) (lf 999903582692556848) (lf 1450033)) (node (lf 47834326425623) (lf 963882478899740748) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 1022424880303865918) (lf 3211535) (lf 3211535))) (node (node (lf 17044376608787) (lf 112159112151116) (lf 972859988790149142) (lf 17044376608787)) (node (lf 1423171021246398492) (lf 954857684640120876) (lf 8560262142076933308496) (lf 1423171021246398492)) (node (lf 122610177982622) (lf 1022413881831981068) (lf 122610177982622) (lf 122610177982622)) (node (lf 3522875) (lf 8559955859918876213260) (lf 3522875) (lf 3522875))) (node (node (lf 10805829785) (lf 918821190502694940) (lf 1044938474622779418) (lf 10805829785)) (node (lf 56630687948871) (lf 8412634127599762243630) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 1022420479572934678) (lf 909387) (lf 909387)) (node (lf 3359083) (lf 990910674673270796) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 7969669057857863204878) (lf 1204357)) (node (lf 15369314469) (lf 94565516541980) (lf 6936714450018637217824) (lf 15369314469)) (node (lf 5973352521) (lf 95665968119854) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 138001460477978) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 86870478929950) (lf 7010438369321756573716) (lf 11476787339)) (node (lf 95119232770189) (lf 117656200593436) (lf 7674728330355460833316) (lf 95119232770189)) (node (lf 62128917192721) (lf 963872580610670650) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 1022425978875985968) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 102263641554998) (lf 999917874464882708) (lf 14161207443)) (node (lf 1466515) (lf 954849988058923038) (lf 122059749982264) (lf 1466515)) (node (lf 9076798002144061571222) (lf 8456634446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 1022435875957178438) (lf 3277083) (lf 3277083))) (node (node (lf 10478020865789331144716) (lf 8926511182) (lf 990910675344359446) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 1026915279751987244) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 1022407284896333838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457357) (lf 120955674509324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 86870478536732) (lf 122055320354830) (lf 303109)) (node (lf 1384489) (lf 5234933788) (lf 990888685782564896) (lf 1384489)) (node (lf 6107537483) (lf 112155421147190) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 1022420480244023328) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 86870479323166) (lf 6125039689778361270292) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 6420241643651337650206) (lf 936839987327336486) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 8486484160886587736122) (lf 14295916691) (lf 14295916691)) (node (lf 25502253116) (lf 124808529051704) (lf 25502253116) (lf 25502253116))) (node (node (lf 84023517438318590189256710) (lf 9060614198) (lf 6125039690877872898070) (lf 84023517438318590189256710)) (node (lf 34638307680279) (lf 963857189192777758) (lf 999913479102660668) (lf 34638307680279)) (node (lf 119311441764505) (lf 1026938370301657174) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162407) (lf 124809469689944) (lf 3162407) (lf 3162407))) (node (node (lf 88521357582479) (lf 119855693824090) (lf 1044923081459761178) (lf 88521357582479)) (node (lf 13356277955) (lf 1026915280557473836) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 124804502077460) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227993) (lf 990882087370522636) (lf 3227993) (lf 3227993)))) (node (node (node (lf 139271) (lf 9060335644) (lf 6936723447322287325198) (lf 139271)) (node (lf 15637815465) (lf 1035930175722176540) (lf 8560136014899087638560) (lf 15637815465)) (node (lf 112713566560397) (lf 116555749425206) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 124805576065060) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 783713206245908614) (lf 1026915282100977708) (lf 6936723450620822208532) (lf 783713206245908614)) (node (lf 131403519221903) (lf 7895990176750040891422) (lf 846773490995888176) (lf 131403519221903)) (node (lf 121510599237829) (lf 112156629123148) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 936852083230507068) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 102263641866298) (lf 7305658333195195957270) (lf 3825410069)) (node (lf 11584825526706189451290) (lf 7527055302971760164908) (lf 7674737355146901635140) (lf 11584825526706189451290)) (node (lf 1126021967399051474) (lf 125352782200932) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522871) (lf 5903624713299868942348) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 125353386295396) (lf 103358120001562) (lf 1318945)) (node (lf 117111747322053) (lf 7822257252446690033710) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960214593576) (lf 138003608666132) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424613) (lf 122055186382860) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384581) (lf 125351036682247) (lf 7969840194643703595022) (lf 1384581)) (node (lf 12550758539) (lf 125351037091868) (lf 8560181050895361425440) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 8456503350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1022421580158320678) (lf 2023635) (lf 2023635))) (node (node (lf 14026940559) (lf 954858787440328750) (lf 7010609506107596963860) (lf 14026940559)) (node (lf 62125695672337) (lf 86869874753566) (lf 990906279042613296) (lf 62125695672337)) (node (lf 122610110882003) (lf 1035940071998275660) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326223) (lf 1130522266477199422) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 1035940071326973957) (lf 7674692293861860409366) (lf 50031738724379)) (node (lf 1548461) (lf 1026915279751790636) (lf 1044956074325377112) (lf 1548461)) (node (lf 53332287299617) (lf 1022421578413490188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 6124994649384040972300) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 981871586225405980) (lf 972881979022753818) (lf 11208532131)) (node (lf 118210990497987) (lf 1035923578652573742) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 1022431474689376278) (lf 614443) (lf 614443)) (node (lf 3375473) (lf 666610811921399822) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 720654007852548110) (lf 1204359)) (node (lf 30239724216359) (lf 918829986595848220) (lf 747685502832132128) (lf 30239724216359)) (node (lf 14027399367) (lf 1035923580263383086) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 124809065988122) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143965709) (lf 963857190736281630) (lf 738671705165348884) (lf 42333143965709)) (node (lf 130304007577765) (lf 119854284357660) (lf 1044956070835716132) (lf 130304007577765)) (node (lf 114912656949392) (lf 102262098214970) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023639) (lf 1130522265537675312) (lf 2023639) (lf 2023639))) (node (node (lf 83418980732527781374738436) (lf 5234933767) (lf 720658405899059222) (lf 83418980732527781374738436)) (node (lf 12685041813) (lf 1035914782559551518) (lf 127558113624120) (lf 12685041813)) (node (lf 1777753) (lf 981901275455766612) (lf 1777753) (lf 1777753)) (node (lf 3490079) (lf 138003609075782) (lf 3490079) (lf 3490079))) (node (node (lf 18144022454287) (lf 1026937272199315540) (lf 738678302235164698) (lf 18144022454287)) (node (lf 1564861) (lf 8412670155297269645356) (lf 1564861) (lf 1564861)) (node (lf 130307766132901) (lf 846754801915494414) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440975) (lf 6493974566855176880140) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 95666437472284) (lf 6493974567954688507918) (lf 1351813)) (node (lf 7046766631) (lf 6442893340) (lf 855771894291824672) (lf 7046766631)) (node (lf 13758980235) (lf 1026932871938015286) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 1022425977802244128) (lf 8523735143) (lf 8523735143))) (node (node (lf 43433863553039) (lf 94566925910060) (lf 7010483405318030360596) (lf 43433863553039)) (node (lf 26941189316623) (lf 774706002561171486) (lf 7010609516003201613862) (lf 26941189316623)) (node (lf 14698569923) (lf 1035930175722487866) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 15235514424) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171532435) (lf 9060728886) (lf 7010483406417541988374) (lf 118208171532435)) (node (lf 1405154423445192728) (lf 981871587702292510) (lf 1044956072446328892) (lf 1405154423445192728)) (node (lf 14564368537) (lf 119854284406874) (lf 14564368537) (lf 14564368537)) (node (lf 3309863) (lf 16846143708) (lf 3309863) (lf 3309863))) (node (node (lf 122606352326799) (lf 125353251864672) (lf 846767993437601818) (lf 122606352326799)) (node (lf 14161600707) (lf 94566456623148) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 792714904921833492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 990883186882166796) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204817) (lf 116557292929052) (lf 999890386271125518) (lf 204817)) (node (lf 3959791659) (lf 954875276826345500) (lf 7969849211738563002400) (lf 3959791659)) (node (lf 114912724033677) (lf 1026938369496236086) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 1022424878559035428) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 94566926385196) (lf 7010555462912068419604) (lf 2214731791)) (node (lf 131403384938639) (lf 8486285987109820284958) (lf 1044931877552980016) (lf 131403384938639)) (node (lf 990910679573217476) (lf 112158642389068) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3326217) (lf 1130522266342981692) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 1035930175722176519) (lf 999890386807996438) (lf 5973155865)) (node (lf 1126004373065261226) (lf 783720899605282860) (lf 122060556238916) (lf 1126004373065261226)) (node (lf 121510733455565) (lf 666609717308719116) (lf 121510733455565) (lf 121510733455565)) (node (lf 3277113) (lf 666609714423037964) (lf 3277113) (lf 3277113))) (node (node (lf 53328528793617) (lf 126452293746693) (lf 14764408858) (lf 53328528793617)) (node (lf 7822338331541218279556) (lf 8412553062806469427246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 1022405086409916438) (lf 15638241481) (lf 15638241481)) (node (lf 3424615) (lf 990895281510252556) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646737) (lf 8926396444) (lf 7969849201842958352398) (lf 1646737)) (node (lf 33538393350187) (lf 963886874261880860) (lf 8560226086891635212320) (lf 33538393350187)) (node (lf 12322920481182758551566) (lf 126451354222646) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056371) (lf 1022435873809694758) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 95666572099630) (lf 990895282047123476) (lf 11879587985)) (node (lf 97318524526761) (lf 8043618172535514284062) (lf 122060556075056) (lf 97318524526761)) (node (lf 122610110881943) (lf 117654187327566) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277077) (lf 138003609010238) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 116553870327813) (lf 7674701301061115166742) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 7527109346167288709164) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1022435872064864268) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 7674521151578461880332) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 86869874556956) (lf 891820483057057818) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 8043735274921919152174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 124809469149206) (lf 2056429) (lf 2056429)) (node (lf 3482023) (lf 7010429358823966933006) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 6124994650483552600078) (lf 548871)) (node (lf 10773348921001831055364) (lf 94563234840604) (lf 972891874627551258) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 963865984212058158) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 124805575901210) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 8455946247) (lf 990906276760911886) (lf 1138699)) (node (lf 33538393350157) (lf 116555749425180) (lf 1044957170078908448) (lf 33538393350157)) (node (lf 62127843434573) (lf 7896125300132025040954) (lf 62127843434573) (lf 62127843434573)) (node (lf 958565) (lf 1044959919260631078) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 95665967710213) (lf 990896381558767636) (lf 1543675923)) (node (lf 11879686313) (lf 837756400565698590) (lf 122058407641144) (lf 11879686313)) (node (lf 122609976631447) (lf 1035947767908483150) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 1022435875822960708) (lf 3227927) (lf 3227927))) (node (node (lf 33537051025429) (lf 9060483150) (lf 999906879482658838) (lf 33537051025429)) (node (lf 69823216672815) (lf 8412553061706957799468) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 1044959917515800588) (lf 1876195) (lf 1876195)) (node (lf 3211591) (lf 747674506507796492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3506559) (lf 846754799297970190) (lf 1335443)) (node (lf 127005338443943) (lf 95663954444316) (lf 8560036935707285307424) (lf 127005338443943)) (node (lf 15638012101) (lf 963872580610506806) (lf 15638012101) (lf 15638012101)) (node (lf 892973) (lf 127558583386138) (lf 892973) (lf 892973))) (node (node (lf 81000834017453136398098436) (lf 1035914782559158279) (lf 855765297221812244) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 8456503324) (lf 990888686185218086) (lf 130303739076749)) (node (lf 1728595) (lf 8486457139288823463994) (lf 1728595) (lf 1728595)) (node (lf 1908953) (lf 1044959919931719728) (lf 1908953) (lf 1908953))) (node (node (lf 14295441557) (lf 119855827861558) (lf 855766396733440022) (lf 14295441557)) (node (lf 11946721428) (lf 8412670147600688250910) (lf 990896384243122236) (lf 11946721428)) (node (lf 103971162662587912732344344) (lf 1035944470044786772) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277089) (lf 138003474939984) (lf 3277089) (lf 3277089))) (node (node (lf 17044242358287) (lf 117656670437462) (lf 855771894291628058) (lf 17044242358287)) (node (lf 1548465) (lf 8412697176895033917484) (lf 1548465) (lf 1548465)) (node (lf 1044961022799544484) (lf 1022431474152505358) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424597) (lf 7674566187574735667212) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 9060139036) (lf 7305631307199385174030) (lf 319495)) (node (lf 7046832169) (lf 918836583665713180) (lf 1044923081459957792) (lf 7046832169)) (node (lf 44535388872717) (lf 125351037091894) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 124809335013408) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723245044590043142) (lf 918828887084204039) (lf 8560009907512451268628) (lf 81605370723245044590043142)) (node (lf 91277957880799342247591950) (lf 8486276979910565527582) (lf 8560136018197622521894) (lf 91277957880799342247591950)) (node (lf 12544308436063486623812) (lf 1026922978078392378) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195139) (lf 855787289937690684) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 102263641718842) (lf 999887088273063958) (lf 963857191810515078)) (node (lf 34638710399019) (lf 8486529181489698734110) (lf 990906279982137406) (lf 34638710399019)) (node (lf 190221619118106) (lf 1035953265466703968) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522863) (lf 6124958620587021942796) (lf 3522863) (lf 3522863))) (node (node (lf 122608365592719) (lf 8926511200) (lf 122056931065882) (lf 122608365592719)) (node (lf 55531042086981) (lf 981880382318624814) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1022424877485293588) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 990888684440387596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 119852807454727) (lf 990888684574605326) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1035940071326973980) (lf 7674728328156437577760) (lf 11611234467)) (node (lf 121509793800333) (lf 1026940568519524406) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 124809469263908) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 95666437537838) (lf 846758097833099284) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 954849988058726430) (lf 999902483180912688) (lf 8781505959783715651726)) (node (lf 1761367) (lf 963882476886474828) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 138003608993852) (lf 3293453) (lf 3293453))) (node (node (lf 14563877013) (lf 102263507894330) (lf 999895884366217238) (lf 14563877013)) (node (lf 4094124077) (lf 837764092583657516) (lf 8560262136579375169606) (lf 4094124077)) (node (lf 14832795852) (lf 1022405085738827788) (lf 14832795852) (lf 14832795852)) (node (lf 3440955) (lf 7969660049559096819724) (lf 3440955) (lf 3440955))) (node (node (lf 10625756950164884652056) (lf 774706000279355420) (lf 972880879511109658) (lf 10625756950164884652056)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1022413882503069718) (lf 893003) (lf 893003)) (node (lf 3228009) (lf 999903580276637708) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 7010438366023221690382) (lf 286739)) (node (lf 15369281699) (lf 94564442800156) (lf 127558113624090) (lf 15369281699)) (node (lf 5436416069) (lf 1026916379263762478) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 103360737280026) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 86870478733342) (lf 6051207677487115059220) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 1026938369496236060) (lf 120957285367844) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 918836586081779770) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 1022421580829409328) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 102258474139653) (lf 990906277163565076) (lf 12013707411)) (node (lf 3959873587) (lf 8412634118803669221406) (lf 120959030247480) (lf 3959873587)) (node (lf 135804116066455) (lf 125352782102606) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162395) (lf 138003609059396) (lf 3162395) (lf 3162395))) (node (node (lf 33537319477261) (lf 8926396494) (lf 990906277297782806) (lf 33537319477261)) (node (lf 11732696719070564040734) (lf 7822338316140471222316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 137998238957582) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 855760899175301132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 86863432089605) (lf 936826793187557390) (lf 1089541)) (node (lf 1035920284480454790) (lf 95665967710236) (lf 7231916398394055458848) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 1035930175722176566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 124805307629600) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 86869874556933) (lf 122055723008020) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 126451354222620) (lf 855775192826708006) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 8486466146488078221370) (lf 14430150867) (lf 14430150867)) (node (lf 25502318700) (lf 124807320944696) (lf 25502318700) (lf 25502318700))) (node (node (lf 47832446984211) (lf 126450682740741) (lf 120956345597974) (lf 47832446984211)) (node (lf 34638441930775) (lf 8043744273325080887326) (lf 990899682778054716) (lf 34638441930775)) (node (lf 12691792317210304249880) (lf 1035945568885276758) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227941) (lf 1044959922079203408) (lf 3227941) (lf 3227941))) (node (node (lf 10551816850933027127318) (lf 117656670683222) (lf 972865486348091418) (lf 10551816850933027127318)) (node (lf 1597507) (lf 94565516967980) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 124809469083662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 8560009903114404757516) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 112159246352412) (lf 999887087736193038) (lf 1368199)) (node (lf 15637749927) (lf 981886979388424220) (lf 7969840204539308245024) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 981901273039798326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722499121) (lf 1044959918857977888) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6420178585566483398790) (lf 94566926254124) (lf 990882087907393556) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 6862972508620426952734) (lf 999903582021468198) (lf 97318524510351)) (node (lf 119311307530389) (lf 954875276826361932) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 1130511271226540092) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 981886982274367546) (lf 747680005273993238) (lf 3825410071)) (node (lf 11584834534455804051498) (lf 86869875228702) (lf 999917877283455038) (lf 11584834534455804051498)) (node (lf 121510733439179) (lf 8456634464) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260721) (lf 990869992742436876) (lf 3260721) (lf 3260721))) (node (node (lf 999903581619609742) (lf 125351842578439) (lf 936845484885409818) (lf 999903581619609742)) (node (lf 117111747289283) (lf 95665028251694) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243881) (lf 124809334915092) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490145) (lf 936825693676175372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646727) (lf 9060483100) (lf 882783596854050830) (lf 1646727)) (node (lf 12550791339) (lf 117653516173340) (lf 7674737335355692335136) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 125351037239350) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13651122103079349665842) (lf 846767996055027750) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9731956877) (lf 837765192095219719) (lf 120956211626004) (lf 9731956877)) (node (lf 62125695688749) (lf 1026907583170396190) (lf 7674728336952530599984) (lf 62125695688749)) (node (lf 12618104419557713788998) (lf 981896876469731404) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244303) (lf 1022425979815510078) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 112159246368844) (lf 120956345843734) (lf 32437673631771)) (node (lf 1548475) (lf 963864884029079596) (lf 122060556337232) (lf 1548475)) (node (lf 122610177982622) (lf 124803965452300) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309885) (lf 675616911664529420) (lf 3309885) (lf 3309885))) (node (node (lf 10805829777) (lf 86866653331484) (lf 882809985133166618) (lf 10805829777)) (node (lf 98530627489893313900199942) (lf 954858784151945262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1022421579084578838) (lf 909355) (lf 909355)) (node (lf 3391851) (lf 999917873928011788) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 990874390923231246) (lf 1335429)) (node (lf 15369347237) (lf 94566456066076) (lf 7010501426313609642016) (lf 15369347237)) (node (lf 7047094345) (lf 1026916380069101614) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 124807723647002) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 954849991481524254) (lf 7674521155976508391444) (lf 13624270987)) (node (lf 103915460059277) (lf 119853210615836) (lf 7969876235535350530084) (lf 103915460059277)) (node (lf 101553901283135817486237712) (lf 102261024473146) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 1022431476434206768) (lf 7986798647) (lf 7986798647))) (node (node (lf 945853788350218387) (lf 112159112134710) (lf 122060555845652) (lf 945853788350218387)) (node (lf 12550824099) (lf 963857187447881758) (lf 120960775290936) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 963886874932985940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375389) (lf 1130522267014070342) (lf 3375389) (lf 3375389))) (node (node (lf 10478020867438799912972) (lf 8456355847) (lf 122060555862038) (lf 10478020867438799912972)) (node (lf 105015911243935) (lf 94566456344620) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280612) (lf 1022408384407977998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490125) (lf 122055186137100) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 94560953008133) (lf 1044913185855062030) (lf 565253)) (node (lf 2751782949) (lf 116553870131228) (lf 999895885037305888) (lf 2751782949)) (node (lf 6107553867) (lf 954875276826345526) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 1022421579755667488) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 783720902088310828) (lf 6493974571253223391252) (lf 918828891447050372)) (node (lf 1433647) (lf 774706000950558750) (lf 972868784883171366) (lf 1433647)) (node (lf 14698602707) (lf 981886980865081402) (lf 14698602707) (lf 14698602707)) (node (lf 208914994790460) (lf 138002668585016) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517546404981246148614) (lf 8456159237) (lf 6493974572352735019030) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 963857190132301854) (lf 990910677894496316) (lf 34638307581975)) (node (lf 14564384969) (lf 117656200806486) (lf 14564384969) (lf 14564384969)) (node (lf 3211559) (lf 138003609223256) (lf 3211559) (lf 3211559))) (node (node (lf 105014166282391) (lf 119855828041818) (lf 855774093314916378) (lf 105014166282391)) (node (lf 13624713411) (lf 1026915281496997932) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 1022405086275698708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277145) (lf 6494001588452941152268) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204807) (lf 116553869918213) (lf 7674593210272011567118) (lf 204807)) (node (lf 1044931881915957412) (lf 102262098051100) (lf 7231979448788838760480) (lf 1044931881915957412)) (node (lf 121509793849485) (lf 116556688949302) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 846766896543399972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 783713206178758790) (lf 1035922479140667397) (lf 7010510426915794632724) (lf 783713206178758790)) (node (lf 96218744414351) (lf 8043564129339985739806) (lf 855780690384846896) (lf 96218744414351)) (node (lf 121510599237781) (lf 1026932871938031692) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 1022431477239513148) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 7674593214670058078230) (lf 5972893717)) (node (lf 11584834533905444192282) (lf 7822203208151649861676) (lf 7969885260326791331908) (lf 11584834533905444192282)) (node (lf 1126021967399051466) (lf 126452293828710) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178809) (lf 6051198665889813790732) (lf 3178809) (lf 3178809))) (node (node (lf 18144022470681) (lf 126451354222597) (lf 104457765847066) (lf 18144022470681)) (node (lf 125907840344261) (lf 7896044228741662457902) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257893) (lf 1044959918052671508) (lf 15638257893) (lf 15638257893)) (node (lf 3457381) (lf 7010609501709550452748) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646725) (lf 125353386082332) (lf 990895281644470286) (lf 1646725)) (node (lf 6862972516324592599178) (lf 126450682937372) (lf 7969930276531855818784) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1035953265466703926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 1022424878693253158) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 954858787574546478) (lf 7231970434992514236436) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 837756397344473118) (lf 999913478297354288) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 112158642667596) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178773) (lf 124809335259198) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 112159112429644) (lf 7969840199041750106134) (lf 50031738740763)) (node (lf 1564735) (lf 1035922479140749356) (lf 127558248792168) (lf 1564735)) (node (lf 193520556769360) (lf 1022424876948422668) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 675616913677795340) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 86867861291036) (lf 120959030247450) (lf 11476967587)) (node (lf 127008023060679) (lf 95665028448302) (lf 127008023060679) (lf 127008023060679)) (node (lf 13355938164704931299370) (lf 1022435872735952918) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3408241) (lf 5903624714399380570126) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 738668406630465550) (lf 1597575)) (node (lf 56628540203047) (lf 95662746484764) (lf 6936723457217891975200) (lf 56628540203047)) (node (lf 14564270279) (lf 95665968250926) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 15235514394) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217805837) (lf 86870479077406) (lf 747678904554307604) (lf 42334217805837)) (node (lf 103915728511117) (lf 119855223881756) (lf 792724797640802342) (lf 103915728511117)) (node (lf 114912656949392) (lf 102263037739066) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781975) (lf 124809335144496) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981044251920580612) (lf 9060335670) (lf 747680004065935382) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 86868935426078) (lf 127558247841848) (lf 12013838485)) (node (lf 53332287348821) (lf 1026937269984690260) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522847) (lf 1044959921408114758) (lf 3522847) (lf 3522847))) (node (node (lf 34636831121435) (lf 1035944469373550597) (lf 747685501624123418) (lf 34636831121435)) (node (lf 12819243169) (lf 954857686519414828) (lf 12819243169) (lf 12819243169)) (node (lf 128108474179749) (lf 1022420479036063758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457359) (lf 720652909951582220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 95660598853639) (lf 720654009463209998) (lf 1613957)) (node (lf 3288670245) (lf 125351036895260) (lf 936836688792453152) (lf 3288670245)) (node (lf 14698504387) (lf 112157702848566) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 1022431475360464928) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863667727) (lf 837764092583575557) (lf 7674566191972782178324) (lf 43433863667727)) (node (lf 34637904994319) (lf 7822194193255813709854) (lf 7231970444888118886438) (lf 34637904994319)) (node (lf 14698569875) (lf 102262098362426) (lf 14698569875) (lf 14698569875)) (node (lf 210015244697662) (lf 16846127160) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 711652314142883974) (lf 918836587491065914) (lf 7305631311597431685142) (lf 711652314142883974)) (node (lf 171527639580696) (lf 981871588641816606) (lf 1044957171957956668) (lf 171527639580696)) (node (lf 977398781112287384) (lf 119855223930970) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3375405) (lf 127558584336488) (lf 3375405) (lf 3375405))) (node (node (lf 122608365609119) (lf 126450683084805) (lf 855775192826560538) (lf 122608365609119)) (node (lf 8338874188302428700867) (lf 837765192095285294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1022413882368851988) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 6936768482219049484300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335889) (lf 117653515763717) (lf 6936768483318561112078) (lf 335889)) (node (lf 3154468899) (lf 963882476215304220) (lf 990896382364074016) (lf 3154468899)) (node (lf 130306960662733) (lf 1035945568885194806) (lf 130306960662733) (lf 130306960662733)) (node (lf 958547) (lf 1022425978070679588) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 94565516541959) (lf 7231916391796985692180) (lf 3288473615)) (node (lf 131404458745999) (lf 783713204097630238) (lf 7010609521500759752752) (lf 131404458745999)) (node (lf 990910679573217428) (lf 8412670172889455689804) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178765) (lf 120958896332860) (lf 3178765) (lf 3178765))) (node (node (lf 10268893333) (lf 102263507779642) (lf 8560036930209727168534) (lf 10268893333)) (node (lf 1126003273486450858) (lf 8412499018511429255212) (lf 7969930297422576746566) (lf 1126003273486450858)) (node (lf 121510666338508) (lf 1022398488668962828) (lf 121510666338508) (lf 121510666338508)) (node (lf 3309881) (lf 6936642381429482881036) (lf 3309881) (lf 3309881))) (node (node (lf 53328528777241) (lf 126452897923174) (lf 14898626586) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 8486340039101441851438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 1130491477466808342) (lf 15638241449) (lf 15638241449)) (node (lf 3457383) (lf 999902480764993548) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384601) (lf 7516422151) (lf 990896381156114446) (lf 1384601)) (node (lf 26941055131661) (lf 981901273039798300) (lf 990910676015448096) (lf 26941055131661)) (node (lf 12322920481182758518798) (lf 126452293746742) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1859795) (lf 124809335062566) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1026916381478387758) (lf 999902481301864468) (lf 14027071633)) (node (lf 11879702701) (lf 837756398552432670) (lf 855787287454646328) (lf 11879702701)) (node (lf 135804250415303) (lf 1026938369496236110) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293461) (lf 1044959920871243838) (lf 3293461) (lf 3293461))) (node (node (lf 18143888236565) (lf 116557158711374) (lf 7969849206241004863510) (lf 18143888236565)) (node (lf 34638576082975) (lf 837764093925867564) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 124809334849548) (lf 827491) (lf 827491)) (node (lf 3260741) (lf 7969669056758351577100) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 783720896249823260) (lf 936856480001851418) (lf 1351717)) (node (lf 8486466154191170060422) (lf 954858784957300782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 138003608682518) (lf 1941707) (lf 1941707)) (node (lf 3506545) (lf 990873291411587086) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p36764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80aa5fd4a50ab2185425f84bd04d6099c01654bd83b615eaa5dc3bd076a1372a5cc319062e511aa51c37d28e91fbe34c94a28f5f20243d745f78c72121c2fb87ef08f51e863e887a0a96f0404042476d8eee1db23efc7fd0fbd52d61be9420a9670c3c1bd834e903b20743b186bd0cce0d3aa58d3c3101d52be3c994ad90261f2aa55c80f0f33207c3cc54258b025092a54c68f0c7a1aeaa53c0f301a15296305867f0ab1528e098833aa9430fb42d754438f9e510aa4fc629013e4e9aa4ec36b264d526e2138084a70310ec258855d0ab14dfe356937f06be4e0418b831928951c3e405870ea9331c9ca4bc6d900cd4dfe356861304e609d49bf54958e4a1d6e403875a8fdf1fbc409879aa9271ee43afc7c70ebd524631b87bca91f1b4435d548d83020a32a45c6370d751fc63f885f6a8931ab43418317063251242ad5489882a500a365c6cb10211efe24386568da3207441086d10d96203c3df9423a846521e2f386b4a85b10d4312942ca90b1ab4137839106b9520e1ed846c8f7b1f3c3de9442a8c7518c3d754158d06137a3dec7bd0d761b4432d9414a903207c3de54438a8e15142f69442a8ff1ab413a835ea8fb01f404081f0a8f70e8c9a854798c861b029c2d3850f3151de0989182a8eb1a4c35f47cf903a208436886cb101e1efca3a46cd8d9a1f3aa00c06728020d0aa3ac5470a8a179ca39c65f0d5d51c60ed9146a8df18dc34986baa8db147c278546b85da0eb2a34c62728ba1aeaa33c4b3096a00b2a1fc6ad287d1466356943c8a27146433a8512a8cb191434983870d79518e4048822a8c31abc3a3945f8d1e18f435e45b38b0216ca35cc6890d7151763a386b4a8b7093c12585a4a8b316242c6822c8fdb1b443f685f68d6f1adca2bc5f7101e207c3f647c38d9a1f0aa2ac62528a7514435793a1901e1b443de881d2741514621b86430cb6197c35d944f8942150aa26c8130f7d512e2209449887e00b2a23c43d087200b2250c4a10f7d5116a148822a887199435d54418b161634016543f87260d82a1ec4b70ad2156aa1dc6910d7550e640b87958ffa1e52a1bc61f090e10cc04f844ca86b1954a19c81110261fdaa18d3890fe94f8631793e0a85f10d4a16c8210d961efc40e86d1101e1abc32f8542a85718dc35e4747a81a2072367c6cf0e8d50a640487dca84f096c17782c4a71f4e3c2fb542587da16ca9dcd40905891b0e130838102ea4ee436154238a86197c3595421861e0d3aa0fc5e90bea195c15c847ca83b09841878356a83712a427754198c361abaa0bc4830ca5505640786aea827150c22687bd103e1e42a08d22d22c6066c8e5540f8f7a503640f880e8e8b1ff43a2540b84c20e0416686c328131d143fe8824a80f08ac324822ea80b013c11586492795500e1a0806728031d7436cc7f30db14ffe1da83fc816300e414f80b083cf054c084811b03ce4ff637c93fb901a1c8a9fcc4b70aa94fde07181e2a7eb04440878684a7df107424f44f589ea13ec3425271a7de49c42049276a7e74fcc914824924714fce1228247248d4fc620c841524f94fbe205841524dd4f5e2dc842127ad4fb62c485bb0c294fae0fa8218a7c701449f153e9a4b2103493153e78c5617829f2ce3d081238fa936d3e524ea101c93653e5881a104c93253e387760fea9f0c6ad04d218529ebc04f27ad4f7e123824324214f76122833ca7b70994317843b0c294f66406874aa7af08bc01583fea7ab107425153d380a2108404253d1854a4f329e7d3cd016618bc15653cd807202c2396c80d0e594f2602793c8a797092c02781f5045d4f26117801701091e164058784a78f1b4440786b6a78b1a4c1c486c29aaf10ac04245f39aae1adc40786d10ec620041a785f30cdd355e2f285e90cde0d3c40288090ecd349e1c993ba9a2301e429f4cf58952147c2774bb99aae349c5a68cf5072633245dc8d10a787207c3b14cf599ea355a9e0c30f0d264efe1ab93b7a73a1af267accf5155d4e969c18576a70b207c3e44bb98c862abc5dc93a510221aec250c6cb1041126e24d807d094133d667a86d1276d33d69c28cf519914e9e24293878866113267ac80f17730da435a86b3270e185c31086250d1233d45dc5385a70a2074368880f274d4df69be855aa77b12142bd53a7a74e4eee356826906e20d729dcd39d06a54ede40e9384a76b0c4419453b3817607229d8c1cd05a6072a9d7c51f0aed168e2c385a2a7531c1c40386eea7471aac21d8558a743190c21b86bb0cca150a9ccc38302de4e5e1b2825d06a54e0e9c487c89a4f355c9d18d2719920e0c9cb93a09aa30f440164d27a732349c40786d1103a4e0a693c311275133d66a88d2719ea4eb610b93ab8b0e0f6c2d453a98d5a0d7c13493a7a70e2ee29d1cd572732355c9d18cc9274e1b4440783630d6a189c1b98bb8a74f20749c18d56a74b1a4c63e53a386c64e86557939b82de4e6c368880f0d66196c33086bf273f0d449cec8210ecb204c3b2539b8ec620741a886670d7d4e0e9c186c0a7330e2463e539786d22aba9cac21706454e4e3de87bf0da21b2c407882127231abc2f186baa71f204c3f7538d861e0d529c5c4ab0a854e2640f881ca70f189c35a836b155d4e1663e86930d764e0e3218d10a7031564341835ea6ff15649bec4bd097e00b29bdc3bb08054de621983ed08f5) (ReplayFast.packedGroup 6 0x1214403552d8c4a5414a95d40f0d5d0d4ea588352aa4b03d406a551b81fe07c2a83c6cd0aed541625694ff886a150a35bc26106d21adaa75c245280553a612a85e0a9bb10dc2a154c186120c1c04242fb8daa1d4417d54bf896e154aa50c26106ad1e763ce87af09dd50be07980d4a84f05c4521541f876a0ffaa0ed38f0fb5502e0ac9402a79f1b14364538b886a4e2a46cd4ff11b112660248498a78f00c4a7453c18d5652fa2fbc4330bed4e6e323941e9b27012ca924d8b9b16364a0f3c17f03cd4df6355937ca6f300e49e7481f8d2a5282409c61b285d2036322940a90170da49cd480986fa4f02403c63f26f120062c0951a8ffb1aaca8247fb8d5a53aa3f9c18d278d1fc602294dc8b5f16042d747eb8d3a541a3f4c03529811f9e31d94268fb30de4a0e45958afe165208dc0330235081601a8204840f00d41034203806a080a1e5c03707950f2601b83c8879b00dc1e640a580620292050c0310141028e01880a2814f00c40534137808a04da09ac045026904e6022813882670114099411f8066047a060c0430181031602180c48187010c06140c78086031a111c0470445089602382248443011c11041218066048208ec03302390fc602483f087e701241f943ef80920fba2d8c5810b611c6640987188f27204c3c947d390261f4a337c81f0cdd1f4640f87d88f57207c3d5477f8fe61dfa39dc7f30e751cc63f987308dcb1fcc372474f8fe61d3a378c7f30de11e2e3f9878a8f13201c3f3477d900e1df239cc8070e711c1e40387068df7201c37d4777900e1e223aac7770ea91d0e3bb87428e3f1ddc38f47a98fa21ea23cbc7d10f2d1c763e8871c8e371f4438d47d58ffa1fc23e3c7fd0ff51e9e40487a68f0720243ea47758eea1e0a3ddc7750fd51e3e3ba87ba8ef71dd43c747718f8e1fa23b7c7c70edd1d463e387508e7b1f1c39e47338f8e1cca363c80d0d8d1cd6406877a8e23203438846c590161b1236ec80b0ee11b6e40587348cdf200433740678dba019a36ac6db00cd1b4e36a80668d931b4c03340118d920042363c6c70021165e2bf85968b3315fc2cc551780a2545aa8ac04b2a29542e2c5950aa9b70134a6d54a78096529aa02c24b2809501e0279406816303e4058545b8b0e516a9ffc05127fd54a6321943aa87b1aaca1e53f98d564fe29f5c24b27d54f5e12793d68457013c115422d809e08b2117c04f045d08ce027823287ff01441ff440380a2100a1fec05107f90fee02883fa88030144200537b80a24dea118c04f0461086601e82188aaf1aac2ab45558d5615521b0c6ad06c1156e355855a8aa71aac2a945598d56156205bc039016d02ce01c80b283fb16340fe43bf8b160efa094c03b0251034e02580d281af012c06b45c58b1217120a0c04d0281050e0268142828f01340a34145809a051206ac04b01a9033e02580ce81a3012c06840b5807202d205cc039017104fe026813e8b4b161c2d245a78b0e169a2e1c5890b8517062c485c08b7f16242df43df807e0f7a1eec03f07b90f8e01f83e287c300fc1f043e5807e0f921acc6ad06b10d6e356835a86bb1ab41ae435f8d5a0d7a2d4c5870b5154660259518a7031aac9c054a58d565292a2cc04f28b11b163628010893303b424c552783b6290a24cc4090931549606780952a47025c30a55218d0a045ca8e551f8c1a09d41398685097712e425d802caa3b183430580992881546e31e85b0aa3303d4a8a551787760ff2a8ac09701a1544e025804f05c9543ea8780510a255446219848508f9543e34e85130a2a0ef41fe550d895e1382a85c41f084a0efaa84c17f03163e52a83c5390a2d54162588684a003445c0c58ff09ea340d480081851ea1540e8d89145034e4132a80c38106f224e2a7fc8bd116e0de446054f18b02190434b950091b3236445e88b7118216043208697043e0984a7854ad870253fa408d4ad1021540610f85b0a9ff1914a0654fd82aa500aa7dc6870c421ac23a0c7fd0e8153e621b938aa43b061470151bb807600f49da50b5a34242dc0c28f9c9f37467c7cd81852169434e8dd90d302fe4872a7bc4ad0a895036358881da81a20723cfc7fd0f3d3e869e38fa1030a46929e3c17f03163e323b1d3c70ec513de27b8684a9eb00ec01e8326a9e709841bc834ea9e316c4a69834ea9df1d143b454ed846e3a1aa70d4e100cd53ae16782d306c153a603394e1014d539e01d803f09c214742bb47dd8fba20243ce54d58a6614423ebc7fd0fad16be31e85ae8daf201c36b8066893312643d1c7a300cd532603394c90405381634386210afe0c9c19281ff06c6165c3588ddf8faa202440a4ddb83d253542964d8b9bb636c46c7850b0336362a6edc1a1033a376c2858e249b2739347028d930a16069c6ef54e58f621c0e4058702a7b31aac9ec48039026200c33746f9901a1be29ecc56b1e391b8637093d905f5538e208852ea9c3534436a47b58f6a201ca6fc72503d553760838134a9b7058c09f53fba7f61b823a9c8090ea5201640488050cdd536640387b4a9af1c84375c80b0dd553563da88070e49534e3ef8768a9a3203437054cf8666500aa66c16901fa0212a65c0ff0109532639686d4a98f14bc36cc0670db21eda3d1c6d7100e1e8a397c8070e5d27564e989d501091b0e32286910d8553169c586892987179c35754c1847e)) (q (ReplayFast.packedGroup 6 0x4fa607d845d0939496637d86eea0871014821925924c64fa420b84132cbe496ab2cc59f07c1410e821925d24b25962b40c107023959fe27f9554acfb092c115567b88b21292b3cc5b907f959de2808142aceb18ac2d256738b72178292cd0430d4e4972821c41124ae105492d840524be116492c90432cdf03d424f52598822495c20a925b24be116420c92630822495c2059259076a10141ef859f242e163c20a925b00ca0ff424f85ab0b7203ec08092211f4648b40f982bd2cdd59c60848185023959be14282232cd60812b36c50b07f559ae36d872a8e671ccc37f5669866607cc112565fa4ae0ed4b2f83dcaccf022406180a32ccb53443765659a4c6104cb2c9256acc701e425156618236586409a565f88b2497ab2ec4d70251596e085817b026a1c1c389565989aa497ab2bc08f01de0342b2ac6bd2ca74e741a75651a86a1abaa4dc03f2935379602380451bc9358601980311ac1593e34886beac9b519c270564b8bc61af2b24cddf0b29591e0858132a51b08e411b928cac8b037c06e9230ac870234061564181d6038481e45d58daa1dc42ea563fa46a4be42ba92f4ac7b12ec28a45af8d1e517ca2285aeac770984164541f8836507ab1cc1f3040558de14d8218ac6b0f8423656338d0e5182b18c6932bc958be360962da70615eab15c54b2c4b1a74b1255ff833257fc2b9562986d6589e31386b4abff0dbc34e95ff0a965896356831106be1834342562382d214fc03e81f0ac4312a4264561f81ee02e2b0ec1610289586e07880d4ac331be438256178c8a1af2b0ac1a7208551b62428cea8f57147c3d5946cab8b0dbcae2561386d65846344953cac1f147c2bc560d8dca1bf2b05d4970f6e14aab04c6250d691eae2bc87ab0f91581e33285ed0a85581641388190d821afc2f1865b0d5d0ce60988338ac0732742428c8eac0301e409455ff833215c2afec38928e957ee1c586beab330e2cacc55f98c423312accc6450d810dc61b89598abef1a2435955f584ca0ac2af9c26505cd57c60ea83acabdf099430a55ed8c42189c5da55eb82e212ac2a255e9842e0ca2a8fc3112a3e0d723f7c21f0fdd579e3a6875b0685579635787470d7d578e3218b1eabc3547c1af55df8f9e05c454355dd8d3e1a12aedc62b0b4517c62f8854299e3189467855d9811e00b2aebc6270d5d575634d85c49837191460d54c38722530aae9c6432789574610b832aab9f057c09f55cd842e1692ae5d44529e157263499570ab8f160434b8804ab8b0c441ad55c386f63332ae0c1710f9f1f3c35f55bf84ea0d72adec3a923c156ee10b85a8ab7302fc32382c8ab6f066c0cf917eab6b179435755b38cde203a334c6690fa95266a4c81e2ab630c3c3f755af817e191ca8855ad82621a64a36c4a928d956ae30982b0ab530c3c1a855a782c60512ad2c0f708e1568e3158218ab1701eca93c07f03e1509e2f586ba98fb0f3c26e4af398fa31ccac58af31902509c9a88383071630c45e794c384de558aa13c3a32a4e4a0a63ecc7329862bcca13855d148630fc6408c7d2a62205c40788190f3e4e243669595189531f632d868718fa31e2ad0c0790949567e0b78350a84f2bcc63594c3284e158aacec3110649566e1d382e2ab27058409f54c398e6530c62a9593148556563219479090a5654a88559395e6320435581db2ae6318425b869d2b26312aabfc2170c5a16a2a61cc5518d61584255868929854e2e3449531281e4e2aa61caf318e6562c52181db02e24a0c2a287c307462064a61957eab2f4e0c2bc558b95e615c4640959718aa562c32d868718f2290c63ec587101630c4188836f0ffa0c8c34d821718fa2de431e958f86d651a2405c3831015562e52185712b2e31545798c7303b615cc25886ab0d3a312cac7958b103156661348358ab2f2bcc2b88c8118e6565c63095272ae5565e35584b70d3a312cac98a42ab2b06942bd559399021a24ac7880f271252a4a3c8bb907061624618959186221a12ac7c6b30d5e0da43108c3118f20c44ac6c5870d09562e366857b090a56269c08c3eab0f1a2428f86b30f4720442bc44978f46125aa13d4271902510c3e787c3295220645dc954318f2561631095838d0e1abaac0c09501ad55fe0b885470f862064359836906d630c49dd8b78aafb09ccabdc27528cd55e604893ccaaef082c1565571895655c2abac3e70a21559e34d9566aae71a24348851f2ade15e2ab1c36f06b9550e2eb952ea7270e44aa145e7a726150c2f385ed2ac555c634494c52726150c410956aa8c7518c278556f8f961f243659389272155b69c485432ad717b435d55698b8e0f9c2df55678bae555aab2c7c30a89558e35d956190421b2c35755578b7e170c2fc864928b6555c115555f89621372aaec7470d61556e32485beaab31ac43d4c7a91031555e0fa85a4aaab0ed41fd5553aa621214a83d5071031554635894b106a1553e25784dcaa9b093c115554b83f608aaaa4c6892a61551e1e4877500cd1eb636587ac87af18ac1eb85a2aa8b200c41046b788661ada3a8c7510da9550e1378358aa8303a436a875105f154fea0786b0aa7b189c358553b849208ec4005539896215741ed84dca98b513436594c4aa6f1b1c37655358e061b22a41c62b290554ce18283030109154e2ae84b10aa554c631286aeaa5f18ac1ed85a2900f) (q (ReplayFast.packedGroup 6 0x184c139827526f95b4e34986bcada3162434f96ccad9f138423384dead9b12bc34256cb8d2212b42f355cdaaba1aeaaddc4ad2b05207e2c0881eab071abca0794dc86730ce4517557b902e1f1c32954498ab61104a2454df8dae537a19cc339144d2f5e2e386528a331464309836086732f5c31b86bb10421b2c19c4c01887650f25f6c37506451d2e07282f7014253443a54bdf862a4fd41944bd98d7a17bc1a74bd58d3e16fa5e9c5d70d512d861f69529104a1e7c23d4b5ba9ba2d663e188190d692b6e31b861d091e194a514c5c705da1952512c5c72a5d288e15682b314430c240594a1b8d065abcabd835e93ff10ec21f83de8f7b186cac187bc91ef0f3c1df47bd8f7a0ce43e7836917b522e633b83228f9f186c35a47bd8c361f3c3de483f86220c8a0d7c71d035d1ef619c861b0d6a0dac5ae83110f79200610b862d05591ef61918217181d0f663e987f686e34e2435e43398c365b1c3de95310d6a1a1c19c8c0114425b1c47b8ab506222f5219cc7bd2a62196c409861b0d6a0d8c34386610cbe123c22188012d8e18dc19c8ab506d60dc447688f117ba2d4c10b862d06560f642d4437186d60d8c1888323064a049441f8b5f06e2349c1bb8adb0d7a209c36694bc907f0d8c8dd831106d6161c10b820f16b622e4258947f0ffa02dc016869d0d360f4c21f83bf16a22d645b083e70d76209441188270fbe1ebc36685b309e615ec199883b8306063c7c543399436186c31b836317da1af441287c70ca6171c32b8247104e1b344118753062228a419186a9042e1a744ff8a230aee0bd4290857b17da056c41d883f00ce1b5ca4b878f0e4a1d7450c852b03c60d0c19c48138c6e204c35d4a1b86c628945148a1b042e18b42d484db065528961b18841107a28945148a1b096218b410b95bb09be0f662d283d307b2049c09285df29360c8ca60831316aa02a401647cf86c61ad23dec7cf0c365b1c3de8bd5156a288250ec62b08da11d42d180fb0bbe177404247bd8f9e200430d87bd143a5b5455a86af17b21a1ca9c8bdc96af0c4c1914b55856a0ac4105826b005928765e98a1d156b0da435a47bd8f9e186c31b87bd0d6a1abc3438ab517a605d450e4ab5956a2d541ed96d306d20dac5a94b5597ba0d9c5af4ab596aa0f6c55a4b558c5e56ec55acbdd02ea28a23e7c61b0d6a2d5430d836316ae0dac357865b06220d6c1bb83930f9e0c441af82692d991f3e3e7817106be09a455a4b5786c62d5450e8bed0c6e2d5c41286bd17af1a4c50c4b5786220c8c192884123761ab430d86370f8e2d5cac18a28978319d43544b57824a161c1ed952f0c56083c2e386a1288e194c342848309a211b25aac61b2d8e2d5247bc36306d64e545ab48018c365b1c47b88012d962f545aac6b506225732400cb5511ee147430d86372da25b3c5e094190d6a197c32d868710020d241b487bd2da9200628e8bd717ba550ca9786bb17be171c41288230fbe1ebc40084f1066e2efab6ad38114492f065e9837d17815b3ea98865b0c6e5b3ab68cb550c362fb435a56cfada24e0e9c186ba97f750c435d4bed86220ddc1b1835a96ab14745fd86370d82209c36696d116aa186c35a86af0aee0d8c343848917da2fcc353952e97db0c445f684cf06492fb61888bed0b0e1ab4351868496ab2fec28e861b0c6e1ad4357865f0cb61a1c35e88270d9a5b3c26a8b552da3123c2bb4b5596aa5b4cb68857896ab2d54abf8becada728a450d862b2b755b460c183690f9e2f642ae8bd2ad9f18dc35e88270d9a14742bb848f2d9e0da41b58bd317ba2d4c9d6c62f27595b3e31b86bd104e1b34410944d0a3a5b3c2a185770862120c50e8a1b0c5e11b41ed8a28ad9f28949c08a1c9437286c1b389fe96ab2d541b38bd2ad9b2d549c08b5aac9f0f6c2714bfb91ee147430d96c72c9e2feab65d6c70d6a1abc1b183670d0e2d5c600862d042e16a42d2832b084e059c29f564f8c365b1cb2788270d9a15dc2448beeab9b0d8c1af826914420dac5ab48f78c3614cc47b96ca978b18b4ae648f7ad8e0ddc47a88f70d3a1ad41b1951f17aa0df45e2551f8d5a547ab65c61b2d8e14cc34e851d0c6e1ad4357865b0d0e1af460088270b0e1b34b658bfd0f9e15e40c18a20ad971aac25b8685062228841b48bd4ad9350c432956c78d121aba3aad4f1043e1f843aa833aad8b176caa585c4ad87044c08a96c18d4a1a12b5fd3f52d595af606e819d03c55aee0a196b9822a044c34246f58ef61bd2b5bc26d0452192417156b589ae5ab2b59c107023d57562fc860708e111deaea85e088df11dc2ff846ead6311ac22b8614ad5f0c5c139835ead1f101c1d8811d2d1e0f22b56c16502515aae2d68222ad5318b42d256a781d61c940f281992cad5a9601880e70d915a8e2cd845b07bd5a862da83fcad3f18043098472ad3b062c08e5679821205fc08e565f884259e28c6c77b0e1923be0248045231923a648588ef06fa23a2395d65f0e555a6e3ba86e8ad330404252569788c21292b4ac0fb09455a4e099800f04415a4621084008aa710ec2a955ef8c5e57bab47c7750e015a36041807b09455a2e26b9651a7ea04a29e7c61b2ca1098e20686d684bf105c32882c50596097c13180e1279d5a262ff861305595a1e22884630c295a161208035008a053ca4b56838d361a12b2fc6db0445) (ReplayFast.packedGroup 6 0x5cb2b86c4252e19612e20e9516a80b07d4a0253ff88364ffa9f5c03d27d561261be93b72969611e12e837d069d5586ab096d2b03f0c54c0f5845aaba5b4aadcc2172afe119cb6d5409a81256e2c21c1750a8d610630d8d20aceb0da454045298bc617a4b2a452587ba59d41f040638a4a018c294583f81f602e2c1ec41d0801134e2698684b0771a7c2e1583983865492b4dc5a30431548e07980d32ee6548a053c06500be029cb4d83cab06f09c416e9522b06b4e042b85833849260c60ae86d6af5304a401097a904224f32c17c0370efa1b5cc16c007079160ae0ce8f52b05317e430482acb04f1d3c39358258d3a146ac11c0f501a5355e12a8d56b043116426a97c6a8b7516c117581f862600b2c0ec02b043159f60fa967cb0370ed4bb654cb82c2532aac8c6ad2b2111262198448b03350cc32b42e9883a0ff2170c2e90c120b82c0bc8290d8156a641087652b5160562ab8559096e15cac09c3a906496046188836f06496016c02846cb01f0d9c528580da8820ed434283170059602e40b87d70b3160262c5858707c104460b2812902221562c03c0ad04d60262404c2611011601631793cd08dd52fe2b494bead03052cb40580380525a72c00d7b702655c2eb8585d0af3b03acbce57ff81125ffa9d5c62b27555ffe06d80a2852b0a5430a57fd83e60882bfdc01d002a059c2148084aff3107c04257f7811a5e52bd3c14d2f4d5fd607897a8afe706acbca57f1837207c2bf7c1c32cad5fb6a4b87b70a595fae3bd8066afd303d4251573f81f65cfabf3c0f501a15f9635196b8afc7046cbf0c6ff2fbf1d7c1a142b5885a5f72155c2ab0c020ad2b4ec50107f50f0e044818b00c2534437c80a307865a72b26c021003a0054013964cafbb05a4bc457db862a0c92becc5b9045d5f5e0c297c0afab109c1f057d388420ffabe8c0f72f9f119c059571dae3a078abe6c0f701654ff608d93fd03c55f2e07880d0af9303dc9e657c7876a106c1ee57c5884a14fabe1c0e7088e028abe0c08b01455efe2588558af7b053c12497bb82665ee61a097b78ebe1c2abdac1e3292a0d02bd9c41f07f55ec604780ef01655ebe12993d2af5b04340a157ab89621552458c8b511620212131c04904c513d618884f4af53005400e80848027004c00d8084af4f01140cd9498aeff5ae4bbf57a588525e8e07f849c876f0edc1ef57a180920ec4aa3579f88561292bcec049006e101ca6f567982a659e2048c09101261852bcdc52f2927524c1a157998b3e0f7ab2cc4272cb15e5e16080c0af2b11e406140b580f6020c05a802507b95e4e0d39642aea300ccba857918066055c20a9750af1f06d4b2b578d876216b41f840a58112111c052578b81de4f32bc4c03901ee0212bc3c42909491e1e39a8786859f0b3c16a8614af0b13ac09a57838212046abaac23b2ea95e0621085b92a2d5dfe0b184fd02815df60239402aef71d7c19e577984820cbc19e565d82ce5972688c07d1a215dde11b81f3040d5dd6257853309c15bfe07496feaee7025416780d2aaab106caaa4d578202355abb8c2d1045a008c069576f806e1044a4b576d8846116426d83dc9ea7023406047f38fe63d4c0c18f5eae9f5d3c0c781831ac95dae2758e008fa7165c3e987daaed335ec2ba8d7c9de73bcc2ba8ef09db75d9c0c18edaaec72a345518a7307da5d8ab80d70115415d9e70e85751c355d960c18e26aec72a9c5508aa32e0216baa67ceff1aea3abc73a8def049200c40718159299d5d8606e8da6aebf194471f575d89ae5d0abadc44701ce029abacc15502355d5e0a5810702655d56196833cae7b1f1c3e05739ae723c442078f2ea9db5cf4a768e68801f003c101575382b6054c6e65751a92e1bf408e574f9c2206046b9574d807a00e4159574b9d56060c706574981c65d1e04580a0ae8b03b406f8da6ae87057c0868128ae8306f41754edb9dae15d476d573f88c202cab9ec243047a3942b9dc037006a3972b9cc41708263c0aa64c1f329915cdeb9b818d030636d2b9bcdc502fe3842b9ac0e301d635eab99c4db08ce0f8ab98c46109355cbe00d806901655cb604780d2ae575cac75382391d0d5cae123823d1cd55c2620f9708ae53392c79585751e695c9e6e685751b95388e0bf8e22ae4b38e40bf8e16ae473c943288e9eae430d440c9871b0ed55c7e37580c0ae3b1c843818132ae3700840595719829a04d2b8bc049008a37cab8ac6730cfe16242c583fd0a2d5c4e2c4858d045d5c46723970f9e4a15d479854f782ea53dab86c5870b1613541f0570b8ee21b52b84c5890b1613e41ff5707a9a2028241ec83d10820212b82c45908460f7a9f4c42327d15c0e2c3858900de01b42f0570195461724552569781f65a5ab7fc6d72dcd1d463a882f6adfb03ec24e56fb9e363cd42758dfc893311e424c56f98b0e1624b7bc08100fe1782b7ac7c50eda0d42b79c4370a8d5bc621596ef8202128a36cc6d90a4d5bb61a094930a555bae2fc860105cd5ba631685a2acef058cb3b450f876a0f82284c5090a1e1a12b73c72503d15b96086815f02855b8e07c93cca5430b0495056e18cee168c1da9556adbf0c5c1398358adbb1714aa685be97cb123c2448be487a318ac1e885a8adb718bc15955a581fe5692b6cc04d0096074a19cc33914595b5ea2496d506c151263419448adab)))) (q (q (ReplayFast.packedGroup 6 0x3429edc6ab0b1219249ed595b831e15eacacc64314e1655e1be990ab2ab0bfc1ca83ac94532f145148800b29f137426f83d5329d5d36156820b2e9a1562c57c625315d34262428d08b2a7097430f87d4b26756e410b826b07a264cac41c30f0956620a667c489091e333aca8c0e92931636ec6d9942b29f049c042594d8782138aca4c26505594e1e2429949274d18a604f8629270d652e1ca82e28e5707cc3958206b29306042bd5947891215daca2c25d3279650e32186bcb25b0e540e65929861e0df429486b1325264b2ca0cfcb247606048ea593f84ca0b92c9ec637309164ee34f83f70a2164e6148829d0c290dc62548370b26f072c0e69935872a5cb2af1c6372bc564cec0f93949013191440459318c220b9ac97d52919395776355944b2bb90d4e1b498f902de0d4ac96c5292ab964ae2558370b253203c2f793c3296957762c495dcb24f085cabf846705552f563248bd4b24b121c5394b3982ea2ce2a59c82110071b2cac247638226051a2f5c763069d17961b394b286e3200c2f285eb06e21abac91c4ab3241611631b9844888b01e4185428b8c3a0bbc222828ab24315fcad99584b23f0c641ad591d8c6e190c685549d870e5272c8dc04d00960722c8cc2ff31bd645e2d197c72aad577625b95dcb22b0d94c23591384ba6122c88c487192d55a621986532ad211ea2f8c815101e2014a4085f0b21f07fc147590dad72051aa69c7472a514fe625b855b321a4fe23ecc7d929a653c2c86c43b0acd642e31b9560b1ff0984c7f58df84ca2002c41d4a331be208c2f58804ac9710ccc415449b10e53c228cc56928921462401c803100a208440a964ab213190c35d59078c6e50eac6fc6bb1046637c4105655870219141309654a73f05bc1c1939f0d7964161778654b207184c1735901833a5262c7fc64708661fb2c56c437315963f630482b0ac97592c35758fb901e4e249e18bd88b6718f42d954ad86ce097431394acb1f30da435958f786ce5842c7ac6190fa963ce06582e0aee30934bb858f1849a0c2ac77d5ed0d5d63b62c393eb064563ae05982aaae9b184c21f84412e9a00b2c74c0b701261562c73ca63078e2a82a59c25d2965639618d8684b18b15a425b86ab318a50f2c71c17f21f50ca601e803b065161760af985cb1c3087c2d958df900a51342f858a1a94a62842ac58d98c8a63621b8c371101d6376ac28aa0b1b71284a6e58d98c862fc2c50c4bd097e628430a58d7878e32eac6ad5851975634ea9a81349f0b06447c256ddb0d25b72c68c42507c9633e3e387ccb19b00fc01e85a8b19710ec23958c985360caac63c0510976142408b58c5a896630e30586848be70c3c34485f2a8970c4ca2558c1b03e1a12c5fcbc51559622634484a9311117ce25485f2b17b05dc0b78a9eb17718ac23858b98b260f2ac5bc1851f551b9e3af86e6b16b1044bf64bbb976e17245dd58b38d3616fac58c6770d5162be21987d48d6f189432386b6b15b191c3ea45f38d3217cac55c04f00a2171239dc2210e761c22116c08304591f9e10f87e6b15306742a185f505910dce18883732729629e24880e30cae17b422658a5b10e322ac44c5813111628e03c971ab14309c4136802cb13f121c224589d888210fcc0f802d3137082c19141038196040ac4cc5810c7e1f52c4bc4b70d09623e31c988eb12b0f842375893804204a2c48c447221d623e2438652b11b05fc8ee588b82ea2cfac44c6951009621e2e38bc4b10b00f401c82aa888b111432b58838c521f52c40c211065561fe0c391a2adab09a4188837306bd1efe31c87be88d35b54a24835e88ab11542348614b0fb1a7428a4fcfa3b23f3c0c0923eb0f7477492181811fa561e604880b287b30f6432a587781f202e2c3ac5f90c0e11b2c39c63b0ca961c634d85c09aa318ac2d18d510b4961b6c36922a872f0e5cc2f586fa34206247ce586d9f7e06048e443dd8bae559c2d285a708360ed431583dcb0d748d4871817f23a161a602883f90059619e15897b105c16196b6e8607077d0746026804b03a135461078d50b0c709bc1cb8360a89f50ec256944eaaef099cabb58618b8e1952c2fc26f06b961760868140b0b705140af8324b0b307fc2cbc6210d0e165aa25c683062a512c2ad54b38d6252c4a59585782e2510ac2ac42107f5614e011826714451f4e30c85c90fa6614a3a1c74310355576aae86bcb0a71724a78579b82ba5e6ab76c15d2dd9578635695e0aac3186cab058458c366112bbdc2412ef50f0e0a983c2b0a3071c2b957a1880e5e82bddc14f2f755a0e2c49682ad8b19dcb6245f78c3a17daa09c435282561263499848b0671064c1944f58d5a13d2bbcc14d2ef15fce07097f2ad7b0564b5e55cf821a573a5b0c64316c11d5634b875483cf00cc0f35847861e611ab69c6372da5613e0aa8120a9970134a65584d82aa5e0abfbc0e12fed5e560709794af1b104cbc6567f885259fabc2c1512f09029607080a4aee303ccbb8566781b6599ab55c23d2d555a8e21596a2b00f10f4c03564d824a5932bccc4272f315f6612797d8ac7308dcb1c574983025d22b50c4212d41207e31f881eacdb1074b36563784a258dab22c0e12c8959060769640aa771a3ca9d55ed8c3657b23f8c14b0fe15c7e06f82f92e3e1d22bc5c08f2f155dce07997728a1f106c287572d81de) (ReplayFast.packedGroup 6 0x687eb6783deb43b359c71682851c51686e15e8e2a9b1b37646c681a11c0568667038e0b050a359290ed21d1b6d685e7448e55050a35ba729c241048a394ad0ac3c109c13ace73685ad1d65684e22e83deb42316242c5850107fd683e26c99fca82f1f1ca0b5a0d8c7618d460e5a0b8b0e162455885c9155968261ba82189a2718d431c8d12b40f03bc0425a059b7e13147495a03849e5162d00c5870b1267fe03e807b0bc109de2c4858b04ed2eee2c38589177567f62129808b3f70434a8e42998b0e163414c99f984a20862b91d7231e7d5d7e727975f1c5967de15882188dbb182c33f85870bf6162c211842508e6137c1f1438d83b62aca163c16f15650b0e0ac94030682077406e80e90eae0b0c16386dd04c20e32a8fc42909450ca6194951eb3eb038c0a9818b03c567ce30d94528b6752a4a2285b2b3df18b42eb85a48fbb201c3ee881eb3db4dbc845847926d1609625b982492ab251c4aa851d33da1a244a5853333de25342bb87c9271254a44b559f188662d82cf7c48912c567b64aa851d32fe258acb9c62129521724cb98824b0a70684939847924f1600e23c9016af5f00f4bd75677883e600cb3b4c9b8622326a106c62d041a614acf5c04d00a2146acf4c09f19ed679ea328c72aa6f54dc061422586660892bfcc0512ff167969938fe50322441a165d32f21fa131499b42c3859617bc16159e38b1a08cc74142c58c820b12cf0c36704ba0e04cefc64528196776313836b0d61676e1be85f2ab630decad859d9ab7e033acebc19d2101675620e83fea84b1a54a1258c18d56182c22098c0b1871aacc61855ab1eb15fcc7a54578afe1884a2b94fab3a7203c35a59d184ba594c9c659cf81f65e7aab6d56d101d594e3b6881b0d695036a0699cf0cc2594ace7c6bd0cb65032ce6c367308d672e1be96d2b393186c3584bd98d262f62ce3c3670c4e09743b5881902ea1ac43308354b0ab17142e083bb30a953be3a088170d690b161bc94f3043e53bc16259c5acfa0c8ace1c25304310c5e18b827306c1625e7e681812479509631f9424ac671884b1954a18d56625a9dbc66d0cca0e049db94a0890316cc3ee8480a9631ac4a588354b383463409947ab82621eaacdfc23f05ee1d3439786d7000a080acdec3690bd566eea19996cb373200c3fb59b7a96253eacdac36914fd66ce0ff9984b3630da4358427788420ff20fbc1f704ed66be31095829bbf18846ef8594b35b0dbc1af59ab8c2611b2cd4c17515656426a5e88112b0955b69c49464a89f5204ab644a1a9f21284c844435886a513acd3c38b070e27a2cd2c62f08d9668e1b58367149566860ba9442b33f1d1c36056218a3e5882ccec3673251666e26290f4b15b0984c56553faa7e53e2aa8c4a92aa166664129598aaa3147c263466786d205bcaae86672aa1326e1b78c9aa87318641e394392a91620e3499882b32f1a44ab859918afe0d9cca9881729f5663e31b86c0ab0712acac1570b8b92207ab64c4892d8e20449d75439a872627a9fec15327f955d63499928aa570e1cc854ccb8c365b1a664c43b0ab5330e2388566903b1914130838106d22074c7c4cbd8092011c2d94cb58d5e186c6624c9b87260d6a617d74306552fe63a395f69607202c5554a558c7218ec5fc495b997a3324665895b160630bc4ad8b0314aa076c41386cd0af6122464d4c2fabfa30ba657c41f07fd329e34e86a8991b18dcb64948a97131894332865b2a5653fa4aed42d2c0a1afc3e1866529fd256e65e8ccb196a32bc348895d12b63234290851f0a46329c5c48cc92916209441088270f8e1b2c36695850af618dc30d86570ca6091c074970a971332f4aba880f2b0a330c664861b091e2e2435a4c8d997a332c65a8caf0d22332430d948b1042209c36586cd2b0a5b1c35a85771986329c2478b89991a4eb45c4836b14a955d6aba8ccab2ff122430d857710221abaabad389196a32bca948c9a996b32f464d998f2aea32346658cb5101e4e2435d8693185d32d6cc88ca70a665614cbf8cc328a254e465a597fb2fe1abacc8d6c732ff186c66455759996326ca2a8cb50ad212dc24284330c4a663c34e997f194e5b1c34488172aa61e7c28e957508f565fe34e8c9b28aa32d42b484b7090a10cc312998f0a662954288999107ce65faa62c6c1298a2082ccac56326dd66463c986cb0892527cac283c13321664e25785330a2966465c4957f1985663e66486371995532611b94c8ad271c1c39c9692b31b0224060598b828a04fc34e96b8a83b5074a785989a8fe02dacc3c4ad29b966162cb8ddf9bbe5612cc1c1072ea11cae11b872ab1db1a04c7658f98d1263e2c5cc41331715fce04697f2ad7b060cb5e591986ea6462ca1c691328566062c395908b671a3c2d9425f8c76097ac06c05130195df601a977cb2ff1e6c23d594985fe6522cbec1532ea165de3119976a0034004941597b86f62b82cbcc2530655179631385e4b2670dd4c9958a781d2629aa24c7df289152bea578576b2ef0f1ccbac485089165ce3e3996cb2e31f1ccb68a7ab2df52c4a79559f861e0decacf596d8c721224329596b8d9e0b32a79c30f29e559860839660b2d309841a747bf8c3a1efacb3c267045565961da83deae8306fcba059638912195acb0c48f0c3a195acafc6370ca5592e321964aabbb15a4aee595d872a)) (q (ReplayFast.packedGroup 6 0x30c1bb860d0b0e558c1ab8783065e0cb46f183d91cd624dc60e89071832242c2e585b10b121634119860d01860ddcab182c30f060cb41978de306ae0f6449b8e0d1ce1172e122868106420ea46dd8e051c5605542e585c92a8124de73582c301860de41c282bf160e365c0e18e8287b307fc16180c30b0e1624d1183d906f2256c6638ccd0d0e1f4a3c1c5b10b12183406183772ac60b0c2c682331cda68fc3c19a3907891e0e2c485b10b1a08cc736860d01860ddcab182c3347e0d5c2c399c306ea39d475543578c1a030c1bb95630b1216342d882330d0253d4161858706460c9c1ba87830b8e0d5c49b8e6d347e08dc19b9a3d13be30645b28de906f61884ba1810d02be050ca2080870a66305475c83a7075266e45dd8e2f341a15d43294bbb9d12685cb8f978b1b3524de06182c30f06171c1ab868106460c9c2c4858d0b6208cc197832d0482378cba1810d02be050c27384c10a6639f41d4815d1c560d0c3b0878f00c614ac2ba84111cfe39ecb828e768f071a04193860d01860ddcab185890b1a16c411982c30ce61e0c197832d1bc65d0c086815f02861f6e29986a88f07030c16185890b1a08cc1e286731cda68fc19b8c1d1bd23acc086815f0286140435445b181860ddc301860d0d0216242c682b70b620b8c173822f27963b2411a8323064e0dd4bc583a90586030c3399a370f06682c3548937343a1f6cd0c493797762ef23edc1811ade35fc197975d1ac51e0e1ab8e271b0e393c045828503021d2a2d8c0c306ee0bfc1d386030c1a1a04c76832334460b8a1e2cec5065a3a1a1abce551cd20cb47648e508587320416183a70b1231fc1e28bd10c82161c63d862105da1a042e486550ff21e0c1ab8596878b0b0c34082ff34460e9c19142c399020b0c2c48c7f126e24ec2c38c7b0ce617247628ea7048a1f6c9e585b134823bac34a83a918c6393c354853301d2502cd078c57078a3c423edc2c31d4e030c1bb86030c1a0b8c74382bb17a116c62c48c7f0c6a161c63d85c904364f2c2d89a410fb60d8cd1042c38b8e367c2c38c7b0d0e188430180c306ee183476482e317a2171c1b183a929f6205c3eb87450f8e165c2ca858918fe190476485c7126e24ec0618c810caa194c11f82bb081e31d473682c31c553bae2c38c7b0d023812061c589018631fc2c38c7b19021724a0b8eff073a0e8c7758e4f2eca2912a0bc589018631fc64086350b0e31ec2e48c750d4e505c6cf4ef39de638da6cfcd9f3481505e3108363073a0ea4a7d8e371de6505c40b4d9f8b0e66cc63d40c39b3e0e9c0614e098b121634126822e818766dc6cf80c30c0618342c4858d0b1638241ca994b1d5e0b9c7479a45045e4f2c0418e5b07fa0ea401a8eef1c6e10340ac80e9337e09e4bc59a4a9c13183430199b71b3e6924cdb8d9f349a0ea4a618375336e1a042c3978b064e573c70496bd14b22ab44fe8a170d0e1792b5ecd9f06c6161cd278b0716962b2c18786210d0e5af2d27c16f171a68740cd81811ac56936301860d0b124f2c1ce82e2b49716241ca994b1d1e35d49e582851cb5384e6ee81a71b21382670982db1c1169261ce82e6b17b186c3108d54b11762f4c4589fcb48b180c30682e31d923bfacdbcd9f06ea030c5b28587183218843438d9f06c60dbc5f1995d861e5af612e85ea9d9316242c68ded849e08ba6cfc0c332ba3b24cdb8eab2d7a19cc301867f0c1a1a042c49a451bda53d419183252796573c0868199036e07040e294411c22630c71a8d9f348e021c0ac80dd05ca03045f18c0d0dd605d439081e2b48f1a042c3858d29ea0c8c192963733f5691675586810b120ccc73893cb06455af6026804f2d7965760618e0d9c1a65741b49a4506d62d92d22c6812726689c5c6595d8d02657452c9393145d690e6f18e010b5a37caca5c6030c1a652acaece0d06ce285a706c5890d020c8c9e581ff0c0618342fd83d905620d7c73a82e505c6023c077995c9c1338246ec83331c1966f62e499849ceb2f8c1b48a2e87b3161c2c482ed05fe306460f9a390c4268341ec4d539d5e39d41998dee87b30f642cb40c3818616242c682b70466161c6a9821f1cea0e74cdb8cc734821a1c0ff87d3199966de306868106bd354e06185890c1a1a044ad8d53073a0d7ab5ecded066639c26a9c60d2ac50d5e0ff83228187354ccde8261061e0d142c4858d056e08cc320821f0eaa53c47438e6d1cea1f6c3f083a107460e741cc87650d9e39ac7158e7103320d5c16680e902165af404687210dd61c0c061971907da09dc73c4d53861e16242c38d53348666dccb45a438b120da45585a418d020c8acdec261061e0adc2c385893482087c6a986210d0e66f4d055a41868a16242c682331cda39d412483a107460e741cc8e6b1c5639c40cc80e902b20da4a4ac343292a078ad1fc379347b256c10f8be2b477689c50b5a398b0e162460e8c1f0b923062d1bcea71c5a382c6b68181341568d66a585c91a9d68c6d188f12b45f68bc71e5a33881a102c79c57058b0e162cb825a319e5e16b473d5a2f9c5616b4727580b8c421a1cc059584b45b16242c583fcb45735dc6be84c51abd277e49e89df043e2432d05da0b15656816d028e9ab453689c50b83691719689e1b3836b14b1004e00993cca43b4874d12c18b030236d2d11c5870b1a67e2d10c6cb29f5) (q (ReplayFast.packedGroup 6 0x341e33f860b0ab203dc2c3858b07be02e404184272daa387c38ac7150ce619fc683817502e2145c0dc8af69a0f3cc438a817502e2325457b84eb037237e238acf3f0b12163438a8d069daf04dc34086730cfe630c79d84670ac5126632884989da73ac42c3858b1da6386c1d48ed7030e372cb998f249e033ac42338f249da716249ff84791b9338642c3858b1b925ccc78c4dc99b92061c1d48ed29ddb0cbcbde4eb18b0e162c2119a129d573cac23c8f1a9bbf1a1c6ef4e71ae0a391a72ec0ff1c7305a40f84e17883668b2702c0f703e137c62c3858929d1371e3548da38cfe161c2c58427343e5f5224bc5c90b9a125a6bbd5cf0a2d242e211884381fe128a38ac5ad045e39fa389d66501411c46339867f009a014428b46f1821604d2217c04b2bb104de78681371b8e16242c588430a821c447858e17085e38e40b28d77121606640de81b90806368c6f88f01011a042c0bd87130e2a1c1c37897852fee3c1c78184d7085214fa485cd77026e371c2178e3902ca385c38881f128fa617407f80f1345a242a6bbc1371b8e10bc71c81651e1a210c70b87110ad207c4a3e80f701fe03c4d168e7112173c0c6d18f011be211e40d389ee885f3c3442181371b8e10bc6f8815f021a242c09b8dc7085e5b946f8490b8ad204fa217c90b1e0e056c78688431e16385c38885411c0a39742179a2d1e0213ac546965b0aea021c0458f032e7e35da72ec54109ce3aacb2d808d1b4510be485842f085654ea217c40512163c1c70b85890b163c0c2ba971f080610ba485cf0d10863c2c70b8711026e371c0b3975d09ae37c40a68e051cba368c755890b0a7d3aae2a084e70ad2596cb2b808b1aed242e09b8dc71e165d746f88e052cba0414041842d1e223ac42c4858d04925eec199890a9cbb04dc6e38f0b2cba0414bae8df11e1a5c2478084d702ce210c70b87110a8202340bd965b0e2a139c378853f2fee10a478147119e161c4442181371b8e19cc70b8e5d2cba3b3471c81811aee118407d8eaa9d9b597433980ff2d5a1574755d79f0d51397670b871100425cfc6bb818103123aac71c47119086150478681371b8e16242c58f031cba38e40b28f0b1c2e5af407b81f12fe206640de81bf0ad237c42018da31dda042c780808d2fee1bbc37687070e225e140be8f0706925ad476680212e4b0dd49e656bd9c2e397471c8d7703123aaa749c4d70acd39767858f0d1c2e060c76696bd030235dc78180eb026e371c01d858d0b163a4c783815b082a54ec758971f1be201340869743005a1304190808f0a5e3974b9d8da30f6e09040219496ae3f056c702810b2e3e14b4a729718ae3f16242c584e709d65f4c7804e93826e371cb8486a72eba597478897391d6237c4b8b8021064209240ac8e0501625cecb7f8e92ad7b3c0c07581371b8e15d40ef8f072e121a9cbae8f112e723ac4b8b832104925ceca00559b88c2159a702c19b1c2d34ee08694409287624c9e648439286030c7868d3b34025be43538e051e0e3ac471c815d2a820e8c1d597f11e063bb47498df1082a0cbc12280ed008a210ca01553b8ce61aa2702c5890d4e3c1c758815d2a823c0c20a80eb0aea21b443494df154654eca2294a89287250c69dc6730d5204dc6e38c191e152eee0e1851692875be4d0097031e1a19cc33f85870b121a9c7838eb102ba5504781841512863a4ca748421075638e45dd856b0a2e0e9cd234bbb9e0603ac5dd959b1c2e50040c182411d9a0a6472e49439e0634ec78685890b16091407689431b46566ca008049008a3c047028df0ab3704dc6e3803b0c1617ec0188d77011e5ec4a20846d024a15824a1cf0301da09142c3858d00865004b9d99c32f5e3c04b6a8e1708f205d44a15541b402516621584a29a7704dc6e38f0b0ac6158426b8f072a82566c71c8d3b0aea3c0c2308d770302385a69dc5870b1234e4a2c8d3aab3704dc6e38f0b0ac63c3430585fb02ca56940f897f1037e06f46d18eed1be2180c30683ab1d260b9c75882bf065e2f1aaa0c5871532162454d9459ab0a203c9c494a90185505e230983ea81707fcc054e778b12162ccea4e7182ca00ec026810d2a3a06d407881f09833135c2b0490b845e39da09bc90b026e5c9408c868130252eee02380432815242e7588119048a09047498bbb1cb904de7388f031d62055460c8df1020e046c37e81370e62242a09bc107008a3c0c7588155006616242c586f70dfa1c0ca4b84052e72102478083ff09ce04dc1998ec91ced306660c86fd1d62613470b4c199ce23c0c3988c19121703b4070890b1d26502e6d18e771dd709341689458983300cc7388f0318323ac40aa9497008e39dc08c86810b124f2c1934c19880a10542048c191e0d39c670b81091d6239c40aa97e29d67022c07280a09d570ea47664e7582c207c2738c5870b1208d41248f1108561782709c681064d38360aa82410685242e78185870b1a03b407080e71d26368c6bb96371216397413c96389c0b142c2014dbb808e08f43694d9f8372051262bc68117760c9a60ec1c50a213066d088f0097771a0414c832493bf07cc11086db0eae0cf249bc2a52f15242e04796e28f07023c05845cb85d6382417345b181ba03a46cc43d99c26066c0ce8d8886af180c3068ec92b350b0e301860d0096013c17540c38b1216342d882330586) (ReplayFast.packedGroup 6 0x14540da8e74818b04dc22780c5092e04dc161858b0b0e5f54cfe953a8587162409b93ff0ce6182c33f85870bf6162c2ca8eab0586683c0b284db0de60f7c23980f72fe2156428b856a8de70b0cd0784272a750b0e2c493ff1d5619fc37984df0b0e162c161947d07be15742b842c38b124ffc75580bb007e19cc33f86810cf206e438386fb058601aca9047078ce619fc340867900d203dca9042c38c1a1a042c493ff1d5606fc1b086f30cfe19cc0dc8517017600fc33c86fb2a4201bc036887b10960b0c432883d108e0fb41bc8eee8df71bcc3398dc68de716249ff8eab0c1619fcb8685590a6615aa2cac90b026d125e2c493ff007e161c2c58e3d08f238fc2118eb130120f7c6b384c108865ffc37186fb29b2125cd078e43081616546ee84eb02a214aa2cac0bb009a67ea24bc4c11b6e380cb3881551c5d031622780c5026e16249ff8587026e125c21385890bc202ec301860d04aa093c74a8e7905ca0af450f44979c2e3c7c2c3858914ee33fc53a4201a7fe3c4a062c44f026e08042ca80c5092e0f9c30180bb0c1a16241d18ef10de63824d188e7b05d60b045fa46f39de23cbc05d86030c1a161c2c48e9705ce0afc5f98bf50b922fda24bc4970b0e162c21183df0886599c0cc8e62892f3ac46c383ab092e35b2311c14b3305125e06f842330121304758803f1aca125c6b181a72f261bbc37d87071a0d125e12380df081a010c05d804d2a3a04140868d5f2ea205546b7439f8e7a1bca063c1ab073e35d2062c427018a036c06f84971d6237c46b640c58b0e162c21383df0886031437186ef2ffe125cb8280ff1d6237c46b68623018e06647084623856e0af4d018d6a892f161c2c5842707be02ec24b40c58b0e162c21383df0886010c05d80c50332599c6e284979af6119c31188552f12095412784971d2e0af473d4d07ad02042c6af97851c31031605d8d071b92031404484971cc75c1407f8e10818b02ec6e48d070b0e162c21383df0886010c06286ed29a2028c24b8dc59d621bec2c585872faa130421385890bc208d41298d6f1ad200d4c278dc51abe3866d078d7c9c23188c0f844978b0e162c21383df0c0618346bd846710aa188c50f84972f1137262138df09a0f109c15b9a031a0e39ec15e8df11d2d341e15b9a03084e3ac46f88d07006235ac15e8d6c9a0f341c07f82b73406010c7358e6d048a371471c8e7c9a0f0af41608d069b8b102cc184d078b0e109c2c494e907463a3a2cac5870b12162c71f84231d620f7c6b384430062022406d80a30dc61b7c37580c5056e1654d018e2b057a53a471645958086393c20685951c86683c6db8e2f02aa092436b4595808660cc7174201889e08042c38a750b2a171c6ef45958b1229dc2c38a7519fe393a100c3e701c2113c09b82010b2a3cec6838f3b1b6b182c33f85590ad5341e339867f09ce36d40cc81b90a2e683c6834db58c4638122cac46714b629cc2478a788403113c30580bb090604dc42a803f0bf654746da820108e61b72100c13707ce02ec42a803f2a3a36d46e286730cfe1a0433c95210b2a281c08280e100865c341008d7d1e6a05842c3858d03725fc4ac580fd04323a6c1428e62840304dc26081610b0e162c10081b92fe201f4c1a83de8403281c2c38a750b1a374cbc88235040208647334dc58ce602ec33f88550d0200fc33c952102c26024cfe8a6d00fa5fc42888a6f1e6a147c5394db587ce19cc33f85870b16683c086851714de340426d980907c629b4539947d0886147c0cc96671af9340679884eb1bf133661b386b0899712a426545958b0e29d434386210b1229dc66c83630d62205c3eb859519ff172453c4cd98b0e29d430685fb28160aca36ec67f0b0e162c1f183df084a137a24bc24f05c9113e09b844f1c06125c7238eb11c7e038402185870b165c34b9984671c86368c6db83df27e2055c7278033030e01f471a80b904f20a9414f8e2d27be5d7c17d44978ce6161c2c58d67243a683c72384db2faa1aa2227c1370b0e162c22786dd2e1a125c26d97d52a75125e09b8e17092e335e1d487158e2a061c0c28d728e2b357c0c48dc4892f359406d8031026e1b74b828e1b0086386423c84971b6a06441d48e10892f3864b828e1b2e1a387420a86730cfe161c2c4858b09b60f8cbea97430886389c28b8dd902a213ac67f84971a011b7605d803f0b124ffc66b806f084e109436e951d020a043404183ab2e265cac38a8e1e99af182c2c385fb0b160f7c42184728e2b010c78c8d7f1e6237e401880db0816069c0a895352f09188e01f867f0b0e162c040807f00d601e40b49809329e0f7a227c1370b124ffc09b8dc91dae04dc76980f7013619cc33f860d0d02161c2c587152e1a119c1ef808128fa5fc40df851706c2030c31186910b0e16242278cd919ae320c31e86211e01113e3128f03102e203c3ca93892ad6113a781cab51933561464c46238b0e162467f8d0119a23254311863d0d1e3c0634383692b991c563058ed301ee19fc2c3858b0ab21c54d07842502d20f7cbf881f11e020664070856b09ce341e70f8dcf1bf2590c9d487f08e2b3b4c6838f0101ee387c7988f030e2a368c783c16503e11c567698d071e02387c7988f0301ee549c38a4f03833206e4bfb8df90dde042c38397848e2b387c33f860b0ab2183434099ad0e29))))) (q (q (q (ReplayFast.packedGroup 6 0x35be09b820133fa130438880c50df259e443ac13704025c3470f4121824204dc100970d341e1b7422199fd0982031438884979afe038c70f96792c1a1b62161ce091ad50486062871102a604dc1009a0f0b1a161cb1b8497058667f4260970d02421bf443a8d6f1cca3af479d82412e123c640248409292d35be09b82011d625c347924bf5881a525a43ac13710e33ac4100970d1b8a0312388c1370402683cb868dce858704dc100970d341e368c0624201826e54ec21385890b0e53a45fa80c5026e0b0cb8285870b1654ec21383df08ce5cd4bea844309b6171c2c482011e4237346be8eb91cfa3a6c019818b048a011c438871108124ffc78a48719bbe2a82100c13705865c14a9d842717ea03142c3858b07be119cb9a97d509b65d4c260820110e221d420a8bf3046a094c6b784971216531a43acd7b0316372a438c5752e4e062c6bd4201826e0b0cb82953b0b8e03142c38ddf154208042ba8e968403031409b82c32e0a161c2c5953b084e0f7c233973508865f542c48875154221c42ba8eb51af60914388840b04012fd6764953a907b161c2c6972b2c6e53b2388c13705865c1406284c109b65d4cb9386d30316534405180092ea11bee36994d10db30604be045cd82fe0424ba843e389b65d0a161c2c3018a0f8c0c08e1e87c71b646bf42c387c604dc21182c30b0e1624b4685e085870f8c36c85890b1a0b0c03d8101045e1732161c0c5107a056c2c3858b026e0f8c21183df08861b642c4858d05862fdc388822f046a35fc74f86fb2e2a507c5fa97171c311bee06286d907c6161c2c5813708460f7c41e87111afe16249e586fb0b1a08bc11a807f04660b0c5fb815b088619fcc0484df007e0434680813f010e03340518e171b911c4616186d90b9b35fcb9580c50db22fdc41e815b0b0e162c09b83e308460f7c221867f3012137c01f85890062399cb8a941f17ea242c36994d101465ffc04385cd024a51022e6c04b1b550b0e41e86d90b0e16247048e63009a0144388887b10ee2194d2182c309d617347358d789cc704dc1f184233012161c2c583df0db200fc7318d7f1cd73824062883d02b6161c2c5813707c6108c1ef84430cfe602426f85890062038c7339715283e2fd448586d329a2028c0458e1e9ccf0314071803102b604dc01f8d01010e028ca688f3f1cfe10646dd4dc99b925382731c67f046a653a70cc0310b0e4f1c36b8279050a1b8c9f597c11c0d385e2c4804900864ffc6d24e11848e09147624dc9826e16249ff8bf49b8f002c110483d87c604dc211867f3012137c2c3858b07be110c36c8d7d018a038c6e394d10e4638746e4883d27ee03126e4c1990336573c6fb4dc78146022c70e4d6f9c2e04da1f1cf31018a3c9407581370b0e162c2fd86d90c1611cc1ef841b080a0f8c260970f02b635bc29387b71b9235fc78c80310092371ca4b4dc9826e161c2c585fb0c1611cc1ef84271e7d35be0628f25026e161c2c585fb0db2182c23983df0836109c202808107c6130436e8f3f1ade371e1248ebc9adf139c6e4970f1b8e00c4bcd8d6e9b935eb4b8b4dc782b603acb8794c68db3031409b8eb10db237160758f2494db29f454283ed14d9368e70f817f1b9d34ee70f81831dc134060268d3a8db354ec09b858927fe3c6479885870b1604dc21397d50982368c0628eb12e1e162468085e1081601240ad823504a609547058e07006a5bfc36c819909ce13acc2e8dd89a033cc42058049018a056c2c3858b026e109cbea84c11b463ac4b878dc503063b841908e65006a2fcc11a94970db21c9c2738d0103d20664c2e4bf38b0e2fca6e2c40b009203140ad8587026e109c75885891b8e178411a82531b8a39826e3c0c50b0e162c09b84272faa1304205804902b6161c2c485e1046a094c29787b10f6e536437594972d4e36e401a8d949b8b00d4a6f4db9833a5fda683d82705ed33fe20594de97ef03a40718d6c97eb68cc78a84191e3d242e02480471cf120f60ad870782b23ae237dc035006235a22cac0eb2ec1125e01980351b710b0e79c976b1e3d031609b8497018a1a041d4953b341e0c92062c137018a125c16184271be236646cd85870b8e180c30683a31b420b9cd018d9705760cb46ef8bca858704dc2138df10b0e162c1ef8497007e180c305860d0bf6012c0788707107a0b0cb86816908e6526c227808f049e1bec06742c3826e125c383883d084e37c42c385c70ce619fc2c68da31216670c5fa958b036a06f428a82c30b292fd62c38137084e2fce2c485e08b2b5bec6c185951d460a14733490b884e20f46d18df10c1a17ec1d482b0907b03c402584271be2161c2c583df2faa182c30685fb02ca136ca4d84732f16094c1d482ac8e0f125c0788137084e128a37dc3a305c516566ef8ba2892f04dc2ca84271be239c409b80c51b221bec2c38595084e16242f08e2f1c5a091471f80ed1b6e0554019858b0b0e5f54260842707be012c01f860b0bf6163412782531c5638a402384971c865c34239808f005a041408f86fd0dfe525cbbd93e5066668446ee4497808e38b40768db70066147420a8da3092e532237dc58b0b0e1654bea84db1c8d16562ca8e468de7147435445958ce65c3435444978b0e163413c99c33439113e2c6858b0096023c016867f0d0206d408b42c381e219cc33f8589283e) (ReplayFast.packedGroup 6 0xe2445542038086406405080f5232203bc7c180f322ce01ec023915d11de08ac118967d03f216e48a682af23360a1400288de8143010c80c804722ba23bc6ff80a104050016002865122cd080e06980250046025404b93ed045a0ff2050c0432032011c8ae88ef1bfe37f416b82d105b60b74c1b91672306185406897812336028447783bb08620104416899104060a749bd8229126600b44f1837d12c20c64c31429d8086011c02483f713b2278c31f8480840720b41dd80412a2e0fec2de822704520214b1e816903990286477865127aa4642002c04722ba010c80c8dfd1bfe23bc24b804722ba010c80c82d1049a03cc18582a31f060a848bd8043203209e4001805500b2001439786e30142063c1d59146800b011c8ae88ef000a37fc6fe849704f20a74101914c892f0b44bb885bb2a45113e15e82f6885f06ac7a942d3a80e57cc11542c383360534b8e4293899e1a120bcc2932af102f63498a3080bb159c6648560802304840088ddd00ba37d407683ab1bcd017602e97311bf2004602e80bd002260fc230978b05860b4a008c0bd02f20042174c3332f79004605e86730022125c354401180220ba4217805d01b20b4c2fd860d055a1a041928165042207c4b89994b2e5910be1d4801085d302f4008805d08c25e9402e80bd08c2159c06c80b3004219fc2b18011018a0f0476684e085a73a7c06f8daa817b02f4161c3ab002102f6161801100ba00e405e844f2cad0b0e008805d01b21a041618021279a2fb402e80110586036401082d30bf6182c06283c1016611b40b285870b1a58dc05e86730cfe1a042b081f1037a630a169c12505871a042c3858d053202f4b1b83a5064502f6ba28d9901c23a5a008c05d0242161c2c680111c7e03840768d911c5a58dc3c19a4080230484701810b00ba0b0c0908e0300ba161c2c682991b22037c0468e2d2c6e125c7148e0905d203140908e3d0762393c02a805f006e38acd1781f300221b1c3bd87372f1a02f411142c380425cfc7234299807216342c5842e80bb017407282c30532031c73b82d31d2a379c0728e9b09d6036c6cc81211c5a0364276816503e206f475144ed81ca03141e0867f09c236fcd028a7d030a382a169c299092e0b0ca9d40c78ce619fc063851685330a6402e42c380ba05e414cc0e7024238fc07283ab1d2d05e621480d90945031e20e971480bb01746bc81211ace0ba414c405d82f201746bd80ed18ae35b202ecd830242359c0638d5b037a05e402e80d91aca0b0c2218e391ac6357c08380c5078268ac66b968e858706f4a3e966e818f05e46b182c30242359c06f8d6d1abe01741d28d650e2a031cb3042c381c235ec06f8d6d092e361c0908d671abe041c06283b100ba018427384eb09da35f40b484290a7e13041d28d650e2a031c04696812d1e1bdc37e870f0efe05ec1e68591282505e66b181790242359c06c82d3053335ec07683ab1ad905e60bc8d7b01da35b409083ab1acd05e60908d67018a0ec46b1805d00c205e46ad80df1ada125c6c38d650216031c09a87090f160fcc2d682c282f304846b380d91b0605940de81f08243018406c80c501c6037409081792e6a356c24b8eeb1b0e35ac1748d79076216b414c8d631aca042c0cd82d307e64634b8c42d385d235e4275951f1af90a6607181791aca048406e8d5b2e6a165414c817901c6048406e8d5b1dd635ac6b480c52e6a125c6c3859305d235e42d685870b120b4c6ba819f168e070c6c145959aca3bac6b584971b0e18343408d7306be16546ba82d385a660e46c145958b120d244ad85ad05d235e20bcc179024216543c183c58b1a161cb1b9a4082f305e409084972a7505e606e817905d236940628121092e36cc2c685872c6e36542c98589078a36247048d970b5a366c1998c76878b10a406280dd02f20ba46d283b10242125c6d9858d0b0e58dc6ca8593007203640268163010a09346cb85ad04021e04c5c84432df90806030805f0ee217420bcc04b0072023ca2081211dd6125c2c685872c6e015406c86810b12080406982b705a61fec1e282e902f21b747288e071cbe396c2d6895b06920e9c72c4179820a0314305867f0b1237646f08de31be6690cb9f81f307625aac4ad855902f21cda174c5890b160ba236ec3c5011e048401c8d012fde1c446e9808f018a164c02580392882041477586dc8e2302c4b9b46dd80ba046c37e87312eee3a0a1e2c121011e036406982d3056e080402580392882041477584970b1a161cb1b805d00be38047438e271cd23bfc6808dd702fe046c37b86db078a5ff22d8c1c105a6033a0bcc0c5006e161c2c481f30b261b1c0bc8d40892f10ac6f842018242023c0258039288216342c39637020a5cfc10043ef87620fba100c1211dd6017402f80d91cca39fc70f81f30336034c15b82d31dee0cdc09bc73b0265048607480eb0b622fdc74b808f2e7e3a7a062c137018a0484100887117ed080609b82012e1a0314cfe84c1341e1b742218711092e04dc10099fd09821c440628eb11b4621d4b3c86fd1ade1bb4b86842534223c640248163009a054c019803f1e4a10246dc94971b5608d4d034da3826e3ac4062871102a600cc09082012e1a368c37e8f251d3e37e40228f3b2e123c642049497048a3af26d1c0c50e22054c09b820133fa1304b8696b31bf1)) (q (ReplayFast.packedGroup 6 0x15da2e9c01500321a244b8958312d912962b0846e851b18dc1c49560802b006434482d704f650644079389002a10eca61828d0ba62444a1e884510162232146c0190d120b5c13d94190507203c140d38928dd005600c84c10ace01c403b827b094a006434482d72832203c9c488170f8e186c31b8015056e00e4017803d007e530c140935b25324c4c7f5865732be055414280e5082666fa140c28133961cea140c929091e245a13dc931007a00ec195837506c6530c00c868905ae1a4c13d9929118109ee00c868905ae127c388401580321a2416b828d00aa005424f8930802b0a0c146805506ce097431382d70c6e644ca068281070609ec00a9991086250f44464283851a01541b3801905ae0a0c31b991331ee203c9c485d3b20e248a141c62700321a2416b82831261015602a828d00321a2416b88dd2832203c9c499cb11790a361468710876727341ff8976851b006434482d70ba60d8cce4880f2712530ca37891085030ea42e9427b8032130403880770886159c25285b2802b174c00a803b00720e9c146827b05023d6a146c2d700321a241b199c9102e1f1c3a08015074e1c5431b8627007600e401f87d50f063d8c7aa828d1eba0ecc11f815906861d6439a83cb3172103ccaf478385ae006434483633392205c3e387df074e189c01d802f007e0a1486f90d9216e0e441d9824102b2038c20998b90f021cd43b886d3197a174238ac03b007235741428dbc802b00642608073007600f403b87150f0600542b4853f219a218428f886a802b1c5403980710076005401e909d106207c4859819b027e423a38ac03b007a1c5484e4783807600f48684715807600f401c8f570312060486483a92165188e41287c732bd17c625598da8ba700ec01e832a893f1a4ccce43ff807a00fc31585a8872318dc32a428386fa0d9ccae40198ba61c5400c803f00765dd416b803d125a248c2d393ab0b8e245c498849f0c6e641c41287c70ca6123c49440198e2a174c00c82830722234402ac37500a90e4616b8637007e00ecbba803d0b4e4eac2d485d70c5a232c4628435119a12c42f888cf104e123c36694e6850700f401f89cd0b5218b446e40198ba600641418821007e00f42f889cd0bae169a141c2d70eca673438840198c4e01cc00a803f00761c54bba81430ba60b5c00c803d00ee18dc1c8836b06ce16f42d385d70b8e0ffc14186550fea4e242f84283807600e401e803f05e60bd414182871f623dcc7ab8fb3080e0114311439185ae18dc313807300e200f401f807500ee644c2de85a72756175c2d485c7279217e430087310ca6195417682e307221cee49f848f12a51cc63fb86cb0d691c562e982d7007a00fc490899d134216a431b862d11920b5ca6189493346644a389c6bb2916190c4c74711a986257a36ec6872a61174eac282d7101e4e242e989210d261aec321897e8ba70b5c2e98693007e00ecbba880f2712522c16b880f271226b4a94898e8be30b5c34986bb2952190c4c645d3807e00ecbba880f27120b5c4919529123516f6a6189568b77186cae645b3807600e401f8f693122442a2cac2e7280e0b822c8c4e10962158a276c6432b990b5e16b84ed007e00ec25884e30aba25ec31284e10a3a271c0398071007a01d403b89e1091e2654cbf863929ce1a1c3e689d50f8e2f5c2d344ed937224e4276897b05ae00f49d589d3007e00ecbba89af0d3212b43438621110a53d4a61830d12ce17c4cd844ed85ae00fc01d844309da158c27144ed8d0653d224fc6170c42186cc6689cc892f12b45ad4481a1823ea40c291ae88b7069c8a3441d8d0613821fbd1a72c2a44f21ddd6f50a890be630d96c885bb430cc5b91b085af268c0398071007600f403a80771272530c195896706c60dd444288e32c261a242f2862704ba205c40788b10f2a4f0c9c68175137226544f0943712f630044e396c9135d0a867af90bb0302429214ec15921d90286310862711a1016e04480db0e26663202cc68931dd015617f988480a7013c02586130c0e0baa002c047008623bc8ae90190142014c02c8f8300b6015431593eb00ae45348cd829d22ce0a1446f88d3000a164c8c8845b230d0a7607998f080ab010c80c88ef00aa4644114c0f527dd015602a919b000a08a202ac05500b601647c180530142010c80c804722ba093c2cd859d230e453422388c7050a459c079830a8453016c02c8f8311be25e404f887e80ab016c02c8f83008e457447793eb00ae45348cd8005139e25e42c9805532ca461a02dc0591f060284023915d11de18bc31680572336016c20e8055232200144bc405b814218b43178043203223bccb2918700b659bc8c8405b91de011c8ae80a10c5a015c8cd862f00b23e0c002844712f1016602980432e5a406202bc24f084259ca02ac41d08364644223918680a708a413c804722ba01649e5914d008640641689167056e014c02a805700b666fa116cd0703d108a6023915d00b24f2c8a6804320320b448b38229050a5e2c7c1422980b2236c4728047009216ca101c41b32c90166477804722ba16e48cd8043203216ac168916701420164328919101ea107424f845f232d016615b805500b6016417c874d0f12174a050c0432032011c8ae88ef1bfe37f405080f52322080c16b82db05ba032c8c186152f02466c0028af313c6) (q (ReplayFast.packedGroup 6 0xda4acf4893833a405a447c4af0a66137a446c88d133222d4466888d1392266424489e4911b223c44f88bd003e01bc46788c9114622a444983df090a234444b84b1111a231c2b948d1878e4d6a454c88f1192228c467889f117a18844569973115223442b9889d0aa65b2444b48d188760144027801f00da01bc25b983b08ee17e446396349193233c46888d911a6236c02588c891b7227c46788d1111e122446981a328f22084365958513a12366035806903e1234e028804b009a600c8c548c991924132468c8cf119b012c02688cc919f223c44a8989296657f448f48cda31e421c464c05111a1223e44f804f009a23244668895090a463c968888f06664c4a466c8c9113e2334028804b009a233c242918f210e23464689852919323344648895119f251c4058854919322f4464889308766052464c89f117a232425b88ce91a30144025804d11a611e4468918a91a70144025804d231e23460d683a30c2d233e0358069009601340f893a32a06076c42748cd913e01ac034805100962334467896f112607c442781db11a249cc23c904c919f0c442c388bd009a233c44a88d30ae626048cb8131123d234e34e94a091a301ac034804b009a463c84381a103e249e2467c89f119a01ac034805100960134242918f210e07c4b97836f30a649e47f59333031e20d2466c8bd00d2006c31598cb06e64f32465c051009a12dc46248c98ae6223244fc8bd130e22342b984b7113e266c463c051009a14cc462c69d0a2d227e4e28689113e0a3449548c180a20134c1248bd8ae22234025804d112a22de8459197034206b4455d47b25052236028804b33d922166658747320d21f60b384d710fa21fe34e853e90fb059cb454875830e5d62439c17f309921c627e95a690d74e042b547a18f421ffa430c28703123aca149c1670526594242cc425076a5a7237dc0310df521260cd8134908b0ec420383cc906300c407386d48e63103c01b80eb02b21b4a38ac03101b61b2236cc4af0d3a535230bd34520fe11e49a345eb88525a622a4c0e30db1133e207841726b10ffe0b384cf2ca10d0631c87c70f3e121cab4427b886618e423d40a184760ccc04fc3412f6e04e203bc2bf057a4b3203ad06720b60aec83f407385fe57cc1709405305101c630f825b05de0a2202ac411079100fe0a8814f262d00f65a28aed06fa2bfa01dc151026900e62479910805f1dac3b687c31036521c2a44019865e5d5a00bc037088e103caa340158032005c3438621005e005401d803d29ea0cac186836306ea1c5448495010bd5006600c802f12cd005e00c801500e200e400b803d007e01d402a88ed12ae0ffc2d3957f0456244449f88c10616257c17785d71092256c04f821f1f6d0156017807300e200fc03a807700aa55fc4ea40558142234445e830f007a00fc2d385c70032005402a85d711b10286050861706ce20c431d82ef0e6200bc039807100ea01dc13d89d490630d9c30b89312ca653ca30bc015005e2422050c03d007e185c2d480a0905b414415e92268f17184c2384783a0da0af4957473b831605fc7c442c584c20b1238ac01504c2097445b4713843e5092388c62f08e112763b68829331d09ee01e803f319a169c30b9860805f006413d849d0e2600bc00a871111da655c473471180321c42389c6890d0e0ffc4ce449d803209ec01780150e2223cc47a88ed2a92203c9c4849c8e2309ec017871112922444344952a8e2300bc30d83810b660da413d8859005e18dc3449561108916f6344990a8b670e042d9449db396239a13dc49d04f6203c9c4802f0b7a522a24ec27b101e4e24017990728ca248c01d803f2ee909ee13d802f0c3618dc01e95850d6a0d8c24e88250f8e1c449d5887323762ad44ab4711802a00f401f88f312e6169cabf85c7320a231224ec02f091b506432d948a84f712340178637093a641c00a803b007e5dd413d449d891e186c00a803d007e209441087c70d96194c32b86dd0d6a171c17683630b4e621447f82ef11a11236017861b007600fcbba886b091a208436595850d6a26f41b5957f119d12364d386910e2509ee47c9465124500be00a89030c8a20b413d89a1093a189401d8039005e005c01e803f00ea5dd41158931135a519421a8821104e26d436586cd096213844e1887d0a3a15e435a94e7031a063c0f081df06d612347ab94c91eb116f600a803b007e1a44bba88f88b670984cef449d893a00ec01e88dd06ea0caa24ec27b002a00f44d0890312ee4eac4e68687295a00644af43b386ce503216bc6892a7d09ee49880151206519441086cb2a9256141d94055807600f41b1832a803300ec01e836f2769005613d849d125200f401d832b06c6006434482d73392203c9e1805529ea0c342d983ff298600543499847129e648c2de45b380320b5c2d995c90b6600649c589168b6700544928019002a1a2416b8693136a157ea4584a58e8e506224ec4a50032005434484c100e200ec01f80770b66157c38a849d0e22443c9ad84c52aa625da38ac5b3002a00644c1938b12d91c46252801500321a242428971335e0eca2d9c4a5002a00643448443076618844da9583131d129600c8015098201c401c803f00ee128c25285b28ba7180423845b380e201dc25180150032332c40c86cd0c36130401f855f0ba616cc247935b098a) (ReplayFast.packedGroup 6 0xdf451d4d6980fa020c1854d638d3a664a6aec0392c0632fa01cc039191212246414d5b984e308c61587dd1841355e1bd8c4096a731d41bd8cc094232d4c1c38b6691ab23545084d079a0e330463a83791829341e6838bdb070e30aa683c38106fa2f225eecba718660e2c5714bb797c62b3c1c48bbe97670df4cbd4ba787020de41bf8af4974707542bc4b9d89aa63425c9c17513992e1e0e5992d01a52dd689881a120692d7e041807f0a7d17562c984130ba92b1661694f117b90b6616c95190c2928465bd837916c923561c0837d16a101666838b8711aa01645ce8a11174e12c46ab8bb7104620843a986cb06224e041af8b930c1a09bca98959116be198434e869b16ea2e8c5d983930fde2b126abc059173a28445d3836327022e4c31286b5101e4e245dbc8d506ee2edca3a8b749aa3209c36693bc976b123cb164a1194222edc46a83772c0a1f0c6838b870726615c5624059976e23541bb8bb500b21d1ccc74d0794222edc46a8d07158a2dd41ca8b5f04c219141b498489a0f2edc4058a109757255c04281ef07592e5621f8441005923565d58bb5172a341c5ce95ed176a28445db88d51a822e8c34e85330d52171ccaf87f70d961ad455a836306522e1a6a0c637320e209441088270f8e1b2c36686570d6a15ec17683632be1341e3448bb716ea1a4c46a8bb52ae228741468ba732162e8c562837d0a322e1a680c3130431337606b80d5004601ec1154cd9848a537a4d3c43f134d20462bd88110d692e562448b9499af1a1426e83c101893326ad499ca98ef01fc62bd6510649306e2428d1497ef1904c704bf397e633cc2448cdc97e7123c2438d0c97db2a9c559848f14d5196630e848f0cb12f5e04095a096b3094c1934b5583fe0c9a52ac62516b2541250ec4a5320d286ea27880e93c718f43f4c63718350f8614297488773109c1dc83e08017037c3a687490e5e1bac3f4800b01812786132996693bb552c19149d982a2102c275852c93af054429694e5007527562c083ed0bed26d631c84891369274e2ff860708ae0244be649d186ce294a4e7c50f2ba92736ab2960493970dbc1944137ac0a1afc36087c32c0d002611c96930dde0304004800b026d271e0b384d92f89271627e81b930b9270ea9786a52a7126fe1288322937b13e42b549b982ba500a4dac577319e194a4d9c1ef03da02124d5c2ef30e5267e1e981250059262e08096f107ae128a4bac439077d24be014802b077e24b409442c386660b0a470cbc5117e119caed48bf816e02e40109600917700c401a80370066433c7ab8467219517be35188f4832b0dbc323837506c617bc41b88bf11c2065431e98491175240630d945d320d065601880330bd21ad4407881927121c6c470945f069a06522f7c9010bde09744b2891b8d1e51a2480c627006200d44da4599806a00dc310859891af1724452444b806200dc219861d090e112a452c81f288a54a2451c13128c64f1243cc0f906151e461c3891a8c8f191c46b862710f20dac3c886b1101e4e2449789d728de27723c8c64711ae21e41b58627006200d43c889b912b51e46344899f0c8e235c43c836b0c4e262c01b80c50d5a0c4445189ab13ba5174a9446478c8e00d401b980b3232272a323c98b006200d401b89010c8e25d431289bf30164e9c4e587910f2a205ca98865d31fe0dcc4ad464793ba275c30d862f114a262c4808647006e0314a29864b13661aac21d8d270c2a256c12c8381137a5032452c9d70c3624044c588a5137e2774acc882510421f5c3cf87c70d96270cad7996d1996272c4ba85c72a5e267a4e1c035006e16663438598937b0da443c49b984ba26d6a77828e920706a40a7832f12065edc9ee49af857e236a4d6c0e905851e761188233010600ac1fe463f8d2a0fb431f8437095a1e7423d4015802a34024d3c0153181268e00a97f893430054ca7499d802a5b724cdc0152bb9265600a96d688d300542344991802a64ca28cc0150a31263e00a98c4931b0054c504989802a631a4c1c0153139260600a986892ff00546a8497b802a512a4bcc015299525de00a981e92e70054c064971802a355a4b7c01516a925b600a957c92cf005450d4961802a28724afc0152bc112ee00a84ba92af0054a994953802a54724a7c0152981252600a94cc927f0054a5c4939802a4f02499c01526fd24c600a9446925b0054a334929802a5102492c01526f9248e00a93d2805b00540164085802a021248dc21f123524865bf8369140d1b9e3738342923f19fcca680c492375094a229942922f19fc33a867b32192446ccf99c89213005421494b69207053c09948ff8106117405a821307c90d4e344835291f31874c5347ef870a1fba227c0df089d0b0e08582c291eb059cb28432986220ca2479c68732410ffe33d83fe84f7121c13d48ef88562fca476c62719b1239e0b097f091cb181cc2a48e38b12678a46fc645276d005e0a5801690eb042443a43ef880e0fba2d8c0f30b61237611b97fc91b70374c1548d38c6e2952468c0db3319231e25788c6800b011400248cf833e62a2145c5f5051523361329866919308fcbbe48bd8d1264aa45ac02b30c922a601b97a082371874c4f40a3802a10b412a94cc802f041c08d400d888e60bc37180a30006003400b4549888e1522451c69d2d99227eab69530912f)))) (q (q (ReplayFast.packedGroup 6 0x2d8a131cec30d4e3d0c0cc81690fb63cb478881b51c4a36c404680e1028659dc0868f1d1baa098cbca4f119bfe0e8c77e8f11020a041c6ea96b51e793c4676186a71dda3d0a785c6ab0ac23cf276bc1692f891f6e3ed83a91dcd098e13186ee8fb71f6c1d58ea51d8638946ea824510ea0554bf0436d9b0a3a947618e251baa3bf4143815506d91f6e78583632b9e3c4476b867b0ce267ac33e867103de5d0c042832304a61f6a788c6711e1a14dc3544f0d8cf619c421684210a213c2e79e86710d56664c2b04f03865e5eea780c44309825f1a76bc67b0ce205840b485149da717ec30584708deb0c7414943ef88f25fdc37a83ee9d9b3ea40c491ae9d933eb48d9818924a53ae626c97429d670c7c3424eb19d623acc123823925753ace758929f047a4b72758c23b049209149554eab83c6535c0604e9b82c6268a74ac9a3085a556a73fc2ff30ed1dbe168824d0455003e120832f2ef21d5c3ac87030e5a003c099436d830e5e0c1a486ff0ede0db273bc14b065e5ee400c4e75ab7e00b2738d2db262a194498f48a38d22228a4e6c4ab13991fce150818f0fe539ae34f851699a712242478cd2986b122461a4e69a08246940d3913a9ccf061c0c48f5485433e841504e63a24e469c0d090289cb7396c0d5819f0352401272dc3f7033a066c8074009857a002222dce5108b6066c80c4e51a366116c82740a1829e0282006c40f0019287e53b94f1143d393e10b8a829b9f0f04cba4d41862229441888a59146205ac33b9475104a1f1c52b8d41148e2b6c24785c70d5214746ba4d4186223504529868302d628c452c947510421b2c52b8ccb149654bc9d583db063e1a9c2704d6b879e00b26a0c31102d628c452c85a7a96651d2140c13122a505ae188816b14620a0419c838714b10a06188816b14ae28c44258e5106ee0c4c52c8a51050235ac5258d410d4e373c5268da30b4e294c524861b1096514ccb98a4f1336256a6d1c127027704ec6d14dcf8b8e186c52c9907104a1f1ccb68a489a830c440b58a570c360ddc33b86a90a66293450e868714a654bc523848f1a8135ae188816b14621a4c5f6ca570d12157a140ca59109619dc17682810d5235ac4ab853b0a6e2fb26b5c53d0a722fb6525888514990a0630d86370b8e195414087f49483189ca298a488fbb122431c843708f652aca0c463f804a0fea1a6c93108e10d1e30d99bb28310c0e51a8a3d148628e451d8a41091218fa0b5ce5b06fa0c0c1ba8a170c4e0d8c5538379145e2224728837706260e9c559816b068e171c2d38aad069a53ea2d3c5dd0bae177c6f698f301090d1e1818e5b06fa0ddc1bc8a2f074e0c6c4448e510cee1aa41a386890d0e2a2455685a70b4a0f4cb7580cd12ed0d1e28e8e5b06fa2acc553997f14f505ae72d837d15662a9c33b816b0d5214f429c8a89152a0be453d416b8606396c1be834706360c745538e510622171c353816b02762a545f686890d0e2a2455693ab0bae373c55887dd14f52fb672d837d06060d8c1ba8a170c4e2acc55399c9069b65c440b434787520c0e72d837d154e0de451788891ca20ddc188830315662fb450b991900e629ec55680bb037a18e4244857f0c3225ec6b5843708fa1e6c9c78347069a47aa5f6ce5b06fa2acc5538311344e0c0c30f81d51022122453d465982860722181c3771cb60df41bc8a2f154e0c4433b83ad05da0c1418182ff1566285c30d825d344e393c6e78bed0d6a205c3a087c70512196432b81ff0b8e18d419586a91562059c4d1955a9c9f396c1be831106f228bc1bb83ad05fe285cd13825d1566186c18182ed1ca22a9c4448313062a1a0c34086770cfa24c47278a890d6a1a2440b88150e821e9c14481ff0656046447a81292e865884354808103922a5406682cf0a2e26049f34e4f86220bfc50b9a271566186c17693811ad61ad440b8741051207fc9d58aad1c9e29ea72dce5b1485198e321862506ce0974a3486b50cc6592c40b4e5f9cb235aa72dca45147a186c72c8a3b0c3639441bb8e5b0ad228e451a84891a81396e423897a9cb3514c51a4e519ca239641c1837b86f6291272cc9fd06fa27a2728c31113d628c41c48a58876709741d94bd9a7864e24187837d17b1393e21b863928ad38a631b8e189c4f189ccf04e1984ba0d9cc244e17ab965192298c4af0a621382704c4232d31275e085841513ad098e124803302aa098a703c15702b6057485c4e0189a215826f9c59f303a5e62374c5d90109029620383b108f202941f8877b0dd1379e080979e9bc705a429f4de1acfa093c4ee445b833a116a222c07f0889377e81191a1034244826ecd0a7234e062c7c74a11a4be441c0bf91f691ab23545084dd783f608ba6e7ca3314d60df45234dcd86f229126e5c12b2a06066c0d090329b9305540ac908c9b8b05d45824dbfb1162c1a2c9d34b2522164c9a04c5f8d261a3c3488c5e9b7b15ac0e64db386f20e046204a1194222e326d5c185030242f26d1c1ed02d514be20a852e9b3703cc0424b399b3227dc59c8afe9b3336645288171196536660b78177152d365e7f8920d030a445a6cac2770a2d362613098489b0f346c5cc9945189d360e3e485789af3013c12780849aeb4e94cc74d739826121c5f84d6f891e121453c4d6d954a64945314b53870e0ce201ec03d07062d4a6b5ca9f149e) (q (ReplayFast.packedGroup 6 0x181c2ac4dcb9bbe372c0ce819b2011372e81e81a7226d1fce8a09049034e46b216ec7f305b9224e7c28dcb1126540a83dc1a920f5466e2ed808480eb466c03a929d25d543868e790e102fe48c2985d20d0336465a8ddd1bb23f6066c8c252dda5ba4bee92d9141035246b296ed05125ba194480281a923694b7691681a92341432683390c920a239dc82d52aba5ca4aac91a52db8b92284a968d18f26264b44843926d829e49b23c5c6010f154b2617396eb0f154aee21e8098a51f0c44cc45263a4c64a3c7ee818123d14a3e0c1928ea43b4f2c6eb83269edb19447adcf6d257642c239dd21d0e7606047ad52bb83163e6295cc17f03163e4295ac5fb0c1611b2957c5fb0c1611d273acd01064935ae4988d6b21d924feb6f991f1ce9174e1ad893f0ba60d72680cd0106554ab693c9333031e3faa955c18f1f8d4a9e4d397bea53f001c97245cb8c1a172a94ec2c1254d4a660c391b0963325dc1924b0d96122c342438b18a4db0ccc0044e37a99e38da785c0451e15459e18983269f0b372c8974e67a2ce066c8e947f3aa1242b40c08f68892f186c24b42a18fe60a847338f852135487639d90a09f173e2c0c590a29edb05fc0c08f6ca19b17e4304860331ca0aba6b2d26d1c5e43346db4d5fa43a359cd128d5f02fe3592948c2551b354a3e0c78f94a4c749447d581892361491e94292350ca249e2913c2511b35480e8a2925f035246c28ddc19f034644ca8cdc07700e9464605680af30094636155916b22d1462e0ac9400a3132bc42e48aeea30f17ec30682b29f4f3e9c0c491aca2d717ec30682b0a2d30c7c1495157a50a3fcc0c7933ca2ab60140595153a1f205fc8f2514d8bfe56aa88cc5f931f93e76c358f9d0ca2115693c845524113e76942920f02fe44627b9cf731f39452e6b68d6f0912296a8a4d0c71f5e06148da4f139e264502890c41f0801443e0c28fa688ab05fc88740a5818a68bc6c88e3f1c7a02946b343b7852e11541db4d138c6e344a136c2e105ce013c309826d04e243b2885c65126790a9e8b492ff066e4ab214ac2a7052943ce0a99498a1db00b449683bea0c7054c0ac90628573054c0ac90ea80b709fc15c805aa19b0554ba8508d82b25ed27becf7d21993c2e0248f0a9f3b3e74846814f2171437e86f819f0336458a86fd1cb03464482586cb09161943660248045231108c611a82311d614346023804522693df60748f7ca19b3df407680e51f4d432e328927aa00b498c328925a899f10242675003a0064012864d1411cee48fa859d0b3261645f419992c8a16742cc8b5832d22ad42ce197833725693356197833725710fde66a83f6a14b1804cd5509d83524692828d1370ca24522807c045201d407602290509ebf46240cd92029cb703a47af43f787ee396c80e81ad2239419e83390be9e6b3cd47af501b8336068c8fc4f7382a63dca2d2d0130ca2406a1dbc3c1018a0a9415482970b4a0edc30a5091847e09149094f3581da3cd2847c08903424fdc755872305de5c1a174c10b05d1419e85b8651218d418e86c865121e5416e9148651248d4146024804722a9403e0238043200d401694782432639400e120824925393fe6027824d01093ede7db91cb035a44827dbc1ab034e458a7d9cf1d042a080a7d8d67d06553ea62ba92fa8fb709243ed429d9c0e0a727d0d12d034647d27cec15502a6052c89c4e63881e0f326cdc04b1b35335672d8e63034a068c801449197662f42245c4950922122c66a4f7d9efa038c0758fc29efb3e7407392309e933d2481e80db1f392c2624784891611082610483269ee705640a690909ec7012c07780849ebf5914b2090629e93038c06e8f489eaf317c35e4f55884e0ed410185d707f93d16189831512ee3d0e4c083be9e7353ec34396489b9309145f5814f1b913cde122815517d535ce32498aa97d7579c17b4be597ca35cc5f54f3581be4122797c40926cd3c76028841b01093c6e0d0912a9e2b1a7c9e54f139efa452c1f0912a8a5f15d42974f1182a6078a787d3710aea4dd2785c04320213b0e06f80e51e8937feaaa83fb077a138a5fac04917e9243e07480e51f3d240e01b83430eb21d7439a982d292d1f6e20c94008eff05640cc94948b9b0aec15f8ff887935a5c9f4842909c1098e354853d0a66050a003c10b120500160028e4d04c61aac79685751e6e3cf42b0856309aa3c3c796840f0886130407586a71e863b0c1248e2502a659e42e686fd000e1dfc1e442638d563cb46ea85751e6e306479e40059e5a1f6c7858263000a1304355867b07560db4210842727b213742b18f371d4a3b0c787844301da09140ae88a886db19c4354400584c63c2c79686ab0cf60eac1d183a91e6e3a947618ee7082a03b4122815d1e7a158c4878f1d000a0594b67836c921f110c260804911523c3c26d84671baa36140c88287278d00163558f2d04c63cdc79e87db07560e8c1d48ee70ac6110c761815d1d4a091407684151e16130448781f1000a36c41fd955500860ebc7878955806e551a487c60f0bfa5554ad240059d86057477e86ad036a38940028dff06920cbc487940284c73c2c7968263075614ec3538f4302d23a9432883a307523bf44aa958b1e21255630886050d5a2554a898ba712093c467738efd1d4a184430285fd2f1202146c282b101e20a1c6d882e7057e) (ReplayFast.packedGroup 6 0x404222dc45b16ea39422dfce4d1c4a06746d84593a7f215820fdc6a703f513e6bc581d2899f1c8ccfa41fb875207ea118c10b109107ee7b6837500320e7429b85330ac21aac43e869d294212dc2b3844303f60d8c28e93f909fa13e47b9836f31ca0c4c1189657099e4b7486f91bb1d3e091c328816b21b23d7c8f98fe1081a1bea267cf9d1d3e1cec9f990c9200908c62b388bb1ee6396c1fb8f0b1dda3e7430d86b51d3e203c40c846708d64f0c36685a3163a164c26782310b7e60eca0382350dae1c940f48489157a2c8457b991515c908c646982311235164e2c9857715b12c7678582e117aa487468982351235164e87082ef00b22b2c55b83870b25246e73b84cf0dae1c940f48489157a2c8448d8b1c9cef3fcc0bf91f323b239dc8954ff3a206444c8759097065e46227b6c0190a663bf62b08c010acd3a7e7b28f6d0e7507ee1d481fa997b3bf47264b2997b2657c4ad85c91601229e4598cbd114d2b461778b8c89eb541c35a41fb8a6e006429985610d5621f42b3845f08b2168c34e94a1096e10ecb4b848306c61474a1e93f909465a3499f839d09fa13e403483f7077e3e7439d81fb09ea0dd44bb921d25760b8412c8ad1164e2c9458a8b2932e62cb2568cad105de3fcc2bb930a95a32b4474f8ad883f75a3434e94a10b7e60ec0fd94069fe71f2c36595f69f3b27c44fb89ef1d3f1a24cbf40199d3e1a9cb918e9f073a0ea435385330d3a006435588f51f3a408a00cc0191d3e3fca006c0e70019244631b8910853b054c14e4f398c423ce2297c15b0a5d2ece1bc8bb29357187c4d54849829a2122846c61b32d91c560218714889f08e42274237846e59a20a5c14b2d65418607b91928b97180c2e54e0586ea62026f9c1651c09274e1298df2933b183c4e943ff8cea0ffa109c5df0425262601389888ccf0e0c333428b8bda0a2a37dc0e30df51a7e34f899c92e71ab44b95023a94212dc81193a32295408e0b593469fe71a9c2b882f29d3f14dc2998e9f09365a547f95009a0c240240d490229dfb3bf40cf8e249ba3374498f8e489d3f126c8008e9ea10b484c1428f9ea00312dc9d1435187060d4279ec38b07062eda74fd10f0a6e5a5499f80191d3e15c479e4e9f803214e4299869d11ea662c00c85712002423a24ec1811afd0a5e048829686a312741a844fb8092010c842401980320ea41ce934b06ea5e2a00cc5330752423400c86a72e460e74ba1819909ce073427d8e9ea11b126c29980190332139c34e8ff31d3f059cba181292452041474f86f51bf63afc0a78135048a5edc1a150678bfa183c23a4ff3b3fa4aba5fac25303f900661d4935900321a9c99f82f3a6de4bf4328937680334d6416e819909ce13e427e81c7267e3dcc7be86a720ce491c0f187210e461c0ca68929905e6006497542f383c61c9c1798ff3211a00c43288bf526c14a6694c97490fe23e029acc39d2697072427e81ce8207040c6bc82e28f3b16e43ce533f81ea547a98ec41f07f94b667d18285242d46663908f10a11b4c748cc9353048a42328adc32f065a456a871c2bd1f71006696c90e30032459214bc297279948a633e86810de948465d882ef18292636c81898ca0c74dbc7f8844726b90ae683182b8a123424490882412451450615293d100f608627a0d141248d3cae7958ea30ca23d0299ed42b28620e42833d06724113fce7f586511fe54a1e2fc860105c5432e94390cb246d49ee93d80eb01d24bda93dd23701da49ea08ec15302394c7e0bf8e20a53342b4ba38f6886035b940e542fd86020bf4042511ba67648340c19282a187446c94c90c3030642b294cd11b031a4a6288dd0fd24a205fc8f45111a1ca446c3289110a55b4b9c99f865126694aae0ac814d22dd49d6906911702fe4a0a847cec321164bf47f8931b2506465c0ac908ea2af4ab4955865122ad4236197908ca4df3b8c0c18e2096af59f45ab8232a28345049998183241145068338183267a19449725067a3a21944907505b84a239d2566cacf17662b325cacb952f7d41462b5938109353bb67858e5b27e6419c776923f2282496c197926e9ddb00cc9f98f0b1cb6414482d81071dda4014328832f24ea1024a7e4eeda45a3bb491c421384265aa2937d26f247e419c93e840d262f00cca7e530b97622dccc9e8b84a5b718dc62f8bfb97f6195a968c6190c3e016274fcea11d3e0a4a843d2db00b13d3e7ff8f4f030a40ca608cc1105de421a963c02303f24de295cd3bb2af20d7294ed30b2505464eb8d96aca21f03fca8f50b58ac6159c7c6c4b10ab53d267c6819b1ef10eee25583ba943f287c51a4ec39d863d227c5cd112a3d3d767c5818102fe3d727b2cf6521524ae48d64f65a16a4ae40c08f64a16b443c85f4e679cce48da843c0590b922eb2824c1a12325304660885c9181d36360fc822a8adb10ec2b642978c5e0a5c30a473b8e7642d21ecc3d91b1940bed0d8d909d8703a47615013830a061c7ee4d019a02601c4bb4f358c5e0ac272dce5b1e6927864f0967d055d3c6e97a904901be421a004c0df00111fce3f99013033a3c6a809d02f0336404a94ac037006a4a5289bc23b258d41ee83d912b205e06b48f9507ba26e41ec80951378356069c8be5101ae5e253cc3b5049a5a24bd281ec18302fe4402154c0b3055202427c2c24529310a7e14f98769bbf))) (q (ReplayFast.packedGroup 6 0x53444308ff101f64fa4a2c935d26ee00dc2088247292e218c44388672212214a372c77f0586446cc2e933b25fa48349419117263603a408488750dfa4ff4372819d10c2422cb2b8ff09e4f496443a4c7782d60c92161c2c30efe0e849a881cd223643ac8cb931b065e27a24e8c9d11e4d26b6abc968685871dfc99d82c326a2073488d90eb25fa4834941919713fa0d244d689eb070e617c19c42c38efe4bf463b8395223646ec94e920d25064dcc8cb931b01d2042c16181e325a61c84393967d0e064a6c42485212d0931de94e911b241a4a0c9b99197263627cc41780e90a420914bd34bf5a4de3922511d1b30352451a4e8c5751e6524e63288bf4917f0da46188be1070e33323bfc27d0ad517161929979316109f63bf86ab127209f486192630b8a22fc21d93a30d0619d425e96510d5231dc19180792cb2601423680232b451716258938131d109f649c91930efe24cc355827d03ee274421d93a30d0619d425e8bc1064a594463b9659010211b4c3a83fb0b8927466b7936b2532147c9bf427d9272464c499877f347627fc31b84b12f7e4e042188d6f277a269c0fb868d0d421a6c1078bf50c36522c96d9087104a274413e98f493ff295c1b38a1492734decbdf85590cea1a0c3559279064917169f3862b27d617123bfc9ff0efe430c9558a23087624e49d14a238efe430c955926313fe5d0c8c9916312665ec40fb829b075a15cc0cc83952cfa4dd478d49ff8efe430c95591630d5615ccbdf93812abe44a42ff86130c0e110421f8a2330f25e6403e8bc513fd4aae355937b2f7e156433a9279aca23fae04096628eff4ed43bf843b27464e0449cc62f08da24e425e8bc12faa5964cf7982905fe192a3bfd2ab03324ed413c81f71ade4824989927902b21dfc9db8fea8eff5ec414d963f1cb609143bf4d6fa29635ba9dec4b109be04945ca53b7a7ee4fecba451298d5612c4bdf84df0bfe181c894914d07420bfca9181c8a5574aac9dad37b0ab2126c3178939178210acb78969522314ea61c4838314614b6619c99a725b14e861b58920a7170dac1b48b8aa0cb1a443498a389e8f3d1c832537f949a0d9c505537db3860c8a9bdc43b09354dd61b48d5c9317262c24d5371b20e28e29b3c6dd14d14d863508684a6bf10acb4a535b8962137a311c623331d4a1662f86ba98372fcc60d48e58d362392832caf32b862d3a7a3caf306fa41921bfcf4706fd3c3e206935e97eb3c3c942447797ea11da832c38916093f467e88f7f06663eea5dbcbb701d203748324bb7a466037c825449189222eda3edc15d0fb54d660a79142a63f317c35f530b93c61b0296ecced0262310296cc9fd070a291296bc34924154aae2b99162a5474f3422e80232d354a66cd18a0883ef0c8c45c8683134e1562048c615012207da3f4c6bb29521fa2914d34d268e15d492f521d8d221a4c62d521397e6353a901ca8d14e62a8434886430c4257328ddd2ab007e45128d5d8b10645464e99b92510aea4cca8b1d16325054626128969a8bab090c2ea426784ce00b28b1d36f0aea4dca89fc4b10ae61552894c10d13054426a2896caa1c71cec84882451eb9435e3068681287d3f9e8fc9109030a3f9a862ce211b0339240c08d8084130c4c104508fa1ca062c7e44f9d815a35aa6b7cd6f14d13dae7b590c51f5a06148d94c1b983633da7a3d08f07063e722e6c5cd21ae0aec15f8f46a1af438c7a545cd8b9a061486b82bb057e408286bd029057a46fa2e6c5cd21ae0af47fe4f6ba25242bc0c08f6aa253062c0bf8f96a22706ac0d6912ea207448c81281a123453ce679c8d4aa1d7480c87581a3033647da875d12f033e46027d5d0eb246a03947d550eb81d2038c7e34f1f818a104c2038f1ea1c3031401b80111bf201140a7810b31a5437e1878c72a1b301eca8f50c98eda605a84bd08b033a4832847cb0507022b7a823c625090a2042811d2d924594016afe8c4e9fe750b4a544fe1b1ae32227dbd45127421aca276c80b150d127e1b78fe10a6600641b183751fe6127c34484ed0d1255d47db8b789fe72a1c5cf90051951127e34495f7101e52047f9849ea02355d46394ff389da55d4cd08af3180231aa276cb8b0c4e30c434984ed1939127e3448a57142a127c5214fe18a6600641b18d29202257dc40793c306de2acc1b18ccd1fc20dd45de825d1fe54046299801906c634a467b86890c4a1ac440b8795156633dc2998d291a9e3454a4f997532ee2ef41e0957f1aa940263499571153940163138ab5101e2f6462a4ff3a71a32027f0c1751a8a05bc6008b4e9f6f1a24aba8c3f0cc6312a7cec38b17c13db65888485163d3d7e65b837d18d50dfe6668b4f06fe307a785d78b03913a7ea8a82ce88e73a7c2394eed85aa50ba74fc43931292ca630d94350f9d2bc630d949083f7186cc0c87ce80330e9c0fd8b29075200641b18e9f09fa1624b8685330ace3bf40618ed32cae0f6430d86b5101e4e24a3794a915e12ece5d98387176d2ca6241839d075207ec30686810b0e16241b183611dda4cfc1ec934b06ea4b4406186b5102e203c3e3995f16524622776c01909fa3a7e29985929cef458c96b80a1254539468f98fe1030a440a5eacfb720112dd62fe860f08e12c7607a978692371e141f948bb9176411c89f81a7235522ee45d902d034244a245dc19d0336) (q (ReplayFast.packedGroup 6 0x4a0c0ac82452f39368635180771447074435581cd02c6288a659c6813185315e6988d4f18e6304c68587911771238e7608daf1d4637f447e88e280ef0e8c887807691fb037c93646c3857e0b049544397a3a63f240c290e480ef1a9c03b42f3997e34f43618c12855333041548cb280ef0ea40f7807702d20bcc1cb991f06ba050c13a80d303a50bce1d58077075205a435188fd2db20bcc4c34a23ad76050c2c6860b004224924c3cd4f154a34c46858cbf1a4254a43a398f885e73cac4c3856105e5261e355897b18ad23f61d580772db20ea40f781690a76021447e9329255a353c65f837d18e523f660782111c0a0aacb4484d72dca271c8c897b103a501de8878076907b478487a81851fad185e25884d7254d01de03b856a893330ac8948cba85d31a1cb6542d3b46a353203bcc9b0d461a9c1d581ef075206f40dc82e900de020c20f84250a7623f48a18c0f1a0e0b4c0fb92eb0c2e41fcb3e807717e10b4e35586a7075615342a58567077e601c3178b191dae55dcb5f82d3018a20f477f8def1b423a3c7788eef1d5e00dc0a7849891fb14ec04186ab0d4605a41d582e11d2a5c4c2f793cb06550ba635181690d4e0eac0f783a9037a06e40cc8de30962261c47e93e31346156426b82e91c0a303a174cd071f620ba247ec9871bc612c435581692286303c47e84d7231a36d4511855891fb0cac702967d010a170c47e51439a0e4b7c995932520e24c8c328913f88f2342a4c3cde3096205a41708987009e135c042824b06550ba68f092ff22e24cac17492bca2571a1c69c4f339a9e34c46908c7333b632fa76bced71985377e7998aa69353186ca2e498d9a7e05d466042a998be523a14bc297055202e214bc46b052d261e170804f2dd61aac6ef898c91fb27044d4892b1392261c3c888fc94471aac2ff8607087661e2406ca23101a4982889c7cf2bee2caa84dc67f342a03127fbcff721793b4e06283c11da5421e8f29325035245d283cd16b1d660aaa66bc6810cfe335a818c245048e4c2280cc3b52f3120a641492faa02f405c83f9181034e47da80bd113206606a480b4ff79fee06ac84d4f6db0be6762584cb091ed9079e0f391af24ba06a48a15015a06240548bf81a720f940560d481ab202921864308cff03524062825c2531ce91b8607282450dc121a6434903e82f705ec92e817b235e06ac8255031a06247d40d6912c90c306ac67f46e1850e1b84430501b834a06ac8d84fa184e24aea511c80d144533fe84091f9034e460a678d20d232e06a49a84bdd884e35e2510c38517b927669739079057a4b124bfc97f033e675a4bfd1f9034a40d2406c80d203644c246dc61b19e1233e010982290d3468c0d5923c90931aac2a697730c2920a6414819f033645f2414d1f3034644aa406c19f0336460a2a1c19d033640320f3d5b71f4105ee0bd91f5033a41f20bdc19f034a40c202fc05f02f615ac79d417ba94a017e0f3817b00be24cca42911b154e2a344368869147a2a5c19c8691095a19141c386bd104a208c41087450f5e5134906928326e64d442a1815b072617d44fb8131033a233c27982cd01d208e467f4767925a31f401641e782f64cec02f817b22362a34553869114a21d9c0cc920d25060d240f39351222e0e54b728a3d144e465c0e580bb26360ccc4064767a23627dc906929d1b326174387c97b064913a62eb897e8997535c0f444c38626626a0f5c17523d105f6c8e86ba82f7017c265817b126615aa0bdcc0f23d24cdc928815b02fa5e2c9318fdd01c6022c0f587210e1e15ac8f48541098606640e1817b021645e2261ca51151a2a9c89f8a8133b628f20becc0f24a24cdc0ad91e920ee067406e81e90e421bac46d82b70ad615cc0be81c51a0e4c9a0bec54123d2494483b819d01ba056c0f487210dd6236c39294d90e1e1c0c0468edf22f2042c4ec8133109205f4998830f29e61a6427495550ece4cbc40284c329c5132e2b5805f1052132c2b981c714423f8617f83ac94435cb46839263210d20a64998d270add132e2b584cb0ae6071402f96e500e6430c6839086899715ac2b981c9072a0ddc0cc805f0a82132c8f4933724a23b7c8bc907702b603740f4810b011a1c8437587030e1e5e4c46d81332f0a21240be94f3061e4cc434c84e90ece1db4aaa880510524cbc26199432abe348a265c6ab06ee017c84390c324c604641b48cad198230ac5ed8c9732861e44411895b0f4e132c34d93f48997132c2ac93a322c6110451044cb8d0612c425e989b0646328c01682170d12132c0568fe0a2c715642ff86132e99421e0fb8aa5042e186c8434c0f981e451e1b58369170944a6343990aa10f2a9c51e8aa120b71a4c82cc6872bc93cce5468a51147a2a9454b8aa1095a1a4418799070afe1a1caa24e29954e283c5288aa51c5228f2607d80f141d00f601e8cc115fe0e246154bb786d216ca4d6ccbb181e202463748758536416a3bfc1510efd219e14a80fb135a60fa3bfc15d22711bfe01b803524311b965db9233209649048a1926d24450b0e0ac814d22d909f615f82bb20b1017e161877f267609f41d086e503325b94861920d25064c6c88b829d021221d49fe86ff00be5f7a372d3512676446c90692830692067cae289ea84fb1dfc8b1933b04fa1b940cc911b25fa4834941937301d2056c0f187230e4e) (ReplayFast.packedGroup 6 0x1a6c6b98077094e451c17f82652be637f417180cb0d5207b411386e8894f01dc2e084a71a9e32fc6398d490d0e55d2253c4a700ee17042aa84991a6633046918c751a9612a434c830f11e5155634486871a3d129e03b85c10aaa34cc03b869b0d52176c2ec85c70b820bcc6b985890aaa330479c8c751a960c3c1e086990afe1a1ca7d8815100a129c25684e11a7e1ff4093831d1755155630d84990d0e32ec6378bd933a5126631b921d0b750bce68380770b820bcc180c369197e126466042f385e60c0479944e380ba1552179c0770b82138c34d86a90c2e0bcc4c646178d3616247c687fd0c0e2394bc096c489c7341c2718cc11a9e352c63a861b0d0e0c3ca5882611829138e90e98d9135a188427145c18d362f4a24bc4971a19138e343955c898f3d7462b44318862060c0c390c6886342c40c691b4845b47b481e9254822b53cc63a407780ee04545408689154e2a3450e8aa4822b01dc5468115154a2a9cc8388210d961f3c64d8c0e822b01dc08a8d27154e2a345528637045a2a5c21a82b394c64eb46ef422d90de4e0425897bf14e635b421889a716c21a6c551411580ee13545468aa5154e641c41086cb2b0a55fc5504077845a34cc08a80770a3a0acc6888d230d1212a426384e317620dacb088817102a1d043d384c902320b74861809b279a024c1b78bb10c4e0dac66085c104ba1564147868316a9138e28e84c71a4612a43448d4f1a4e330435c88150f4e132408c83752185131e69186890ac21aac2a58d0d09c667742638bb089c712a40618815101e1ebc63a869928360f9c1f68d4d0d36559c3428d4b061a15fc33744c79a9e348c2548d271982131c1e084a90d121ae440a957f1a9631d42bf849d8d320c3c40242b3845a272408a807709c60acc16e856b0d46185a159c49d09c6045403b82b30ad5170669f84ad1039138e26b8077122208b42718bb1099a34cc08a85c1270234fc256881d01861a8cac8491189c6127604d822d17620dac08a886b0939207669f8cc1131a5594ce344e39a4e135c116811500ee138c43585c19a9e41445f98f6489c708b466083690a7614f4699809b093a33041b489c9270202bc4c68d3f010a12b410985451a961f0c40c94fa893b08b46a7861b19e634345f98433089a1e5440b88da8917391c24e8e1e890f5cdc71a43b78d221a3c69742b3af7e181c30985ff294a12c49c0853b0d561a9c35183b70c2e1bd4759972f05650ede16e90c3076e138a116c22d0ad60452116cc9b090e08b44c39147243a26a40be43019a0e1702116c22d090e1aac4c3848b10421b2c48889c702ce04a4abf8375062a0c8c0ff85ef0b121f3c1b48300891705f4245869127b6345c656881d180d24462438987323a01dc3538375178a17cc1d683770d82208436585c106d26352245c17d29521a44697422d9936121c03b819904590ae686f9654845b3e2c3558d110ace261ca5285ef05ba430c22a89110d4e0a7c05c848b248e61ac13c82a50572400c1164911a1860e7450884550702357244fc6772d751ade6838da08cd7208436886cb1a710bce179866b0cb61a444888cad0702301a335c2f331b2186ca47912b2b99121e64d81150ad64e04c8e848706ee0e545f886c1104a20843cf87c70cd632fc64b8039191230ac30d8433113e4e6c32e938e8cd719ac410876506d265a2243d3810a7614f403b991b0d6e121c65f8cad1d46641a243c07732360454c8e93811d5e34c467e8ce70c36236c24384330b66205c5f8879f1d1e4ecc23e4eafb23a4e0434886bb1d47208436588da9d1f070c74746b7981e253c6fe466b8cc219ac1878c450d6e30ea74dc24517d5236e46d86b49d1f14f46d786a31d1e183430182e69d1f1aacb5d4bf197e2304a35cc3690c361ae2263cd230c360da43449559098d2fc65f88c068bc7178c35a4d39a9f634e24b0c3db12c137f61b183ac9bb318dc4d486ba9bab1b2c3e74bf1982a2fc4a6987bc9b571db440d87ce9b4337646d58fa302fe3d82659c67f0ce632ca62bd0b91f3e06148d14b87a11e48da0e8d11b24ea3cec37a4115822a0e840e845f3b1920a820e8c6a703a117063e7880f271217046998cc118ea17cc69145c1a8565b4c3488c5a860332fc65d99bd12b5074608a839500ee0c040e8807f00f2058c0b38b87326e009401197b304561a8c1ce85c305422a9c5468a73144e2a8c3c88a3c860304541c980770852126cb4a8f8b267e54bc9c08ddf06023daa0e8c11507260e5403b81d1039664dc02583770d460e742e08c0f1c52368415086ab12f6630c33f82928b830aac8b591192cfa170462b8bc52ec60a848ab83ff09ae01726d0d2ad05e5074608a804d02865b940148021073a2c6208acda100ee07440e681cf02c6050cb7280f32ee6008408a811306c2034c17f8daf2f1638a402e82dc9b5f14f429d89569b431a9c6d08d11098201e403b86a3075a0d8c0cc81cd039e36bc99f8dd49b43547c6d04def954e289c51e880914a1368603b86a3075a0d8c0cc8da1098214f46f78dd503990bce5528d3105e6353a6eacdfd24f639c48658f2b02b207a439196bb2dca1be471296791ba937f66988d4f1a7a6474348948e9bdf01dc3518da10a7a36be2588cb30d565aec0e64da19b4215845af807703a207340b197431d360214212931b26de4bf49b4935d24ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53a2777ceef1f352f6e7ee8bdb23d13d7698290ef030e47727acd12f2066474447e91c49e734bac83f930f230223f49664bbb9776144204fc32f013d3cce92f81811fc93cae7f6818124fd3c7620a840926c913de27f84f69dff41349129145248623f491a4ef19de23d9c0c090aa9de3062c0bf8f929ddf3bbc7ac8181213d3bbe0c5817f1f0d3b5e11c90d299cf339c8d04d4d98e23532757ceaf24ee10449334eaf882a103c9344ea3abe65014170429d853a381c7514e27a9b25b9a35ccc310d7232026a5cd4b249d1dfe0ad877e9a73493c69c91e684275754964420d9c4e4ab2101c3b504065cbc109820d1e3a02a40164ea3a48205540ac90c09d1f102c20893549c6b376cc384e299a7e4b8a713d111031a432a6fec5390a6e02126f7c5d70b45377e92491e102fe43d26edc5d9233535b620a840f26593546023804320a935368a9924c9a97638c8f34d4981ea4f526a3d74f1c69325e980917525c2325c8394be597ca2f3a69fd30322ee41d447e92c29a7306047ed4d3382b6376a698cfd923ca06049264d2fa24a409c47e91bc9a5b428c0c190b89a2f03d4a2c4d0d81ea0722684d1a50aea479a681d07122e223f495e4cfd857e4152679d1e521f206147ec4ce7830e42da66bc183031e3e42250c693094133460fa92c699771a7435396f71246145a4ebc57513ad325e47e92c098fb16d43254c1b9836484a638cc71030606348544c71a35a061c85f422d886208b262dd24503163f5262bd1d521ce05fc91d4c459ff605fc8134c09882a14b2289c5132a1e14542108bc08297052cb0c9756980f4a8482f4bf1a3d643fc0c28fde82f303e40bc96b097b7061487e445389be114c2704bd39a1233ba5dac8210d962ad25d6cd512a512eae5da990697432e84668848f1a052e86244946c96c34cd42ba925296ab1214a57949e944f0e0486499689437171c84649d5856e1d424d6c2ef03f526a624d9994931b36aca7945e38bc612b450d4987ab0a01622f1c5e3291d25b65d28c091c4e32c2488c5dd07ad0c061c9830091cb05fc7ff48dba5ce48dc0c191d291af01fc0a148a5a46a47440c08fc6903b490cc4690ee900761bc0c1818f1f111a5634a869918fd0ef61de97b28dd31924c5945db8b8e26aa113c2270bb661c235cc3810d71129e18784a68d730df45e7461786fa1a4c30b463d842e67ba30bc30f0bef0da42a2455586d2186ca1585b30a8f208436587bc8a8b2f6429499d2892f1a243438ca4869715fc25342b3aac625b4ac8417d8d62203ca4081750a8e15142fa866d296104560928116817718bc14a847080ef326c08a8e29022a01dc54b8aa7151a2a9431b9997086a0acc5404077822a2a945288aa7151a1a4403b8375092e185c513817d104a1f5c2aa80bb069617da30bc115154a2a9c546869100ee0e041309617104a20843658617270217da30bc11519962a022fbca73154e2a9431b8a63315e27542bf8aa30b822a822ddc80315411556317826532320bfc9ed82ad15425c04c2c40bb94c62a945539907104a1e7c31b8a731ada10cc23e80bb1bde01ce1ca8072892f0454553861b0b66289c08a8aa732322a843439202876f0ddcae24341896631f2029c441087e014c016411599360452180d6d913290b4e34d8649058b18741a042b9aafe136caf442a98ce6335a08ac07705520c046608369057235341ca8d4f182a04546a58c75182a53cc16287692892484215cc39519820da460a81150b82352a08ad4fb101e4f0c08a42a9855201dc1808d331982353c1b483b71a9a31d418782b905a615aca9c8d0d19e60fb43e794ab04f50b4e6a68d3305a6352ca7d88170fbe207c68643b7860233041b48d4f0c3634cc03b869b0b82352c2bf868729f6205c40793c318ea0c3c34c94f30cde129c60a84ad1a46192469f8d0d06824e046794301892e0c0465f8cad12b6641c41288210fbe1b2c61587cf228e0edc65d9919178a2f6c24cc5c71c2d0edeb858c968603125c1db807706022ee41b4863d2952523c4108d3d0d9653ec4c38d492a72236a180c497076e0c0224bc077092e32fc656990710421b2c2e098d4892f01dc24b8c7306d255d434385c11a91125e90e83018c6e1aec41086cb05e70da43e742b99a46622440a86b885530bcc15482b906d2330215cd14706d232fc656895b0572646464b88d719750ae61b4895b1856341c5ed8e17310e0c02154c2f305720aa46998cc118ea353434c830f0b02129c6918d4f092e12642a98d3e894f1a2425495b331f112666868d4f1a9a18d42c08cf32426236c21981fb102e654c17687df1762207c1ba98df05a50aa617982b9055232fc6398bb92aea18f434399131a9264645d742a985e615542e384990d12129c1548ca2894f0bcc15c84990d0e18dc30b84a718b62294622455585e60ae42dd855519461a2424c45558c6e1264344855518a26464c898b9a8b7716ec154c95b195a18dc64b82a90aa600e4cf88c888b770ae431b84990cba1a1c30b85bb18b634b4c899919174116ee31b85bb323254bc2fb8bd9101e236a2fbcc4516e630ec1f6825d0bed16ee637837d322616ec02c461798e2351cc89991917590ae668382b91982353c60a8c751a9a0b1490885bb86ea4ca215cd21d0b7632fc15c8c128b77636490e8d0713521af2253cbd9101e1f3a179c2f30c92) (ReplayFast.packedGroup 6 0xabc0638167021a10a424f853f09ae19cc33c81d1018e0abc0b3810d0852127c29f84d71b69065e2149696821b031c086849f2156031c086849f055e14cc6a381670a6e065c06283c10d0217ec2c683232f5201ecb4d80af0acd043606382af021a03141e0860b0bf611c41bf410d8d0219fc17d8673018e0abcc618167018a0f0460c92b5021a5ec4bd681ca821b0bec06382af0d0219fc33998c3183203141e092b530ba595c22d810c85f70bec06283c10c1617ec23880c7055e0dfe749848a85f7031c15781970d02161c2c68487064658dc855837f1c2216242c58caf018a0f04b9c80370bf6163426b975d16be0044b8b8d532d361b5413c82fa890f031c157857306ea0e74bc581c90ad65d74a5242fb85f61d7cbaf83432e950dfe7468e0b030638b2157c0c70d020abc6af837f0d02161c2c68487064e0a948a0978b0432008403f865886ff0dfc7258e231ba50dfe06386810ae60abe24f8324832f1a9c063410d96123c92063c681018e065ca9d88ef075204320cbc6730d52065c06283c10c1619e42fd82af08e232cc2b182a90ace3cea157c0c70ce642a40cc81972142059433f868101ee0ea41d5832304a65ebcb89851132965cb4b7288e2832f031c850953b215206e40cb812506c20abc07f945886c319cc33f8d94832f1834063953b215206f43058197013216342c5970300590abe06380c50782065c30585fb08e242842b381110ad5065ea9d80c7215206e40de81bf0b9618343408361214205940ea81190cfe161c2c4858d013603dc1d4832301865c0cce182532f5e278c65d928500ee208441386cb0e321b340cb857b055e04947ce9374855f161c1b484972b0a32d2063c37f018e19cc33f86813186122c2b182af1da50dfe06390a10cf254ec1bf88ef2162094c15497430cd50dfe339867f2e520dfc2be807686ff19cc33f837f30ba15f613b851086ff5ca4339867f0b12162c28a97d32df6595c22d8b3086af23bc086c2530645031e850857d018e01340868d7b12a50abeaa0953a818f54ec850857d1a8e0c8406383a7073a326c1ba8357340251642458e1d018a0f0430585fb08e2158c2b48077161a3bccd0e88d4818f54ec850857d1a8e0c842e3860d0d02161c2fd8589074e0e740619a012e060d5c157836113c60dfc96887090906031c329943125091c2624580c50782182c2fd84710ace049406a89528afb54ec85086790afa0aa4ba18e470cd60c8469d466b802203142c4858b1e62391c70f8e651d7a37e420882412d0a042c0cd870921c25e1427397d31e3115f6a9d90b1018a19fc34085870b121634d0096f90afa19ac0cc83232c6e094cbd783ad038a071c65d80771db6390c71e8e031c7e37746c884eb07dd19ae2be953b0ce65be4d0090a10cfe1a0419197af1aee15ca2bed53b2df2680406190b12142180c306868106c60e9c1ce836106ea5e2c4a180b905ce4e043358ef311aa16244f1857d0b0e57b4a3496270d1e1a4c40b895b18922f34c568c688cd7030c2c385891a0e19ac98550b188c2673a855cd3b1c8d42863409813214142a62c3858928fa562c2f050a3818a0f0430585fb198542862438d5f213f1a042c3858d2a762d6419382a5043142760ae815b1c5d36de7298e88890f121cb9b8e03030e36da6a3d74f1a8e359c0c48e029bd337a48f64091852a0242849c29b30ed423e00e806b025141f6a1783f69f331aac2b54de99f32063c8da4d7b8386573a6a9cd531c5e053c6ee4d53829a05646f4437f95e616242c6823306fe354a586c5752ece06046bd496d92da34da584cb0916193aee74e82451d7541d601b8035252a1bfc2ba92968cb30e7432c50738d5615c2838d67d22ce5532747c4151d1d417e0c08fbca0ab136c22c8566a07f24b426f4fb98a9638027bacfb9065e0cb47ba911f030244d27dcd03f06663ee49108181237d3ebe0c48faea0a3200cc36483b9076650281fd13d1ef60604893503db12e475a805d103201640fc0d39138a01706740cd900a9fff3ffc81e909d22754106328822c988b31148205027a24a0684813503d8346067c8924fffa49245c40cd91e09fb33ffc9724f4ba0e245c40d391e09e5f069c7a54ce79e5e339c0c1818d21413e267c48eae9e5f48ac86d817f23911dfe20b84151e5d0b0e3bf82c326b249027c9cfd903024792586cb0d16853b3607e8f069a7334e4766818f03063e4a70ece431c3a06046be502f8c220ac2801c56121365ac27ffd10b266533f680d904c980f33f46034d2daeea3d5436c4c579a5a315a7b8c2692af10a9e7b882a722e20ccc95e45f18d2617c2778c3db09c11206778848095a32b445f14ffba05e38b27adcf5b22913fbe8bf907d261a4b2c47e92e89fdb062c7f74fe9849244da7efc0f91fbd3dc6153832f065a45427b7cf71031e060c7b74f719ee2062488e4fdf82f261e27eec035219d335666a915b22dd3f6e88b81911fe13d667ac91dc9f934c148ee81891fa53e7e1ce9262907720ec7e48f9e9fab424c86a8ffb11fa436a696cd2d031a61fa62dcc5b21e13f260c491a29f8712bc28b4cfd857633f2681d2ff1a064b7a7d8d2bd25be0af48384f9b847e091411c92889f233f0c8e7818124612d865b093389daf091476b4f8ba5e215d49774f898aea103c20493569f0f3fa40c5910c813f053c04f4f678b6a)) (q (ReplayFast.packedGroup 6 0x436d00800d2df207c42e381d5018e180c3068589180232cc03b81bd05ce317c4f186bb104a209c3ef86cd0af6287c2448aaf1486385c51640a7801a54ecd0096f903e2075406386030c1618342c48563196650f40de807705ce317c4f186bb104e1b346b7857a814b03141e092b503c500461d4800d801a0484034951f021a1a040538323344609e42c3858d2c6e031c00686a70242013c0a080511e3e0104026804b014a031401b80111aa60f64a4c4121821a1a040538323001a09dc0b382511212161c2c6963702421a9c06380c507825ce430585fb08ea391c79f8ebd1e4a35fc70f81590492111c42686fa8243003413b810d014e04820a0c141049208f473641419d8a08ec743412189ae059c34085870b1a0c8cb1b82511212428a086c0a7001a031c06283c10c06183434085890b1608fc08692b5255e10a407d83250646059c0ff86a72f5214cc0928caf05320aa4042824b05ca04847fd9a2f1455048611f80c50782043495a92af01f600340538681064a059c214832303fe031c35382a9010a08d4bd48125053214cc0a085890b1632bc0e88f1f006e0484a4c96e51aa50aa606386030c1a161c2c4951310ee211c43d88410d0e1f4c440410d847e029c00680c50782183434085fb0b1a043423082b10d4e0c8c86c969a821b029c0068681021a135c192410d801a1a0405386a7064a5d74063867f0b0e162402e97092e2e04345578aab150e0eb434482ae821b04341548e1104923a9a157c62106ee518406142a9818a0f04b9c848b006e5d7c8c5810c847f029c00686810606003435385890b160abc2998caf1e3e14f429d82a9123e029c340848b0646049405498ed2e56242c0628037047d02a68b582112e5e02140548928855f029c0068681055e0c0e19184290c1a161c2fd858d2f0e5bf403d99f6847f08fc72342af801a1a9c15481e3818e078a154c00d0ace135c13bc0a7002905060cc814107b1029e05385890b16003424f8caf018e031401b8e471e32048402484070d4e3af479f824902b252640cc95a71bf2066c70f423fa3163af20f1d723018a161c5438aab078e29a2053c00d093e029c006816709ae04a40108d1116be5fec74997251da5029e00680a7093e120c28e80c70186161c0f1858929522aa45518a910aee1a44343956e83c7208441386cb0d9a15dcc6e40a7874e029a086ceb51d12194476240a79c26122c30180a7001a127c28e80c70c1619fc306858901860e740f1823504962d7c17189e3021a156c1818efb1d820cb4741410d8b12162c006849f195e242c06180c507825ce428e80c7006e4a1441386cd021a24dc11f819900ee070c2bc8f73293108fe2c4858b001a32bc48580c72b4e4b6471b410d898216242c5800d195e03141e09739018e19cc2b9819903920434082826283c7161c2c69a08824704140a1410d818a00dc1e08d65293265f40ac8dc0814f1a9c00640158d020c92006d53b2a82003433c82a9018e03141e08510801b003400a868106ae54ea00ac681001a54ec2e380c70b0e163400a8df10842048c11f937d04ee15f4062810d055e09e48c381ff03c638fc71e80e7088e0ec49e39985014d078e13c857d0242172ca6887232ece0abc0f1819f07423bca13bc1d11dd6242a11fc015001a0f12091c0152a760bb42e380c70b0e16245508aa3154a186431a99b90ca900563068681001a54ec2c385fb0b1a0054158937c802b0034340953b0b0e16349be823f001a122c33582af2a76031c30685fb055a094c00a837f024638bc1228e2c82475d9c09181250532125c0ce808d1d56078c15b82770e42680c3758e791b7239ea091c2530b1216342c59743211e159c38480ad015e042c0cd802d03c6048c39093cb12461c0c243437f847608e4744401584f2122c08682af2a76031c0628037002a38bc716834317d61d7415b94973406011c7154015821a031401b97672f4e1c2400a815f011e02a4491849703a2640211fc00d018e161c2c48aa115460eb41bb963301850036a9d9541074e19ac19082af018e03141e0860b0bf6122c11f870708e2159c260812506fe15f40068e3f1cc23ad470d8e970dce0f821bfc0c710da21bc1bf808712511c1e3358375064208fc245810d055e031c06280372f161c1c24b8043292e1d7438c810d018a00dc02199012ecd1c1e3358321047e122c08682af018e031401b886d292e1d743838719868638ba383c86d021a1c1a384cdf50aea37da383c0c5006e537a335c681064a54ec33588ef2a761a045ac466ba13603141e0860b0bf6427c6614511a56a5c4428846598a1605122e5c0c52e8e5d6c70d457daed2359a288c0c50b0e639c54044979b22369c2ba8da88917048471f80ed1c59121e73c97851cf90dfe08680c7018a00dc36994c729a23c84be18d7c847f36dc729823f1ca90abe84e87071c85074602480431b490436062840f08223c82063c0c7021a443c0e8810d018e1a042c3858d0d4e0eac191837f22d663b410c958b21ae0e8cca580c3055e3b84b9188bf1ded0dfe063868103a20c8c192810d018a0f046f980c3055e4ad4b0f90612e5e084429d97dc855f1a0419281d50a3a180c33f860d0b12135c77e8b5f00ba01dc62f97132e8215e44f1938283a30ea4086c1d11a8e0744157810d018e42ac26b959a85f71b4c39a884483a3) (q (ReplayFast.packedGroup 6 0x19fc58c49ad86d626b25a2cfe51f8e0aec7de4b438c8602fc5cd4b4189b6119c8304aff848a092432a4aed9e7a08fa56cd185034e420a561c0f11e0d27de8bd819b24a526368d991eb031a063c8578f972b9e595c22d474380f2250a39fc7430a06569a144cb4313ee0a2457f83690e7e2b644c68aec8e7f27dc1448aff06d22d0c39f8ac3168a18dcc898aec8e7f64645a0868713ee0a2457f836918d22d0a144c28929862b62144cb4505122bb4a3288210d9656146574289968a2b0ca618ad916860bbc12d89f706d6328c0ff807105121cfc32d8aed27120e1ca154caf86e62d02651c36f107d321e2e3851d194d31a6576803d308a2d12628c07713ed134e2cf831f12fe134c1dc4c4982c206dcae797db027d30e620a815d0da92ffe24f8d1097d7127c4e34be98b6a5a425efc31d0ce52f4e199814d2c8d2e4e2158d788f875ec4383978a8cdb15d498c46658476582a2f6c17517265814332866d0f86610c2fa85ed277d2e9e24f8ca6972337b43544b898dd61b6c6e380c096a74f2c0fa940731652c960858337026504860d282bf024127761b4836713cd2626892854322751d0e3e994da854709344ee4179931205e415142898c4e54f43a182888ccf199cc584b0b9502348a140c38505012a065408b2516a6326c6514a8195022e445ff838b16a6328cc208b0b10421b2c35a958506d62e2468f4b9b88fa1e7cccc4b9196a6530c6514b8986e62e6a5a9cd2118a2348c31b99cb1c3220845cd86cb16a6646468f967529f52d4e6918d2118a20df4349855515012cc634e88ee961751e467c4a5f8c3a623a2fbc3690da1169e1c494092ba5035e2d380d71936321a2d3cb0b14be17dc5c88ced1016321c9dd837306ee30e42d38ce88bef2c2c52f85f7190e202c67645f799d6530c5f48a5f06d61f3c40793892b3233b206bc5f719d9025eac0809701ad17de61c869306fa0c3c2fb8a5e961b1a743fe4b098c3656ea56ec14f30020cfa55cccd317a528be34184d1064923ae0278a2f054e23aa517cc071a050aa618782a893bb59f44ee439f873e23423f6c6390fd907ae1b481ea84cf09ac1334497b116296424b8cb8945b530c5a94a19950e665c54e4491892228bc6e68a5889232d4c5188381143108fe2488ba7047e2c1a515c6890d0e3492316c5d70c5a645a513d6e5064926b631d89ac94431a7425d886c812f025c30a4a1f82e237120e8c1d122310b7e54a8a4514f61c4c55842d9aa4a0b7c16c4a13a71226762e59370932b3e1c93543e1a7360f8244fc58104c25072006c00d113d13de00684f682f300340bc4989801a3f7a14bc00d052d0ace00682b28177003405d4849801a21224bfc00d1d65254e006936090cf003443346f5801a1bd2048c00d0121250e0069878925f0034b5d4295801a0a52494c00d22d1247e00698e485b3003416c491b801a26722f7c00d0bdd242e006993887ff00341ff4293801a0a4a43ec00d10f923d600688f491df0034a5048e3801a662a466c00d1311134e00684d290db0034ac842cf801a0b3a426c00d2efd211600697e490830034b284509801a14223fec00d2d991f4e00696b88e3300345ef4709801a5afa383c00d2bdd1bee00696c28dcf0034b584695801a5b02342c00d1b251a0600687fc8cff00349fa4679801a4f8230ac00d0c2919ce00686848cd7186ccaf466982e25bca333d5cf1a5918d61b98b9e8c330ec41f9417d86d205f2164c2ef059118360b88af08c17186c3128a6886b358241ac4603828e0514010807901a10b96bd882e48bf70094015843f124917561b486670cb619849cf45cb87125b4a2c6c36b06d22ae2172c2e507ed162e7ab945f0c8a2b722c4cccd28a632722c3c669102d15f69e1889715e5144631b999f0f9d125e0b88dbe891700340798e9e890f4ea4a6192d887c3091c3a843c785423d947ad83a7078d0f663288ce6878f194439d43c588d20e744ca43b3aaf61f3a1bfd433311d0dee1bd897f236606ac827437b92fe49821b0d6d5251d0d663e78a6886af0dec52c43038c6e190c53c42a3854661da172c1453146051a157c4831f110aa63228a26801f0534007401f804a007a14cc76330b509deb6298b2847f066451040c58102031211ec6910d29089e324822683c750b45c4948a83a3181486641a39a020c920a0c6831e89003e0d1800e82430374755410d806a175200fc01f125d031e94388cc818b020c74a40c38c4e0eca054c91b0d91029e1d18358814b256c1b38a12802306d4ae7400d801a004400ac06900de128a006c00d018a0f0495a8011018e21bc42a884f090a3c92006c0150022007400686812d6a604a00ac0112e0654ea008c00d002a443c0084015801a004407f94592a75004600683ab014e005400885fb001a031c30686810d4e029429d83a306b202a41588ee12e4627fa054c0c507824ad40b4860b0c1a17ec07b91550172008405482ac802b00341d58011014e00340b4851d03aa03141e0860b0d0217ec2c480c3002a135c2b383232b4a11c4bd493cb1e0e14dcca5810c802b004400a410d93c601dcacb9284814f029ca9d800d0c1619fcd0096f903e23cec2ac8120814f00341d5800d2a76004406283c10c06182c30686790b0e17ec2c683a334025be406180a708e204342b090033482670cbd781251f3904860dc83610ad5) (ReplayFast.packedGroup 6 0x10649b146858c12180407a868486b327ec1ac880f271227f4a3789e886b327f43cb89fb199627c41ac85530f9e5064ac289f506c6197c32d89f9289e4eb4a9787f513ce171c1b389ab13d6204ea42833886b30a244fd8ccb13e227f43cb882f106627b436e953113f2196c1ac881306c627d449f89f3196a358c6a095cf2ba227723cbc93513f6332c4f8893d0f2e15ca49fd907104a1f1c3488637091e2eac56d996110ba03a40ad8247083252623cbc5332a7227bc3cb89ec927b332c4f889fd13ea15bc0f1869d095e27b43e783db2afe66044ee89ea926b56144fc49338d0e5062498c3bb0e0d24b60ad960a8027004c657492b80262e6a493c0131395099e0098266924b004c51045fb802617ea48ac013127d1c3e009870e878b004c1e2490d802640fa484c0131c6924160098dda91f7004c6fe48f1802626ca477c0131b5d0ace00982b289d3004c27448eb802625823b3c0130ecd23660098f9c80bf004c02f41f7802607da17ec01305f9232e0098b94918f004c58c41a38026068a2e9c0130ba5230e00990ec9177004c6b5414180260502458c013133d22b60098908913b004cbee40a38026028a44ac013134d224600989a0911b004c4cd4469802611a2444c0131321146600985189103004c4c748778026260a437c01312f521560098976909f004cbc442b580260ad2425c01312e10ca60098328906b004c4b7482b8026259a408c01329351fce009895e8977004c25d466d8026255a2f8c013129d17b600989488943004c49943bb802624c21a6c01312590aa60098924805b004c016408580260212059cfa925ed01ce336931480db4d3c2ba934880d7004c26d8125069901a67b8969e80a30c3c1a7404f8ac61a042b3404d8ac6159c34084b1063a1382025c4eb1ae9006e24488108027006c00980418746571200dc04100260e4c1dd401586de0eb2009c01500d6004c1bb801b0551004e02080130752646a009c01500da01a400d830b00d6004c025804d11d5006e020804f00960e5417083ab32350056020804b002a0dd4039401581660e841bb805106ea0054034801b05520da44b1896b129a245450e85bd0d0e252c4ac93ad042e63aa154c2a912c614444b542a980a20aa430d8511121a31a449e42a993ca24d41548904816702cc1ddd91b008102ce0288375002a004c43d804f009607541d183ab13620da44b1896b129a23c450e8bab00ea1a1c4a0992712b101be24490b280d701441b4836b11850106028801500262274456806b00d201b403788b112020da41b5888911210056463908f3022005200ec39d0541005602888c7211e007400a8013008222b4144888d0ac2232c00c889509123532020c8c7003a0144025804d10ee07241bb80b3008227944db85ed12c502ce0288999128e17b44c2404186ee01448478015008202cc0ba884f073a3532059c96b12a22454250894a808301044b58951139a252a020c051211e005402089bb124e213c6388cc88083010458589c90be224aa020c051211e005443784890bda0c3c63883bb13490076035805100d207c400e8c9b0ad206fc009804f009601341d588c705c2158403a8f5911f605d4478401d80d601a447781f0802701ac034819903e2012c026801307420fda009c06f00d601a4036801d00265b54059401d80d60144034819903e20074025804d1d86005444688bb07ee372c3f98409073a20d4150900b0472597469c804106663dbc4c440b380d600740288069033207c400d804b009a0fdc46c839d105602cc150884b025120ae0cc806b00d207c4025804d07ee0e74415883580d60144034819903e2012c02688551102060c2a1482b80d60144034819903e2012c026801d07ee23644e0839d10560a84094855d118e15ba415c199009a01ac03481f100960fdc1cc804d00d60144034819903e2012c4e0806f2d2e1fcc1fb88d9073a22ec41a8573306a15c446586a7211e276c41585ad0459276e02889991016251a4e0c06b00d206640f8804b009a224a46cc19911b20134025845a937306b489849b180d601a402681f10332012c1d588ea91830a4c192488ba5023fb488a4889adaa222a440c04f0096013442a911f0342408243dc07705112156027804b009a215243bc569118121be0288915127a17b449348658c6e2fea42ed3a50d75215689a903b034e467a427c9b1091226da415c9db09122702020c041105626e2423c38328f120d634d8d7280a3014441a8847109e012c02683a308b5213e4238881111218dc1bb86c110421b2c665885d00a2212e4638572908f0144035806903e2014441a804b009a0fda028cc9b108e21bc4258bb511122204ce5882510421e7c3658ccb10ba231c028887b10ca21542b588072702213a028c0512ace561443b4bb5809601340e588ef87465b6245dc0510096013445d47a18c4e16cc19c47978a661a7425b886d11de1e841f387970a2d1e861448625090a1aa42e38bd704f62bcc5a78b05176a528a13dd08d0f4209ea5ebc9fb13fa05ac31147978a661a7447783150d560a2431284852b26573c47198b12eea2f5c2e383c132ea1e543cb88170ffe5824cb68c7113f52fde31c99628d2f1a5c5fb4cb5896e1aac34e958c96af2d5c1534cb3b2de1aca657c9770ce531a61b4996f15690d3e12e83671b560d3a5cdc26b04ce)))) (q (q (ReplayFast.packedGroup 6 0xc3cce586930d3a209441088810f8e1b2c54b88bd16160f4cc6e425b954e09ec6288a8d04b6283c51e8aa50c6e641c1468389104a197c34394c30e8a228c55083390fce14742e08aa284f728f4552826516161a245538a2d3215099634e84af10d9096e9dd8aa7154a18dc51e869306ee1af441086cb06e663720d9c33928ca209c38e88210eca20943a28645036602fc53941b382620ce41c281b303aa0994b6a8a0f04b60b24552426586720e140cc8a5107320c3ccb4963b06c651aa0adc2fd04ca18bc79a82ad015e0844042411b82b6253408d827b151210cc31c861d2a9250e41bf8817155a171c3ca87c70892113432b83c10b465ba42fc8a1704fe6264558869b058909ee08d827b08861594169815b086618e44a6861d28aa50e41bf95490b8e205c3ca87c70892113432b83c112a209fcc57849b1e4509ee22582d304f6046c0ad894d0c3a5524a9488170b1e24f41c9894a8b1f15a42198795089a026c22483c10886126c2b3906288970b4c41086cb2a910b4e13d811b02b62534a2a8a7f05a6112c53e82fb1501112e42d88570b1d0b4ea948a7d0ad20c0452599cb146d09ee08d835904f60b4c225885710b6163c2e58a368b1f139c9c489351501112e225815b05a6163c344943915521a3c2af458f8886046c2b3849b05a60d640ad84330c72253430e858f2a920dfc7918817101e20642e387950f3e1f1c3ea93890d9a1124226865704fe56541e0895688970b4c13d869d06b2056c4a6843316860ce432482c5102e5522169c11b15121a240ad827b154e0dfc643955284f7046c0ad827b15122a5417c8aa684f70d640ad8433129a2d0c19c899d0236056c2198639129a2094410879f0f8e1b2c23d866b2a920f9c2e386e914d9046e0ad84330c72253413d851d0a66046c1f68a8d18a254a4cf88b43104a2a8c169833887db217432d9552823710cc31c861d154e2a54316811b2aa615dc4da8ab107ce19743e685c70d36556c3ea879f0f8e214a13dc15b129a112c55386390c3a046c1f383ed152a1a742578fc30db221b413d87c1102e54c436e86b50cbe2ab41b19a2729fe285c54f95d10ad2573a13dc61d0f8e2564329411b886618e430e847b04f61e6c3cc85c70f261b2c3fa811b089a1b7435a865707822ab414396e9142d0fb61f383ed1562217c40b86dd2ace2ab242fc69b0c7218743e386530b8e1aa2225c4c102b610cc31c894d10be139ca9499f1104a1e7c3e3847b0cd60f9c2e382fb18a22a8c5a1869b2ab60ce217dc61d0d222194a9488250f8e19ac12384330c721e7c23e80df08f60fa4024879508962084365885d0dba046c29182fa90bf2584431885f151a25049c4893492c32534246895f8f8e19ac4acc5c7194d123640b8825091916462c884e486ff18741bf954892af2a84b748a0e92a32a64b748a0c929f553c9ff8fc280b710cc31c861d0f2a1e7c3e387d5089a544402d8bf690a74e6c19c4667ab0a29d20adca7b0c6e056c4298851129a1874221849b14e6199c5378691320e2eac412886510ba03a43e382ed0cd6171c3ed8e708ccf110c4a785630ace056c24d8a73000a18742998b0d1ac6199c51a8a7b0c6e0c0452499cb06fa3864412990b140e1f1c343837507a629d24a7c15b0886126c4a6936e83c700a4201415b83c6253c30e8a7b129a1a444329907104a1f1c3358247104e1b34273885310a229cc2b98bab0aee0664074815b0a4252624a7c85310a229bc2b48a7314f60d6449a93892bfa28d20f1ca7103c629ea4a6c4432295252e28c8940927b2a545498637149a24f45058e19147124f651c893d151e18f45e299191522171c70b8338927b252c9dd8393127a2a324a5ca4d14722526343995687a755fc10b8a2907a6251e45c892b8c2224aa4a0d46f147124fe1c180c2927b24f406b861b06b229bc2b994531516154c53e8689051a28e249ec35910be218c5098935891e187431b87c90fea203c2bb857b0cae194caa4841902b603a4123960a906b0f3c13347ed886e1fb2110c2210e7a20c2419cfdb267520be244868f191918b62428807270a15da141cbe117c60ce43de8283177d151e2a399068b2f02b441a4555a34e061c85e44f78706663a039c073248911ce041968d08e50ef667283bd17ce338ca618c8509ee50644079389339630da27bc3bd17ce530c6428ce30c6e1a1c66f9919171e386461b43bd9066338c30d85550b8e0adc1de8c85105e16ca1dec69b0d521ab41888ca310da59f42e184f70779155661b8597190a0e0415b8ce30d26155452e4597906630dc65181ff19c6186c34d8693070e519499e882505de1f5c5c785970c5a337a419cce1126a338467185c919be20cc642863706e62e3c12d82ef186e087c1c393b928c920ce6718ce10c6e0e040618b8f127a171c2e48832927b338449ace17186d22ae25b88950ace52fa419cbc519bd20be1b48a5c8a533474294882f194114a6a618bfd189e347434986450a522e64ac78a7e8a5314a468e482f905e2e641b38d86905f66d44174529a77614a41c98570905f20bc4079389115620cc6938ca0906720bc419880e91574014591483397b2313a417c7cf1a3514a6585856114fe14a46508c4f105e2c8c1c481db115520be1c994c327760dbc5fe949d173114a61b48c4f0d260df41878bd90a52203c55a4797882a) (q (ReplayFast.packedGroup 6 0x67e1268d712dca370c0a88e331daa048c76c841501d63aa404785b11d8e067c0ec8146833f00cc013876f1c1e39bc0bf819f008e08ec879424dadca370c0a88e331daa048c76c8575031606ca0f3d5551da1056e362872103c9048e0a88e331d523b546ac8163084a048c774815b0df6050a0adc4fd1dc9048e0b180eb023e16142c18249082e056c72b8251010a366c07c8d9d1ae2010c01896a50112055c09186c482b7092401a81572dca383c6e181d70e6621ca0a8cea90b0215fc0f38ed9084a028c2f6815b1dd23fa41288e6f1cae0544ad381b7036a3b1c6ce82c10e55054601a85810afe05440ab82010f19079e07e81611d523b5408f85850b0210540f38ff9010a39bc11a825504a2011c7748e57034a00d43f187bb0ee2019c36d883101c2088c6b88d9d056e023c0da80ce83cf10540b085830b02109c20d8ee91da206943f1878507e6139c6cf8ee483b3070c77241d78b0a15fc10341a58b0215fc12484190ba105ee2c1857f098a0f320adc24d0bd9055e2808ed10092047c0a8840d2fd5055607580e91daa3a2c12688ac82a3160c2c084e70a023b4420683f2823f047c71981591d51047e754815d02aa053c76c8dc31bd6271477240d58d3a249a058c289034a0354058817b224e011408f8df31e0e3b347c780d901fe03c48e5803120f6056c80a8151082a055c27397ed048a475a0abc289023e15cc0ab415b9e0e03c4a3e887d202d047e0bd828902b6595c67f811f0ae5056e06a90a70162056c0d9417b81620a240d2829e8163035414481a50366469c0ec81d703ce573c8538da114220bf401996571bbe40a41bd8043023e21c41728145028e05ec2b6846700fe01e4013802123de0a5c05884c50822501c8e58ed7298d079e0d98289234e07640d283f7224e595c7c78da10062063c8f091f7207a0a3413d84052fd221f4414841503cd0a361208321236d09ee022918a81ab0a240d9827b051a3684ae7837f247a0a240d2828d036609ec6d095cf07ee0dfc7d1925f0896410c1a98fff074a00c489e8045058a05bc0a78433242e090416494112046275414480d507ed0b2614483f7285e1fec16882c888970394073922d24b6126ca92845f091510ce0d983211b410e960d9831d1b410dfe0cd81811ef50d4e0c481831f450b160d9827b051a368403c82892b9e0fdc0798157034a0b142b942c99eea30aa162c69d10822c3418e83ac851b09ec14481a5051a0a7e0b088e2851b51f414481b3051a03c478381f11c720524bf48e51053e01141648f611f9a3f8c0198187082a20f41d28fc1048a03b41629316859301140188189030a039c41e910521d20e9420a90dd29d60914162c1312fd90a7e84a81851ef50a3614481b3051a06241d48f4a851b3cbc7bd427b851206cc0b7965704f60a34ac5947d01ee213c0b08cff023e0a7c95c8f4b195a30ac0c3813121290a7e1d4828d8512595c13d81b306f60fdc17e811f0ec605140a38ddf00f200849e8832684f7573c6f983f6834b1ab4355827a82db562ca3e81612fea564a0adcf8f032256f20abd5cf101a3c1c0788cfe823f0a2427381b302b60fdc27e850b02f60b1408f828d02ae067c0eb81a51b1e3fd4816818d081640cc622852d0f721d7c0b68b0d06360b4c706901e82db2c2c2b384c508ce40aa0abc3f709fa05ec28584e71fee055c0b68b0b098a33f416485672b361ec423386eb24ce46a482297f324c905b67fb82b707ee13f40bd85070a1a139c260888f2eea018cb6787b90f62158c3af86eb0d024fa41698e0d02da39fc1d6416d853e0c6c72d919d085e40e208fc1b302b60b1414483f709fa05ec2738a1106a63fdc82191a702ae14b40b687b30df20dfc260811e86ff2c2c2b384c508ce495a1a9c28903660d4c0bf819d1ff90d4e0d9828903ae07640ad82fd1bbe284416283f709fa05ec28584e7214e40a48f880330086102cbf683531c2a2c3418d91d7048246da1a9cb0b0ace131423391ee85fb15540c1818d214d0a36146828885a721a40cf81a520490b260318c090a5a1304208840b0ace566c2339354858b056c0d982a11b420e9c00a803c851b0a341c4838518290a365e4838b18e9056e1d4947d2b160a241468b0b058a405c2b08567096e15340ad80f7109e227423392b90fd64054164803d33364c820adc289202e158425b85670d3a51f4ac581b302b607c471c87eb059220f401e95bf06ba647c1ad8973316251643c542c98d3a21b460783250656082cc038ca7062a22244c085e082b70a2480b8561096e159c585869d28fa562c0d9807901fe03f45ea82c908ca0b4c4368c0f02b6278479a803d0b9a09641a9828285a70a2441e803d06ba52146c68c07182a0e245e442c9836611c42e9862f181e00f441e42c5851a0a240d988e702c203dc16299e51e9e2f6c0d58f95032242b2162c5610d56238a146d775051a058483988e2851b14cc34e8fc3194e60d47aa427b9b32385212dc78b257506ce51e81b306722a94553863704b6294470c8a0f04f66464550427b954a2a9c12d894914a106ce55382b704f60a3454681b314790a3612d8a51154e0a344048a3c851b09ec12d8a51154e2a9430d85b3181e0d8c1308d99023629cc51e8a63108e169c800882105da649c2dd427b84b62944552861b154e16cc6078363070218dc1448c51147a) (ReplayFast.packedGroup 6 0x35246ce410981c6019476a80011bd601846e18107006e04242038ed1045236741e184ce82ab01940cb8ed482130a340008deb008a047c7c285eb1d15019e2b38ede80cb160c2bf8003081e0f2c7318edf088613042b340619d520184774824900ca38cc2bf85830006104c1e684c10796110c0b38037000237ac0228d590b0a04a447a8e0f020a019c76a84470e6235c436397b1011a3672033c42910fd01962bf8583000601847748413079a13041e5844320c235c422397a51da901862bf8583000601841e684c11ab21a9447a406182ce16142bf8065081e101c76a8ed1002e38cc06e80ff0e6e5ebc39682071cad005e0008deb0266005c68b8d9c802f059c4258e8b085a00046f580171af23aa447e8e6e802f16142c080fb1ae2005c73782bd073e088a00bd65f00565f62001c037000237ac3c087790e6a1cf43758723000638cc00b840500ca0184208840f0826101c76c8ed51dd23b440338e8b0212370c07480f501f636746b881a111a20adc15e879d1cdd04260008deb008a16142c1810703f21b140cc81a1010e5f9c6ce40e9800237ac2c2858102ce35e475482251cdd019e00b84131dd2103cb788ed4802f000c71987790e0600046f580e91db2055c00b8dc302ce019c0aa8e6f1c1e2f4c7544067806e1dd40008deb008a047c0338121000237ac022811f0eea00dc033823501d23b6400b8dc302ce1cd44568ed5021236746cd842d1dd236ec1218e6f1cae0b44b3e410981d23b6400b8dc302ce000c719877d0dc61de43c2803702b63b4408480f91ae21524707415b8b06160423c83f0802f000c71987750e0200046f5828d002d055e0008deb0267066c70740e98ef200dc3ba80031c6603a4707412389ce21ea074c703000237ac022811f0b0a160c118819b0216139c27586c51dca3b44043808d011636746b880ef2cae034c0e38ec7164a39bc16893d71d163ba4074824700cd000e01b80031c1d04861648e8a82131dd43c080011bd6011408f85810afe107c4d1823500ce03840768d9d1d164a441008ee881bb00046f585810822103c20984071db23b547748ed102d203fc5c997af019f39bc75482371cad010eb2b8d9c80071de438180011bd6011408f85850b06042c362808d011636746b89657033206ec0998ec7065e3aa2000cee5000605840008ecb0b0206e432c95cf2c3a21c47688dc309ce3b6420586190f0e05ea001c0011d9600dc2c285831c66000c0cc80cf1b863b940e18d9d1c1e010c06e808d021205fc3629198819f000c0cc8e3300023b2c2c096e509ce3b9427e81c3038a142c76c8d9d1d8e383c768841101ba023430c87770dde3d4c4d79797056e3a2c1518e6e800738ccae78dc300023b2c0918ed9082213140bd87750e0259e4707400180023b5400180cf024238cc2ba8ed9024721c4772412180060472067c003019e0476ac980210052573c46340cf8006573c6e18e0f033e38ca001c0031db206640918e8b00023b54076811f1c1e3b940dc81c3038a38cc6ce8ec70aea132c4d740c189ce5552001ce0f019e00cc0608e33084a058c0cc81231d16000476a80ed023e05fc08e8003011a022c6ce8d711ec608d4a4c840910b23b4208ec0c11c6607640bf81231d16047c0908ee5038a3b1a060c1b91dc900060918e8b084600047198979046a383c08e8199036e06d47638d9d057e037c04680c10dde1cbc39c81a51cde092c0a8c1d71cad0476211958b12f100060008ed902c635640a8824d02463a2c07480011db216042818edf08b21a9c5ce8ee92062555c3238156819f3ae46e140a9b0423b7a000c42302463a2c08f815b1c66033c0e080012b9e370c1468ea904f609140748049081602a4a4b8cd909ce1bf428f8147020a0472054c5830b02102c05441c1806600c46e18d7102be03ec042400180023ba420c81231d16091c0ad8e33058209ea000c15b1c66048c7458d59053e000473781c11da20b1416082c9848a3aa2162cd590b0200cc01a86471b86395c2db84d2858301240cc80e9023e160c2c094970d921c9c3c283f309ce5b946e181f9851a3c420e0c3b52d425a8c0e04001847200020e0d7d90b7207e4c258614834b16142c081c0819f048c745815b1c6601ec03f8235019e06947748b931cde000414fc40b04f73b44126c3b52cda3b920e0c22305760af476381c11b39069611a85850afe10640008e6f04963aa472b81a50fca1cb41034001833203a408f800103b307646ce4001808e16142c082bd04461b6c39c86c90dde000406040cf80fe01ec0918e8b027e033c0a2415b8846048c745816112f203fc0ad961d2b26033eae781131d5200842c0857f049a3ba41298b931cae39bc39582b7057a033c6ce424d8042139c6ac85830b0210640d287e30f0a0fcc4668ed082b7383c11a816102463a2c2c28581036e06d47638d9d01be0afc21786ef0e721e241118e6f17ba3aa40d28ee882a321140a1412382463b7c22c8e0882473b540a88e3301d6048c76c84150aea056c273824d04f6370c146c17f1c1d09ee08f95cf2e8606642608e270a4d09367198ed51db215d420a80eb1db238cc08f87b50a59067e0bf81b282b705447198ed502463b642ba80eb023e16142c196e51b8600cc0cf8d9d008609340828e0f02fe02340ce815a849b05447198ed502463b642ba8077028d))) (q (ReplayFast.packedGroup 6 0x28c1ce91f681470cbc8978d7b2419005e00781bd002d018e0a781390e161d7c9ee833d2eaa474403181012389003e04d8ac30022026cae7912f1f2a46c493183212372477405180dd114a0a1400791f705b6337206ec2d1285d028e008809b24c6477419091b91f2a3884ae791c501ba482c37a81f3225e0ccc12091b101c60534022933f2412028c204840f240a480427f955481bb44bc8e2833304823e548d880e3029a011406e92092a4a0adc4ef40dd83e6090420a80a38442232415b942f23a1018e12083212371005e90680118022005c7cf4049a926018a00bc3a3002300441d4809b0022037418e83212e8613046c080a301ce61ec01a80171e5603a40ae96e509ce142493983a70092102c7d5960a802f5d0c00b96e481d3060406e809b2b9e070c7f840a3814661ea06ec0110752037479983a7114a001cc3d40a384820c8407340118136498c00880e90146040616882a281d3026c074801102020eac051cfc90152028c0c4929f264d03be07792cc82030ea407440ef99aa4604199930e81d303a4c3d80ef065a3cca077c0ef01d2026c931832101ce61ec120831d1b02040406e97430212005c795815d067a1d5c3ac86db0e5a2374b1c83a7114a0a145a24109adca026a080c19902165eea077c09b24c661ec19080e70482573c87580dd0182026c7f281811586497a074d05f2449039e90d81811f6903767c081812289036e1978adc815302a47c040cf885a35e2060c10b1e0502d697e8007263502a60c4917881370b7404d83a917b6404c0c48f68813742b47ca8119013606445ed83a905b9028e7c08fc71f2a3f940038fd2811b0914481408baf625e2c3178451059e5cb2044c3bb3175019e18a832280cb05744814061a7d25a5c26e40439bf63afc6d68ea111fa3a0201dce990aea3a7200bc5030ff9000e129859f303a5962000cedf008600040ab8e3301fe000c76584232cf500060008deb002e370c08380651db2054401d87050b0616140008deb002e370c0838061008a1b1c0018ecb0086108c9f48d7101123b7c6ce84592cdd019602180651b3a000c7658b1d08b23b7a032c5830b0a00046f580171b86041c030804500ca35c404486c70e0a1bb436280671da2047c046808b0fe25d5c46883e9056e1c5410e8e6f2cfa395c1208ea88117022c021408d800237ac00b8dc3020e018402280651ae2022406d80430246022e0ab910f1c65019e0018ecb0152010a032c00300ce3b2a00bc0031d96010c21185850afe01940b384d9011a005c6b8845d01f6022c1f280851cae02d413c8bc5040a59ac0744017802e000c765806509b2010c6ac80a31dd21034768967f11e9028e3538064802f0234032806100063b2c0218423000237ac022811f0b06160405187850db6030474580e50daa1dc40678ee901d203fc71980171da20fcc27389c6819f02342c0857f0ba10306032816700063b2c0218423000237ac2c08101115a3fe412880ce814702340328061000237ac022811f0b0215fc3f186c901c603947198e8b01461744774408d80ca059c0218235115a0482032c04300063b2c0008deb1db205440328edf30365db4768802908160374b56877b1c661c341188e0e80c3000c76580331b8601840018ecb008600cc6e180351cae00c46b8808b08ba160432384230b820f92045c0fb0846059c26c88ff0109010e0018ecb1ab216040218ed9011600cc3238dc309b21a6c47a408b81ce38cc76a80011bd6383c085819b0116367404680c08117383c0848087011635c4077800302663b2a084c0e71c6600046f5819b0216000c7658045023e16142c186c70e4604246b880ef011e04cebe78ede821306049fb40e780063b2c0218ed9084a3b540008deb008a047c2c2858302d2383c08581091ae200c4073808b0d8e1b1437b86df026a36740788085046a04cc3698dc308125f5cb388f011da104d60008deb0216069c06041338b0616140008deb1c1e042c0848d710062011404586c70e6e3b5407380031d96010c76c8425023e01ec11a86d301d2105c774410980063b2c0218ed900cf3b7c26a84670acd010e0218e3300ce383c0008deb03520e8c7634067808638cc0018ecb000237ac022811f0b0a160c0338dc31dbe136c5a096ad1c1e35c4082803101161b1c38281510269030607080031d9600046f58045023e16142c186c702461c1423c813501823b42033c0031d9600046f5810900cd048e2c285832a6d019e0008deb020e00cc0018ecb008a16142c187f10e0a1b1c0438edf2fa235c40458e0e80873b5420a80eb0aea019c6e181551ae2010c09180011bd61fc4099870c808700046f581990342010a0aac18b02aa05440994155823e1ca40ab81e48267047c3c7852c80cf00046f5813300cd05460018ecb000237ac084c4e709d6079a033c0671da903762c1858109d60fca033c57501d610540328d330a3a000c76580011bd6139c2758ed1283e1704287406580063b2c030c4db1dbd000e00180611db2160c2bf84110796110c1e684c100cd018600185830afe019476a842900c238cc06e83cb08865e8a06ec0651daa10a40308e3302d203fc04282350826101c06e8ee91da21cdcbd7872d02a101860ab8ea91dbe160c2bf800302aa35c408484430796101c76880651daa01846e180011bd6041ccfa87230786) (q (ReplayFast.packedGroup 6 0x1a405341eb8d5224140db8b9117ba334423740c58d3a14cc4a7809f920a1aa200bc1b5002e158c2b385691ac5005e34e83a3058a249c1d484e7036a0eac0cc82fd002e15a424d82c9183635741be81eb1572319200bc2fd0d3a0e8c49383a909ce06d41d581ef0332358c4558017064a0cac341987d018a23ec0738e0502024b94982809f22f10bf61d184e7036a0eac0cc930f23024bac0a7824506861d5c38186f123ed0b161d184e7036a0eac0cc82070ac6126c16282c9a68e463c97a809f26250b166b781b28563298408d8a9c83733f5c7bc8fcb013e3efa0dbc2e11e72039c03a8491050607ac5e3401787460eac2b080170e1106d616281b5036e0eac16482b103720ea41708c9b04e60a0c19c8199040e09cc17e837d181a05d48e3832d23bd0bf65e38175206a471c8e991eb04720bf2198c6053261014e029855a85fb037c5c483650e92113a158c1b5036e0eac16483a9056206e464d932905c2067c173c36905050b962fd8f8d088200b2164c3a9058a0b2478a88b885930b141d481b905925d0c192832b0d060312164c2c5027a06e40f681ef05c90316125967d279623c4062993a85630ea40db81b503720eac15882c905ce5b9438742e7a87a12dc3098607112a0b9cb3e88b885930ac41d481b7036a06e41d581ed03de0664162813d0d3a0b2415b82e50ac25d0c83f91f7261e441c975932701be3c9c7a942e58d3a1b6413182df849e248a164d67d1bc20cac1319742858b0ea40f682c1801a289a158c1b7036a06e41d582e1033e0ce214fd1f71fca0624993428d98f20a1663d8637147e0a14577861b0baa30b4356831105621a246298b0d18ba0a7c6378821104e076c36586cd0c1a58a42bc8bab06de60446518c6700b2147461e8125041651fc2ae8766850b0a344078285147d0a3651f828d2712663c1bb8c6f0d3a186c4938c2d156a205c40c86cd188e1224ca3851d12bd0ac6a0c880f2712530c5e5959919362bba14fd90718b90a3662e990710421b2c142c61b156a58a46168d2700b109ee2cc88a084e71b0c82e82bb20d109ae309827504e6230a0b3c16700bd098608d8a6a849b4ea41ab42438c3610dc31c908d09122fdccc3847d08f615dc2bd824701be10344964241a74e656c3e7423f8d1255cc3489529044a2084b1086cb031a57da118c36b06b108a640a8823272108963d287a7271220549c8409f848a027a111d65705c1029e18880a68443465c96983332635063e34d93ca80130b0c3728e29031e3f447e28f7f1e9a00247dd421d8d46230208fc463023d081e34e8880840b17c4cfc406d80da4982100ca330236290a0fcc66d0759005e00b8ef883cf079c50b41f3aa5e0f6c315948326be11d20f3ca15026a186ca298a06826b4e0409a41d9a966522a09aca0d153a187c5388a9f0366076454c997315361a6c0f3836306ce293cc088ca310da04d4b5799c31781079e34386392b9a1a4c51d41d9aa8654bc54d85c7105d06ee2ae81bb153e06ec0ec86ad142e2914a61836f3022328c0f38339145e25fc3f0869b0d9e2acc55883b70fcd079e0dd81d9068a35043568b0d29860dbcc088ca3067228bc4bf869b05bd07967c5922e83b307640dd9a29142e29ec313825d086e2acc31c96270b0e2d6a0ecca59037706ec0f281d91482280a0ecc1e503b2281ccf98a1483b307940ec86930c4e514c0f395432a5e171c1818a7728d2385c1b1881283cf07640f2862703ce514c53a41e78d265614407938906061aea0f2c1d90d2606ec2ae8a4f141a1574cac86bb104a20843e386cb2986561419c8a992a5e176c54e41d98aba28ec50086271cb1070e34e886c83770d140dd81c303ae0d9c49041d786fa0c3c3498544838706ec51a41c18d22178a0ddc55d037628ec1a281011f6d06ee32183450aba3864a518a0d10423edc36589872a8654bc50a80a50b8e186c41781b2834f0d043179577034e09ac13381251219069e3179577055a0ac410880ad015e0d3444841a5887623ac29e9538834300f4058419fa59e4bb415e9080832f0c3c1308641043e53c43ec87550fc2069ccb54191897a0efa0c5c331047a317c631410181de0402060c1a9018105ee0cd89d682b7335c7c9415985fa377a0abd38b13fd05560cc8aec82a3066c5e9414d84962d4a09cc5351b4504d61ff886c826710e447b412388161e5a090c6110d09003633e800c818b01f4062411f81f64a8a084c53b0a7a0212080ca3106ce2802077c36906d62d9a074d67d054d039e66a80ee81c70d6c18c959281bb1aac384870e816b08fc5768bb306d22b8a051c36b00b1018e0078e2100c62fd46d680631c92067435586110c0a1ab41ce83a71df20b9c75082bf159e05d456b40638d5a36b4308860507460eac1d48ef91d420b9c77181ab057e0d2456740179c42005c750400f801e5e2c1ba80118022003c03180a326a2003c0088063014602d490640a3837a028a05ac00f0022018c06e80a3037a465c1d580b48147028cbc540ddaf165e3c051cfe12e59026e42a8013313612ea031d657001d005e6fd80071d7d004600799352cad003e00880172362026c007926323ba056419091b904820c747ca80e303323884051833d0eba1d6c39281e9073a47dc90681c3225e018cb42852124160ffc5f586952402104c90740a3802e498c008809b23ba) (ReplayFast.packedGroup 6 0x3fc4ad8c83021a0dac5be8c8f1912186c6489973314a20ba0a7d919178a1264141410d991e32443498dd881ff324407f8a47191e51bc4108dd506d604345be99191915043634384a481ff32441418387191e291c64896d310421b2c3e7836b16fa18f4ac28c8a81fb5b9419282c102c662c2060c31730be0d741ad860904ea0c6434f4011818200440f785728183004407b80ff1a22135c35380fd07524c6c9bb936f267648347f892fd0ca21b82008cf07002206cc1d583a3221e043435686ab000a3064060410d8bde135c008910f1e0e06d41d583a3138e1a8c3538293125205ac9a3934323024bac987929326a603b4022814f0ca20432060c1bd0662124477c40118746010ca8f80108087135c0218c1880230ea44e383ab0022030418f826d334a183c10e426d88de4f3421e846d0bfa0872060c16507520eac00889c708de4ae48528f07036a01dc28e81d500ce4de4b5680ad0a76021411a86a701823f64d1480ef0d26565ca4540c1a7164c9c8bc9305018247a20fac56b03a500461d18e390022010c26b800f0752271c008804307fe135c2ac843f2f660494303826d088200b444a81b503325e9445c81f5021f3c6c073807517c9010e35585ee80230ea40da81990852158cb568de30022043c216841f0646053402185ee88530ea426b80110ad610a2217c6a310d910a60da81d287f31a346c187d127121fa41fc87a30f9d0fe65dc896d1a2a32043898c1e84ff67b413f41ad87f239aa0d4d585283234d200bd07b17aa194400b81ad206e06a42d241ad835a06ac899401797aa41ec3288ad9002d109618983bb0ac5099e2b08563096a12cc31782670c29108e2b096cf0ac5106e4fb91ea84e309c404c44198aa222520cdcfad1f06066c7cb441795aa2b4c570888515bd103657d89011609102e85d90fb0aea43e2204c41708323c3a036c37b0332595c40695cf05420eb407994a71eda0084126813f29b602040d096ef00d9101eb2b8eed22310fce84c8187225d059e0b2816687db18fc9e643e999961eb4ad643e595920dcc5a443cda09a224c81995cf11c90b36007889280930574122804884372dcc0dccb7b03722d9c10d8ab71016280210dc21b0372040210dcb7b16d60b34407938904362de20dcc38b16de0f345b88b7b03722adc2b4851908d22dac1bb836328f21d1c16641b996d606e45bc43cd96f22deccf98b6a87172dec1c58b7122122daa1c5c4e714022dec5b78b6b2a5208fc412882116da1e7c36584b1059a5614077805910da270ca618c9b16d22d44ad78ab6859b589c3e78b788437186ca298b712a5252a45b7888d16ed06e65bd81b916a2086c42394c316cd086e24483cd104d06e624486390c3602fc5a19599071617d441286230e8a1e7c2e382cd08fe086c2d683e703722dda1e6c6cd297a28021e5ca5b023629e2147cd0923c901c634c87aa806b01c45024031806a00c4147883680ab0154861409b8056008c04d43c3a9d217841089828874b67a45de439f8a9e22521bfc163125d0d5e254868b09390d56242864307d906be3b5813102de076c0d74353b17a189467b83418aba069219ec4890c450cce1be9847273a51d2194d389284e19ba17ec02700420aa2169c61b0d5e206436688170f8e12245fb996d32fe15ec12384190a466542121d4f904850b2601684bb1e8500be35986b50cbe19842f4802f06a90b1621580ff01090ab66038fb084e71884555419f84e6067a13fc07501ce2f0a13ec86119fe26e481a419d90d20b4c8eb819d20d9095ea618100842b0a6c128887883d70a6c8c441b98d36170a0dbc4d707fe138c60c40c58ac606ec2b040b3816648da053c38907063082038c1e7141101a61d181a080ab0a842308d4c802f47ec8f986512395002e0da800b1ac6005c77e82fc802f01540f788fb036a002c6b180170d3a0ea41d581ed00d2092c038862f055a18440f5407180160e8c0da84f900aa14dc3538d63002e1a741d481ed00e23004292856120ce07aa038c1b50016358c1d480292d5a0caa034c69d07460ea419481ef00aa23ec1d581b507520e8c0058d630d4e095cb4681ff002e084410a84f900e212440349871139e60ea038c00b074607bc0da805511f61a9c1d58257042213e410a8d63002e4a1c2c9847280d323541b5962916ae205c14686b90e82661403885c917990156005869d036a07b40f7851517822414289400b802e110c34e83a30752139c0da83ab03da07bc0cc8569037a01a42b084c10a663f0c35493d512461084bd785c7120a08d412785df07fa4ffc170802500560ebc49280550922002c13c836b0c4e58a4be4800103722d5c60380a7101e09fc35c8bc70fda2f0a02ac2e11a063fbc73b80550f060b9c19c405582ba0d0c3ac87610e6a1e3c02a852b082a4d02005c2e10922002c05388bf06d2344c30d865512b64f3c3fc868728522b12053c2e116ae325c7148d6d2dda4b52005c2e1014e0afc06f828305ee0da43a4800b16ae2e2494540a785c2029c141836916ae325c69f8d6d2dda41aa053c2bb04fa414c8039057082a0cbcb764069802e0e8c1d481ef014e443c062806906b903160cc83ab036a0e8c05381ef11f615a40f680c5037a1a741d481b704960c8c33e81eb90820caa053c1bd0ad2005c34e83a3075206d41d581ed03de0664354945903d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc3ff87930d961b3412042f1915e22cc84687bf0b8e2f145658b5505ea1f6a169c4890982641c17d882510422c3c3e386cb211a0d642e39629178a2aea130c09d05120b0424486871352186c1699529167e2d2c130952f0fee286a169c61b104a20843e38261211a289459d409d858202745848a1d167d0276160855309360a242448f290aa618e430d9419143a65fc40b88b3115e2c4c29185210f2a1e7c3e382d3293e4e9cc5787bf14be02741f042c1963e0b04a0c880f27122c84a378ae485832c7c16086ad0d122c541888b0d162e1a1c58d8373157a0d641b5890116410b0657b8ae516420a4e30b8358850b39a42a1902684e71b04a62942d077909b68bd9307065e4ca206ec0dd2f560e7c7c64261a89a1b2ca3994dc848705d4cd0802fa81e00ba018c0311279082e84b9282840343dc8f1817f2495026e04d80a51565026e1ac81a501360804105821b04ba0d641c18af30c3618dca06420b86b2026c080820183660694018893d0d3a1a4cafe81d7104a20840ab87c70d960d9c0cbc61b2d8e07dc01a409b81365b540d28a4306fa10f4555827320b5046e3e3848c8137026cc8c861b006224f40d980a5034a0d6427b88270d9a208436588250f8e1134333409b86ea026c33e83250646573c105811a81370dd41cc81a5006224f4052835909ee20943e3869d0136046c08e873f075a1aa417685c70c360e4208dc399067200c40d980a5034a0d6427b88270d9a2084365848706ea04541d681d52b16586c2bc857b04562f543c1900f02ba03b424484930c9e0bc442896c72c1504561d5907c814b00c449e81a5148a0c3c08a83390922090c08d820706b2029416085c7155a065c31e8ab082370694522830f022a124412183390c76186c54f826d155a2f1431e85c71562227c21b8a7a822b0694522830f006224f40d988871106046c55882610f3e1f1c1008a1734760d3cb13816b101e206459894810d9a0452100d919155a1724149411b8402046c130c8172b0a1f3c5569919345108060d28a45061e05ac1008243869e285a100c315062619f4324893104c1046e018893d03662cc408d8375272a09b4556411b953e1f1c3cf88871106285cd1d9627101e090c40c40a5858262fa018c0a5156606cc0188a7b02360be45358a89040254bc1608aac84032acc53d85c7211a1fe43fb94290d96207c18b8ab10c7a2ab2063c57f06ad02960528031018e290c1008885146d080652193ad050a1a1c50e40c78402029601881a506fa031c181860b08960294534843d153a2aac343952c814b0694018837506fa1a4431b942b104a208c41087c70d960f4c0529585153102962568435014a2992225ca19321618dc3448529086a0ef2181c0c7034a00c41ba837d0d220c0c50c86372856186c41287c707960df418c990a860700c40d2837d0d224eb4181827320b22aaa181c1a50d220df4063942b10421b2cac28302888f18bcabb859700590c0e01893ad1532442453a4247805a049446340c7834a00c41ba837d0d22031c12386372856186c41287c707964e0418143cb842e28a41e8894686071a4418c855e848f06941be86910d7e208436584470061031e0d2837d0d2200c4063863d0d3606cc35f88210d96091c9b38aaa848f0df434886bf10421b2c41287c703ee561453241f78c6e2b6c24785c70de62172063c0c70672519441086cb034a0df418183cb02361e4453340c7848e1aac018837505fe031c191982905565a2419588b906261f0cc9f8b9109ae07da063c031034a646417f837506fa4f2c063839506b257f40988825104620843e387530f5e1b2cad881b30c161a44af295850cbe29945548aab09e616b456d437182ba3a6a123c1a506fa0c3c01882470672646418c83710896642c543444b861e1a4425488f286e30c64348837115050c6634386891505091e018837528ca182c41086cb0ace5b1cac28e4f03ed02962bf8687093900c60d280a5048e0c6455988870c4e09741b3953d102e1d0401881b3148a17941698a7a86330d9ca9e880f271255d4c838a42848f02940d2824706ce1a1c2314247834a02941b38689048e0ccc4808a42848f2a24559831904c102960d98a15107220dc50b88850c6e186cc838691006a20944118821091e1e543e387530d962eac50e890110ba2194329844b11f2198428e85230a42091c2e0875132a2086c3f780a488c72ab4199828c88bb1a2411284c888a31974ada42738c3609ca225c0590dba00d20d2c1b314b202f652b811b01fe292405e8a4f33e6295a05eca49017a1aac2ae84b1034a294c52b997312b61a6c6a08672817b02f4225444db28e321ccb6444b97da292a181ca571566112c50a83030185112e5218ab3088f10f4ac28aaa887b646431e8bc5067212645574433a16a155a214cc690435006e30d801a883f51343659422876b0c541898855076a22ea204c36906b1048e3bf840902464db21a3d2f322ca13ac97c431983662acc30d83190d5e205c3e38ab32a5e171c0d9908d14f50c66a9785c70cbe0d0454f8a7b29ba5cf48464115822a2a7a18bc93315650b060d98ab30d0e29ec14985c70b922ac434d86a90a3a65fa149c1b315661a1c1a38a7a84db06cc4438883153e561440b880f10321e7c3e38243a9021b3408ac24314f503fe07f8c20821b0c5408a40ff948e) (ReplayFast.packedGroup 6 0xdbc415886c8277099425783db275604ec34e897f2ee904ee9d683db0c56055c6f793ab279603be27393ab2a5e094c1ed84c10a665dd44888127064202147568ecf1dba39cc06c803702ba1044023866481c307748c540db8c1256e43548421078502d69c08683074e036c189813b088619dc18683a107564e8c44080b500ee094418f85f302b20a8402a8c5733f203e4a0b846708d65e2c48895db0bae516c04283ed0d4e062c0a482af01c24e2c0779a29291612241be882312b63254c448c9281c3102c1478d4b188a0804262817f01c2240c11d921e81b70eac06d802d028e00c40d284af035606ec0f381b30a6613741ea96ef06ce464a0d5c147034a00c401680db07420eac0d98533040e329c2b18de72452464c1a4815734762bc4158414781b6099406d83a1122a051c259842e828f04ec01683ab018a017a016cd2701b60c1c18481090062329c34e8207095e0bfc1d0849103660eacb7892290ac6051c0998fc31776601c09e84c30059051e09c892282770e8428c83a1323e0eac09d40db87420eac06d8561040e00c4c8f813b9a4e0d74bb9826f039211140a140db81b600c4ace83a1323e04a4c2f8d270889036e0d9813b028e0e8434e819901b6020434e83a10756249c0d296ef232648a424882ff04ae0df4d1d40dbae8621040948dfb1df23afc08280da8277051c09d83a1075631dc653884b2451051e1d083ab0a7214dc04582511b364d2a090cbef0952117205ac83f06565d0c191867d117223d40338129010201fc03c8149011615842b3812110de15cc191832b2e86019c094867d117223d404585670ac221bc41f808100fe01e40a48121028e5bbc34188950742145c0d098b102d611c43c5862f27ce02d41858fa1028105ae28785c127fd051e04086830cfa05e423584670b5215ccc588f670fd5048619188b90d06225433e83a107560724440803100ee5bbcbb998b1016a05e416a972c816b0c8c189876f0cfa0eac41d8d392db63dd419f830b02021d5c1678d310db64f9c2ba85ab2276485411b921e81170cac033812901020c8c33e88b911ea5d0c1d0883f0756022c931816b03665bbc914408b87560e84875808b03920d6414496ef07420eac8c992290b1a0bfc05a408b8cfa003c045816b245206ca06fc1bd2c3502a6a3e958b075202a40b0974303e2213c07883a302424d44419908b241a06ac1ac40a987460ea409081470752048400788b701be0a7c7e4810b015244ba085c0db020a042c08396ad2159037e00788b7075637cc7ae81872676003c1f9836b04c240cc85691d101be0afc79b42618216036a0c3d327220e061c8fb414799e20d62090c05d0d0619ec33a87090649025e02e81990ac212fc2c9839d028e2032035d657083601ac1504095873a2032035d5cf06c62b0c130806b101a025c04a95c50b19025e406836301e63db42c682ff285d01ae1d0826106c609fc0354095acae453488c90b50e0e18bc04b406b84c22b0cb2b836300d642d48a6809480d72b0cb2b836304c201ac04acc0f0b1a076c764406bacae453488c84c30e0e3cd43178121012a01ac154856084ff595c23483110ac2158c1af84db0c020b643c5426195860d8cb2b92628497393471281811b090906474824112260e0449d424191d20e1c1bc8968844f54a462541d3868215aa0b4cbb9169e52a441086cb083e53ecafb8b3d16922cac1a096091621053657a890115d103de28e8ba281bb014c07b803080a7014c06e814d037a004435186a7075215ac20c832527021a0c5af8de307ae542c0d1414d81ba06d400881ef0746014c0b481d3029a090406683a9064a231c34184392a1614fc0428133044e4482120c3a330225cb46cb8fe70ac2042470288d506d60ea45f8414d80220532104c10f050505361d4870e821f2f1c5e78bd102ea2bc2067c39b037e1c3a029c05301ba07bcbc381b5033200441d583a3019e08240848567029a043a104c0dd002208245af808300a607bcbc381b5075609042668563049606f408682e4849703740da81d30756004406e8077036a07bcbc3805301062d7c10482410ac61aac26a84cd1c0a587cc0881690a3a07542a6810d04960264461802d22422414484869b2d0609842fc8633123e5b842bc87cb0f921b2c9c482d328761aec32d81a884970eac00880dd036a07bcbc3805301062d7c10482410ac61aac2668e0502d203740f7860912120374b0f805303de5e1c008981100ee14740ea8261049615e43e4938904fe0b4e60d9a2919e509fe4f19284849707541b183f9123d09066ff800f04fe15ac258810d1195014e06e81ef036a00441d58395019e0b840de97b1019a05340848209069a04340298240829b159c00740cf82d2033c130814d0496268a130c3a9065503762b980dc8483158c6cb421395c2151c56a40dd81ba03de008981081bb588c0b481f101ee03c4a8d801107560e8c06e8d97072e3d447f384d50ac60afc109824081bb0ea435180dc8483055456640e5a01a454415e9160813b1f3cac2962906d22d2c5658373160d016e1608639051215cc244809d1136226459b861b28a62cbc2a980d709360d54794848d0f2a1e7c3e398af00b64c549d384490c5242343df8aff2736057407284130ea1027616082890912027413085530936186c343931505a62c4c5a5835905e2)) (q (ReplayFast.packedGroup 6 0xae460b4153818e21b434d94c301d201340a381311772328cb3e810703326044c2e836f0293087c8ae95ff0941051e07480c7020e01340388147165612c45a78359298621b456f869b070e2d342c588210d9658a4b1983e4828f326c063c147020e01340a48ccd160a57f441086cb00625614b1480c701d62e2a0a4c04d028e3d1c08381491a6e353c5a78031035e225a0a4c04d020e185c0184147820e01340388149028e34646548d290d320c3caba9655066628ac6019919173d051e0a48107006201dc0a3804d01d2075c1a993810d6a205c3ca8cf71a2a126c60d93a7074a0dd435a88190d9a205c3ca9047270e13d40ea851d051d051e0838149196233340a394fb2c12053e6628117191d0526083804d0062055c1b48cb1199a03ac6629585028f203c9c4992e81d7053c31e895a81d3051c59e80e90292349c0b840e981d632dc0a38b3d020e01341c994c306de604465196e501d103ae07583451ebe3512075cd45009a0c3c0838d2b0d3263ec07541479a7a041c695814701d635140cc856f009a0e241b18131053251dc54e83a328e105260a48cb6828f013440793892bfa3512083c107028e01c4132852882930da454e4147820e32dc0268d450c2e2a72083c207009a01c40838d29165657f441086cb026613b4654413380e22a1cac296290c6a3492083c18b009a4e047a3813328ea209c366810701360da45828cbf1aba52f2083cf47026651d44108765020e17a431294b5191d04ce34e8681061a3d1c5a78d4f19ee345466683531566076c1b4816f2b3e5c843b481190f2a373cbba41079e8e5174a3a40c7998a2c0c5a4404d818e31ac579807118aa15a42a98301190231cc5218c3f18620da43129609102e1e5424d8c4b06aa1214cba851d266a4dbc1e0869d0099031e0638c6a81d701c429494fb2c12350c08b8cee81ab2c4408b8b48818f2bcc64d8c3100e2315463980c706ea06e462595890cc63202063cc73193601c462a803118620da463080c7024a049cb7280d51896320434881470c862084a3486cb07165824a7d8877187e23ac14640d598e6326c618836900e231540cc855d187e312c24d848522ea4c048f2817315b9031e64d803118c2031c0388c550aba30fc6398c4b093612146408d4d03aa2eb2063cc9b00e23154018935b00a6430a038c071033204cc34480c701aa12a428f95730d221174112956f0452054caa893af0f5e103c075941b09e20ec4083814927fa08fc0c695f7101e4e2435f94a9066a67041f8414984520ca4402880f08a103560a48071040e052406a80c7030a06a41b48689153a620c52141a98d1232dc61884ab0d26179a0c2c0710726349c493868d2ae205c654e836b1751052603880d5193632c41b48a9281ab031c038868901aa326c658957518c103560a480c701aa402452140d5818e57dc407938901aa05c434994652ae2302a0b8c07118d6090c64d8c3081ab031ca61817101aa31aa0b8c69303ae55c465b4149898201c42b493f881ab031c7db8c4a818f01c40638d27199a2acc06a881531f1035606a8d370952031c1ba80711a4e3334559836900021a2424e8c8081ab01c40638d27199a2acc1b483750d12002c6408cb332aa307a063c0710d122ef40638d3719020354666836704ba23b440793c3271a081ccd48d4481ab031c69b807107260352063c071018e04ee64d8ccc818f2ef45598689026623b440a87a72c42203c9e188170e8209741b384a90c4e1304640830f018e571c9c68d5517720614c8783dc80e301c409d8149058e052409d8133071a05245598149027601c4344836902e2046464085e52b3e2ef43b6837510360cac3588217317905c603883690276064c2be8716829301c409d880b068a026a09dc071169e0a4c57940718d1201c4582813b10421b2cac295d707c904ee0388b4f15e61a4c05fd5e30d7501c6579814900e204cc09d8d451566076caf581710f8a1c7ca618c1f070a06c405f8d1482771a2434983892c6255c4313862117520dcc6a14071829204cc344818b00e257f4349822910421ebc36595ad027501c60998ab31a6e076c038418b896e070a0b4cbf92bf905263448ccd1e8e1a4caf286270c422e2c662814f0c7a2ee20a3c22718c104ee549868933ba2e941b981a882671a240d981331a9e5b5465f8369202104ce0d98baf2c26203c9e18133182604ec6a79399298632fa09dc1b3175e0dac313828910f61a744408d3d05ae342a099c1b3175e584c407938933ce353a08bc13b27564eb40a3814902ba055c08b84d1064225fc0e98ee6822f057409d8149031602249d5952f04a6550cb488133022e0ad477883a9145d04ce09d952f2a865a449d6814903160224bc593d903a60014796913f1b61045e0a4818b01124eac107952f04a60f6c08b84e10266247c08480ab048d045eaa1815d275a5e2c0a38157027628bc1ce81d306f6073c0b44089a756083c1ed808916ea0c5425a87d3022d062ea97842b02ba128c06c8843131604ec2ae8461275a031435383db088613042b58995111610447038c5b120609145c3415da756083ca97825307b618ac0ae964f09ca12d421683bb290611d407d8feb010905769d5820f024a0eec0f941498d4254ba0a3d3ab041e04eca9783db0c561ab4aa19691028e1a94b2683bb04d61854a61864a828f) (q (ReplayFast.packedGroup 6 0x2a42b0929c812f02741e28096813b02742ad84b7122d025e04e8f8d0152016c22d855b096e155c3558031012e01aa04ec1530d56016c1e2815700620274096845b073a01aa04ec15702a6016c14c86030139055e2fd844110aa1aac58693f882a702a4bd5839f0d3a1104be5961d00b60e8c13e414f81e2016c03c81450ae609f2003d2f5268e4c4c8c78007241105363518672828f256c6528c9332e632aa09dc39503f104be8f4932f26624ccc1f79076825b20340e6805a81d7284402d901b0799030612985e0817f0eac02d80dd1c7213f407880bd87461a9c00b409d873a0dea00dc01b005d014648d914c8097016c0258393013a0ddc63a8bb100a2330204ec393072a0ddc31b8c0f00ee027410d8b851b122d7204ec61b0c6e030c1418c2b05de1a4c2de933d1616171c0a4404b80b60e4c1ca83a106ee0e8c1ce804b014a68a405e8ad10c36027205ed2d52456186c05e821b171a31a45b240bd8c361ad440793c3102e1f1c3a081e1017a0a0c4b489650c7626b457f8493231502f612e948d272d012e1c98377009618dc30d80bd04365b4c41288210f8e1b2c5fb9961199600d455a8b7e817b18dc06181a506d61442025c63707260e541bb804b04360bbc061828280970ddcb6988210d961f3c1c9839506ee012a051c2ef06ca0a0a025d6d3104e1b3441086cb104a1f1c349804b0d3a028c05e80c1032d028e30d9629089a2482025d6d310421b2c665861b104a1f1c349803106d21ef4b1486af2b0a2e0c5c086610146012c4ad869b2a8607dc07f404bada6208c3a988250fbe1a4c70b821f0d2e1944025833a813b1f3c40793c3013a10a45b2409d85de0974a108bd080b700bc14480bf013a2cdc02d8b2d05f20b0202dc09d00b503563448ccb0f52588204ec2890c3602fc06a8b2d02920d642e3812d013903561448ccb102e1f1c34482c132fe321c84640bf851202fc017861b01aa332c4428817101e20643e393890d9a672c0a38ae881ab02fc204802f0c3602fc14480d501d605241ac85c7156a04b640b87c7027503ae05f81d715cd035605f802f12020d6430b8ae8817f0a2406a80bf01d600bc1ac8265025a0534574836b143a086c3438373051904b61ac94c304ca084c258886d0d36328cc08868d06de0c44a3f9465104a20843ef86cb2c5204b41b9820f158e091c458869707ce03a2096d465104a1f7c453838732161a1c33088230ea61d143eb8b3304f62d1c70b821f0d2e173c19d83eb09d604b4097825f1ae903ae05f80d505122b8c349802f06b2053c0a485c701d6076458040eb86b22b8c1a080eb01fe1634b04943315b5053e57d840d143a163434380eb160102fe05f8ae301aa0c44573802f110a2cc457440bf817e053ca61815315a6519441086cb2b0a2c9c1b98231157d054ea61868902a600bca95841682a7062c06a414f95f21a24349855f005d02fe3499113101e4e2405f40d5829e054c06a8afd15d6530c56b946510421b2ca7d8b3b06e62b04b148358829f053c1498aea829f053c0a9c40902a600bccf982c082a70d8c57e8aeb0622530cc088ca315ae573cb3e9465005e208430d86cb2d8e14a413283590ade0dacac2822115820ae459d414f84860d620a3c44d058104eecb682c082674a1c11195f4823f303429488851809045e25c81ac821b12d408640e9887e064201bc0373169031e34181d081830d9c3d0407197be41e2026c11f307d00be03880c70182203ca40802f009a2acc3348d14818f031c1b480e8818f031c074c0711565031e063836b00e25b545de40c7999a01c60638071005e0664579804d2bfa2084a1686cb14d2561408b8aaa818f00bc0cc8af30d260e24ae0804c80e300bc0cc8af30d260e2402680712bbd0306a7d9609018d00be0608071005e34a403880e9193632a2074c07101d20da454340e980e2075c62a402f81d212bc34e886d005e051c026813b1556045c0a794530266312c66d837d12b9053e08b860a82770134310813a828f14cc0a38bb90b82053c1b495f90265053e0268fb7048632720a4c533194d051e02694a9104217dca1686cb2b0a053a017c4af0d3a21b4666804d1a2a2acc21b836902ea00bcc21413ba8a629e2099c5890099030602680c1169e03567db82c0818303a409980d5101e03045a740d580e22cacac2953101a903061b1804d29024e24a21813729520d241bb8b4d01822c12099c071165603a40268687169214cc08b85c116222d3c7f98bb881d303a459a813b06b22c140268a1f06d204ca09dc04d01d22cd41ac8b4f2d960704343836b07c904ce01794f681d303a45598d37009a04cc0638a5506d20dac6668d27177904ce02686210d0e05f409d40e9809a01c40748d19152604cc3688243026e52a4658837717721a6c159413386d20dac6588d27174903a602681c101d2041e64d803081d30134b65868706d2326c662815701d630c2063c0711a5233dc08b8d54809b013403880c7028e03a469495fd0e8e04ca074c0c701d2051c258886d0d36041c0268bb9029234dc5498389263e2084b1986cb1a6a58a41b98ba48293031c07484b110da1a6c5dc804d2986328cb3e8107028e0664c08985d06de04c40a98149183d054e0a3804d018e03a4258886d0d362ee41b794c30d1a0c441c489e30d7a20843658153067258a4b1984a116c6) (ReplayFast.packedGroup 6 0x1a4355819900fa029401780010d3619cc18a80b5075a012c1ca8447116a09dc23380c6800300b403985690aba01a403b80a5005e122464d80c5047a02cc0008901189a33ec2538c9e81a30bfc325890a816700b464d84890aba0dac490888901a24f2c05999550c9502ce24a802d0a96157421d86ab04f218bc444861501660eb40e281c70586034414a82a11a7220ec40180710aea194474d86a1012903468d5806706565bdc09440b3816a0a4419140a58aba00b403480730ad201dc017808386c60e7424483a7002a0dd40628901172e0294626861b19f6327cac3868904ba0c3c0bf94b080fb01cc2b4955500ee152c034855d08761aac241807d01060c9419598b104a62fa4b4885d7017639d2041c569005a01dc03e86ab07ce066408c9743010602041fd840100561a6c43686730d525f640178489016a0eb4c2880c506ee0e5405286912856208c06887af0aea33d427781211c52324c0c188de814b035467d408382520294420407d805a10ec24180830102108403e86a90252029634d81e281070d8c35583fb0802009434d886d0ce60c340178489018a24046268c9f19f600a42748d0f0d320d2a03ed55500fa020c488842131621aa4193869b0806009401593d10e220862039c01d00e615749fc407380d215742418077014a01cc07180b3074202d419297430399038e176806900e6066421d802f075a012c17e85fb088d01ce039802e81c300b4ba18f6a80e701a42418077014a01cc1d380b3048a03b41b1807709261224034848300e60c04016855d018a037c4808cfb189a264c64f851f2bee12a43448699061e462c72095b281bf25144cb86171239029601786a7036e00b40348483014a0e741d0820c814b01a43518a2280d300bc052806d005a326c0da806900ee07542ae848907460ea406280d1320e313464f836904d9034641088270d961b34b0782f31925031664a8c430c2e3412052c3a900da01a405280c3837a07bc0f680dd064a1714c5888f10842204448880bd81d2068a052c55d2d5a00b403686ab0e1206fc0de8c9b036a01a403b83ab00ce00bc244869b2796028c1b48c9f192a221464940a385c22d5c1568bc2813711ac048406d80d201ae2b9801c80d3002c035804100d101ae241855d00da0ea425b802d08761aac1d5800b00b6010404d869d0d522cc40178709074601ac18984890656145cbec816b014a055406f8c7d1e962f5405d80a31241029617092872cae11c204dc00b003901b61d4800b023a38e4078805b075602f40174035999e2c2a018c571003900b6017803500da00d402d802d0062530c19c809b20ca57ec41086cb06de0c44356821d014a017cac28451194607fcc08861b2d8e20943e387450e8218ec96c856f1f72150443689532daa0d7c34d82590c021f540618a3714121f9c54240c3826a136c2d1805905162992052c02d008200c204dc035005a00c4522805b152a04c4443888329860ce41b7829906221ab40d983e919460874544967d013628bc43689530d362ac410f8281229e45648af83a3049214840709134813700b4018836f018a00d6083802d81361a7406880a501361a7406881a5040e186c016837d1cbd00b631b809b0d3a03440d2800b040e030c071802d141a53144ae803481c7026c10381b3023618dc0cc861b073a012c071814907a6171c19e8a71026e2084365866681c7038c51d85bd0a51038e31b861b298a09cc51b83cb063258c2068c393124d026e34e809b06220dbc3f9402d86ea00b41d640c580da12842b740a9986a30ea04bc375042e4eb4444871901160f442234095905a48e2044d28d1f364a92043d089209249f2035c3a9023900760628095010e01ac00e80a90112573c04b805b01a20dec071839d0531038e2b08563095e54343fe842308a60ed4138839881a301b404480d0818b01b403580892b9e016c16e9657041501b604a809a803b0254044805b01c6082c062806d0cea02a4044806b2b9e025c211801c81c701ac03680950112573cb2b801d018b1a74018406d812a022404b805b00da038c1268375018a4d42071c08900b60dec068d65700d6573c7b540a980d6021c39f409580d6573cc08408980d602241d483a301c502260358087015205840b6958b28fa213c1d595cf00b6051409f802702265b44117808905c2067c19c81551fcd02261cd8c48810f025c33d8095010e0224054408780b616fc02d8cbd012a1ab404b80f507425494b2b80d1056e0b6c6c2824b010e3a947128e85034a125c11c81770e9629c4321893e812b1ab404b800516723892031c56300c50226a8d8e5d024e138408684de80d701ac04e8097012a0224a8d8e5d024e0c94a0a841d021b11642b14089812a01ac1d5958b013a043404b805b074609f40788ac32cae38e41928677282a10742b183cf0112111c73a4095875201ae04e810d012e016c0968153074202541ce805b08b6595c733812d00d618bc8a6911905b2055a04ac05b08b6053c338867b012a05c40028d490a3600c40ed8e4c812b025402d4171829e025c02d81b316722632035c05b08b6595c0cd841b00d60a1c0f3415788e220d430a41538ac64a720a7c14f1ac602720a7c6ad012e016c0a9814f08b601acb6a80c52539053e0a994850746016c036827d029e67620a9c39d075204b204ec09700b6)))) (q (q (ReplayFast.packedGroup 6 0x30cc5d580d501fe1574612403d8062004403b81d5054e00f4000855d21664154aed857b0f961b2c1b48ccb028d00f624d8041007242ca00dc01703de001c00581b5006205940088035003e1aac350870927025e7c1cf85c7086606f400d895b007242cc6ad401b8062059400b81ef0016004401a8077036a0eac0ea83690036028a01ac035120a093c9e58dd7064500d6354818f2355007e018856109b604942b1807702ca0eac0ea8119007a01449d68447003e00d401f404186d20a9a01fc03f1852309c61982e9051900fe1f3803f28de32e466386870fba327a01fc821104e1b2c366857b0912326201ec035007a0404d14946f104e1b342bd8489006d00f61538c29184e0704619403586d20a9c3e788190e36064c0ba8c59120231b2003c031000e00d421d9381022100d600b81b50016003c0fa4007802e00d424d8006806b005c0058077006200440f781b502ca0eac24a848f01ae00d41db80ff1b6600fc020803d077a147c02a404180a601541a384eb0081015696b933680a745e41a4912e807f148c01f9194807b00f45e091ab1f661372020d33126220d9474d4035891e035c8c092eb269a13ac328851f268a4d4c01a803da9762414be94007836a0eac00340178062573c5618017202e016a00bc03102ca546c56195cf00b6005c01e806920f500f600b8561306a007200bc05b008200c40b2951b158637ccae783ab00c6158c2b384b1007a02c400b907b1e961a842448071006d00f6ae7805b007a029c247907a806300c402a809d28fa0c94195811d0cee1a0c03682170166014cc5880c1017a4d6c270855d20320f7c7e180be814f03fc0538d56817b010419298b10d0619dc44a8313062a047419583ab0d5602f42ac8567088e02fe2b985fa817b016c46281172fb216d42238133052a159c05e405380aa0274059805b023a562c1d580531cba23ec35380f1002d02f60aa99e481670e8c02a406d80aa0e8c04e805b00da01540208c0f006268a408095fd104e1b3431b958b1cea03dc02d8389064a0c4c3418677023a0cac0ea98b10b82167c5c884e101ce159c034962e813b01540188207013a0c9406e832b062662c42e282190bba23c204ec031040e015435583ab03da07bc192870f01ba3814042832b019e19dc34198b1037a109c2ec8ea3112a156416284e10c9602ec2b34055a18600c404e85670006015204ec06d21860a8401884b1079231c49c097b130220c9433b8c57065602743548591053a167c4e9861b10ea09e467396411d3600e45db8bf2813b0a8429d853d0d4e44041ec8430806301b401890c3054215842b1846700aa11ac1928313083a0cac353843103d60f62018c031013a02cc2b18325001607b40f780dd0cee1a0c20e86a90b8a3bc41ea89050bc102ce04e888f064a0374a0a409d806215841d1806d030e06640da8f5d02160fca036c09d00da00c204ec06d03320c941958677013a002c0da81ed03de03742e286a910220e8c482841d2796158407390fd22f20b2c0a5409d864a0c540cc806d218615842b1809d00960e847028447079e0a8420e80af0211027604e806d064a430c2b185610d060cac18983ad1b7a14ccbba81391de20f54102409d80da0c9433b90c30ac21a0c18a82630d4e108c150406d80da081c03683250cee1a0c44a809d03da07bc2ac80dd0e1e17143548811083a030c2b3409d80da0cac192809d054202f41d680b3218502f605a909281670c9433b8683112a0c4c0cc804b07420e5413c8e050456156c0e38c5719ce5cc46228e5b1faa34bc6e482bd02fe487a04ec06d00ee0c9433b86ab06fe03f402f82a121622d840e28d4d075a000c2f9987680db016c04e806d0542595c14c828480db027419286770d0622542ac8041064a0c341d181d5034201b4052c57b1baa1f2a036d61d00b60104036848f01fe05bc1a892dd2249027602d869d096e0274020947d064a047418980a5003a210c05f86a90a2e5f641d181a1210e0a9c247806d0151029634e84b7112a156204ec05b21860a84b988d4d00062fcc30d86370baa14441db80388107003c80b40638d56018a039c1cb0139000e01780730a961aac0018069005a157424186a70d4605342f783c70626119caed8083074e58dc1954083800601cc034802d0aba1aac059856900ee020c05240b3805a120c1e3805b109a595c1fb8dcb073a4102052c3d90459000e01780018002000c052836f073a0682052c073005a000c1d383630002016c2a580690aba1aac0ed84950912124c052839d0ae6037c34e8bdf123e02cc14e90910daa1d7c1a184c72cae0672059c919132605a44be40a580060e74ae24003800201cc001962b0ae5000e052800100b601a42ae8003005a120c2448037051e05bc64f8c9302d2308a01bd3a10059000e03980010ae62cc418998b109ce152c034802d0aba303c0d083a10166142cba18c2f0542315c14e8d4b19ce412c001846b2cae0914076956728b608046a8803681671a74273805b005a0b0c28b828502d6595c6b68d3910764144296824529250296000807300d215cc1ba854b08761a7405980a5290a192c33c40a586ea18bc016843b0d560294444870732920bfcafa80db080e08444bf8467017902ce2b983750a9600b49ed80a506ea5892052c05b073205541d681592b9e0452000c0730a96) (q (ReplayFast.packedGroup 6 0x26004869d0332001c018820700521aa40128017002610ac0158efd2d2a498a015c42b024e12bc030884b0069005e307867f002e553c21287fc802f183c33f86070bfe0664ba18efd1082498c0078079012607244a18017074210e4223402580121a740188007040e00a43548199004a0eb402580371dfa00ac5fa92631002166c04b88410c121d0a01bc199075a012c34e8127095e049426d8035034e080c60e88c4804b002434e8031000e081c01486a904aa0094015812709b6204407c926280575d0c28783b911890096213859f004a3bf40454025824e136c0ae910124c5004e004869d0062001c10380290d52004c09e974302be12bcaa78563004a00ac01b8b0d0646181430893cb007a0eb410a80f905360bac06693cc807b066402581c52afe3c3406040378062001c0088009040e00a4ba1954f0ac611ac09e812b0d3a1aa42e3867d061a0c7c18993ab172267fc01b8279015a652446c864b01a60f9c2858179039e0ddc01e82e706d2256c3aa85af186500f672d88db13b24ce41b89306806f67fc2b185c70332012c9689579075a1b9c17686330caa1fd49c48b29020251bcd14402b833200d45ba84710f1657541d082550ce618bc9f38dd7084235a45dd82ea804b0664482803705920504261803d1619004e00484e70332001c0098683095e3bf4931800f326e072428283a1072a04bcce28eff03063d62009c0090d3a00c4003820700521aa40cc88c5004a16e408b802b024e0494aa789050ac600dc1648013098600f600b8b74806f02ac064825a8057066477e8bf5001e19fc4bf81c901160ddc02584471e363bfc7ac8bf303061442014c533183200fa012c009000e009425785051dfa003c039402580121a74012931d07fa1084354402580121a740cc800700620fd40129263006a3bf41d0812702924a440e4402580120fd40158029004a081c34e84e70332001c0189937137a1aa45c8801704f255fca7496f70bc20304cff813b025208d406984c1006e38a43728183225a476c05091c2806f396c80782c3006e1bfc757960a806f396c16180370e4e1edc0f4852f20ea00f201bd00f0e9e5dbc01b8183192e05ec8b94037a056470422791cc802f012cb7183ac8013066400380110062005c33886770cea1a6c35188b92796017c01b8041075a012c26180090ac6158409284db0776111c1df983d0c9602ea004c0110332001c01880170ce219dc33a869b0d461a8445c8041075a012c261827927963ac401b805f2dca0b0c03b864b00a6071c2a6900f052a41440048ec310763a6c1a187570eba1c0cbb7805500364154c1e8051020a016402e80e51a5e054495f405d9ede060cbc291fc80b3492c8d481891f49015632885750129014e02e812505c901467f5849b0aba04a2020d3cb006e017cb7283a1137e36f40e480f306160e84096854d01a100deb728395075a0bfc6de96e500be0724bc582d500ee4ec441d88491eea0404000801b08be126a00bc07700625b940038011002e0e541d682ff060a010400f86a900a2014c1cf81c905a20b543e19459006e006c000c001174224045f94037820201bc01b4053872a5b946de40518d5636f2020c05f11de00fe5fa85ee802f00c4b728199000e005c0b38bf500be498c33f85ef11821a9c4e3853b062600fc02083a10be23c2a020c3bb0a760eb402599a5015e128a01fd26322025bf47a040178062005c00fd65d18321aac33f40178062001c0088199002e5b9400f81cb1f7200d403b86a91bc242c401f804f0ace0c7c26d9075007a123c05480390c2e2fca01fc031000e5b940e58f990062001c0cc96e503963ee401a83ad009602bc233980708861aa48588e5b201e0b0c13c807712fe004c83a83af12ea108401e807d092615842608127010a08d436b949712aa1d343ae81e506860bdc83782bd256100f672d900f0586022464b803d0eba0d0c91f818323b100f6a4b8eaf0306481cbb791fe803f06640038017075a012c26180770062071c0db86a9003e0c7c027803d006a453488c8f350cf6099c25e892a807b023c8588457000a0aa47008672803f00c40038017075a071cb728199009664dc155401780625b9400383a10392005c2228d692522489c35480672cb9005e00380312dca0e840e482a32e5a001c01896e5074204b441d8f751f3200c400396e5074204b47dc80770cfe19ccb2e98b1002e049c425801b10d6007a00bc1290ac2020400b4035875a012c03885fd205d007e24780a8802f02d42f881270acd004664d801100d60c443f94011800e1a74351805f00625b9433b93930d421a6c1db86ad19360d6cb57835f00b600741d086010c12184c13a82690ade20fc00f8011002e219c1b0978b0002021a00fc05b1b96595c82840118ca200442d1905509b6238400dcd3102b63e9a008c64d0ca208cc10c8c11002201ec0ed82ef05ea4f34868962f120e20ec3ed8d38802f37a400b818303023d2200bcfaf24a9004602c8c110ca26422003c3a32b8a00c40b2801703de002c00880070d36027a003c017001606d40f78007006205940088035003e01dc0ea811900362f04354868d007a00fc02083690c361ad440b880f0f3e4e2468986bb188231fc63188071899010603b801107560754000855d00ba06f4689857b05c21f249c4928517a20da4156403f984e) (ReplayFast.packedGroup 5 0x3e644a9400d8012001c006801705ba0e9c1ce801506ea1cec19384c71b42091400e829d09020d0c3af801116b21a844a9804f0d5635842b084e11de20f5422c85e133863df47b296b7048230e2008c481098e3d6c354869b279606547778047065a00443ed401d802e0034003839d1b42131c0048327074e1cec1ba801505ba053435186a70c0a1844355804f0ac254bc9f58eef05c60aec1968208802f0ea4003400d800e0ea4004800d00270c9c00d8199000e0a9449b804b039e07240b18143004e00848a093cd016e074c5ff400d8012004c00680fb0036001c19382a5126e4f441ce804d0042235c0e44013803601dc0048199000e0034009804b2f16073c1d38c9b064e1aa41b6869b27960b8400b986b1272115200bc4230a9a192c048809b0c62159c2d0859080270dd4003400d8012254c35584231ba1002600d8199000e0d8c33e867706360c741ba804b0752004c00b8077001a5e2c0e4801d125e62c421180790b8e0e7c05c8297000211ac23386330b520022006c017000e006c0cc837500960ea418e86770cfa00341bf86a703924cfc1e3400d8036005c03b8013000e06641ba804b07520c741b198b1003e00047b28feb28b20034686401f800e0c741d480170ad63daa00bc013000e0e9c00d83a9063a0c6c27380191dfa081cbba829d0982158c211845909023d9426390e3082a005a009c007074e006c0cc837500960ea418e831b30d6207416e82452f16073c0e4801d31620a741a1875d0026142c00f80331fb9007e27d801f28b2115472d8f1d292d007e16e80d901f6525c78e84548027006c003831d03320dd402583a707520b74bc581c9003a137cc588a1106260c4433b867d06c624bc03f8079017255e49d1859511aa41c403a8283023e043c0ba8012803b19dc33e849f06fd006e00383a90036016c1ce801d07ee573c075401d801e006e00383a9003a001c00d8fb9003e2f7c34e8572803f41cc00e401b800e0e74ae281a10036001c02d8363003e000c01c880b17e5007e0ed80a48037007400385610ac613041d3856f09ce0064bba829d08b2119c2408f650e76131c20a8245002f524c29540138c3e6742008c2f50435002696883b2800f001c004806a800f004434e80310012573c02d8007003a0b347dc801f118a35246c585710cfe0142008c0070022002400983ad07320adc1bb869d0062573c02d801d059a007c16180172cae15c441d801b1efa414459880031d360c341a78038802f0a146e5900b1cb60dac74d401380620024ae7805b000e0e8441483a10d3a573c02d8083003a0fdc00f8fb901e61aa446282551246049c2b880030acd))) (q (ReplayFast.packedGroup 4 0x3b5c7ba9488802b1844302833105c62eec06582de8023001c00d800100320024598869d0ce6013c1d383750332012c0068efd02720524260886d09ce004421580151a0e0cc406584a2802b40f477a80491d210046308860516ea0f5426d81030d6d00362218efd09821a7443684e70332505c21184672f16396c19081cf03920cc42858011001a341c77a8e8f1a65004672290911c6249c40328e3a801b00ec0ef800d1d1e15d475b808d1e09003675d8f1711523c22001c00900021a74339886d000e006400190c5074e0e741ba8ba72f160cc477c8e491a0e4d7c4e840038036002c000c00707520034b7280090036001c1ce837503925e2c0008043218a0532000c007001a5b9400d839d0392003c00d8007001a00241ce83752dca0724bc580110d521a6c1d3832100ee0d8c0ca80030ac6126c00080168007006c003800d00120e741ba96e503925e2c00886a90d36065434683a7064206641b180150ac2000c689801700a260f407a968d004e041446784a3045e0adc2028eb103f64074161801d121e40f43a886d70d9242143b98703003e008419b92b72f0a4aca010d12303023dda00fd469071d00767ba821b05ea500a00bc2c31efa3e447e7824506861d643ae94d11e260114a4b84050802048a00ad6e510d604b2008d6e5025a) (q (ReplayFast.packedGroup 3 0x152c0e7978b01c1002600d80030002001c1ba819900960ea400296e50012073cbc58f6a8013000425880030ad50016096854b0ad5000e000801b000e12bc77e800f03320dd4005804b039e141c0e440018036000400580010036000c77e81490b8e1a74004804f0ce618443078b31000e00640cc8363074e0dd409c804b0c36003400a8005039e072404c813d0a1622ec469801120e20f8c5ba848307650046308860506c603bc0fe84770642109c29840058022001c00d800100320024598869d0ce6013c1d383750332012c0068efd02922eec6a48b751efa00141ed84db0a16015c240829d1ac2131c39d8f651bca) (ReplayFast.packedGroup 2 0xb4017800700021a0c00183a9000a00241ff801305b9002600d8003000e0dd400083a9000a326c1d38bc10332012c00496e5001e0722004c199009619d4341867b05ba0c9c5ac8937039224bc03c93d12af2008c04999c30b2a175c2ce864b01210016003801b0332000400183a906ea012c00280090ac2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36764 : (runProg 6 (evenMask 217) (s36764,get4 s36764 0) p36764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h77 h78 h90 h91 h96 h103 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s36764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R Z6898 u47 47),(R u1 Z4 1)⟩,⟨Z877,(R (R Z4753 u78 78) u91 91),(R (R Z7373 u46 46) u77 77),Z877⟩,⟨(R Z1816 u103 103),Z5271,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),Z6226,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4036 u78 78) u120 120),(R Z7006 u47 47),(R u68 Z172 68)⟩,⟨Z1082,(R (R Z4861 u78 78) u112 112),(R Z7480 u47 47),Z1082⟩,⟨(R Z2003 u47 47),(R (R (R Z5505 u91 91) u120 120) u127 127),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2943 121),(R Z6436 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4233,Z7135,(R u68 Z379 68)⟩,⟨Z1211,Z4973,(R Z7691 u92 92),Z1211⟩,⟨Z2224,(R Z5720 u103 103),Z2224,Z2224⟩,⟨Z3420,Z6602,Z3420,Z3420⟩⟩,⟨⟨Z654,(R Z4520 u103 103),(R Z7261 u46 46),Z654⟩,⟨Z1568,Z5105,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6016 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3639,(R Z6760 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z6919 u77 77),(R u65 Z28 65)⟩,⟨Z938,(R Z4774 u78 78),Z7414,Z938⟩,⟨(R u68 Z1854 68),(R Z5419 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6280 u46 46) u77 77),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z249,Z4097,(R Z7056 u77 77),Z249⟩,⟨Z1117,(R (R Z4883 u78 78) u112 112),Z7568,Z1117⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5543,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6480 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4330 u91 91),(R Z7176 u77 77),(R Z466 u26 26)⟩,⟨(R u90 Z1331 90),(R (R Z5011 u103 103) u127 127),Z7733,(R u90 Z1331 90)⟩,⟨Z2247,(R (R Z5770 u112 112) u120 120),Z2247,Z2247⟩,⟨Z3469,Z6654,Z3469,Z3469⟩⟩,⟨⟨Z710,(R Z4574 u120 120),(R Z7295 u77 77),Z710⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5158 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2605,Z6066,Z2605,Z2605⟩,⟨Z3686,Z6783,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,(R Z3984 u78 78),Z6936,Z88⟩,⟨(R u4 Z984 4),(R (R Z4808 u78 78) u91 91),(R Z7439 u92 92),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),(R (R Z5453 u91 91) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z6329,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z302,Z4134,Z7077,Z302⟩,⟨Z1146,Z4913,Z7591,Z1146⟩,⟨Z2136,(R (R Z5571 u112 112) u127 127),Z2136,Z2136⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6522 u47 47) u92 92),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z541,Z4376,Z7196,Z541⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5036 u112 112),Z7770,(R (R Z1419 u32 32) u60 60)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3531,(R Z6702 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z748,(R Z4656 u112 112),(R Z7324 u77 77),Z748⟩,⟨Z1712,(R Z5210 u91 91),Z1712,Z1712⟩,⟨Z2661,(R Z6126 u92 92),Z2661,Z2661⟩,⟨Z3738,Z6820,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4014 u78 78),Z6973,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z4841 u78 78),(R Z7458 u47 47),(R u53 Z1038 53)⟩,⟨Z1965,(R (R Z5477 u91 91) u120 120),Z1965,Z1965⟩,⟨(R u57 Z2918 57),Z6378,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4185 u127 127),Z7112,(R u4 Z341 4)⟩,⟨Z1176,(R Z4936 u127 127),Z7646,Z1176⟩,⟨(R Z2186 u122 122),Z5667,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3373,(R Z6554 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z577 68),(R Z4407 u120 120),Z7228,(R u68 Z577 68)⟩,⟨(R Z1499 u77 77),Z5068,(R Z7819 u46 46),(R Z1499 u77 77)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z5960,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3587,Z6739,Z3587,Z3587⟩⟩,⟨⟨Z773,(R (R Z4718 u120 120) u127 127),(R Z7353 u77 77),Z773⟩,⟨Z1762,(R Z5231 u120 120),Z1762,Z1762⟩,⟨(R Z2715 u120 120),Z6178,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3792,Z6850,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z6905,(R u1 Z12 1)⟩,⟨(R u90 Z892 90),(R Z4758 u78 78),(R (R Z7384 u46 46) u77 77),(R u90 Z892 90)⟩,⟨(R u4 Z1825 4),(R Z5281 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z6242 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4048 u78 78) u127 127),Z7025,(R u1 Z176 1)⟩,⟨Z1098,(R (R Z4867 u78 78) u127 127),(R Z7490 u92 92),Z1098⟩,⟨Z2038,(R Z5525 u112 112),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6450 u92 92),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4250 u127 127),(R Z7142 u47 47),(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),(R Z4991 u103 103),(R Z7695 u92 92),(R u96 Z1222 96)⟩,⟨Z2230,(R (R Z5728 u103 103) u120 120),Z2230,Z2230⟩,⟨Z3427,Z6612,Z3427,Z3427⟩⟩,⟨⟨Z660,(R Z4532 u103 103),Z7272,Z660⟩,⟨Z1572,Z5110,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6034,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3645,(R Z6767 u77 77),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z6923 u77 77),(R u65 Z32 65)⟩,⟨Z956,(R Z4778 u78 78),(R Z7423 u92 92),Z956⟩,⟨(R u68 Z1862 68),(R Z5423 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),Z6294,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z257,Z4104,(R Z7062 u77 77),Z257⟩,⟨Z1122,(R Z4889 u78 78),(R Z7575 u47 47),Z1122⟩,⟨(R u57 Z2086 57),(R Z5547 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z6493 u92 92),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4342 u91 91) u112 112),(R Z7181 u77 77),(R Z488 u78 78)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5016,(R Z7738 u47 47),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2265 u60 60),(R (R Z5785 u120 120) u127 127),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3475,(R Z6661 u47 47),Z3475,Z3475⟩⟩,⟨⟨Z717,(R Z4596 u112 112),(R Z7299 u77 77),Z717⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5168 u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2611 u122 122),Z6082,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3713,Z6788,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3994 u78 78),Z6940,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4815 u78 78) u103 103),Z7444,(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R (R Z5459 u91 91) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6336 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z309,Z4150,Z7085,Z309⟩,⟨Z1153,(R Z4917 u120 120),Z7599,Z1153⟩,⟨(R Z2159 u46 46),(R Z5577 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3327,Z6534,Z3327,Z3327⟩⟩,⟨⟨Z546,Z4382,Z7200,Z546⟩,⟨Z1450,(R Z5043 u120 120),(R Z7784 u47 47),Z1450⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5839 u112 112) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z6719,Z3545,Z3545⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4672 u112 112) u127 127),(R Z7333 u77 77),(R Z752 u77 77)⟩,⟨Z1734,(R (R Z5215 u91 91) u112 112),Z1734,Z1734⟩,⟨Z2667,Z6142,Z2667,Z2667⟩,⟨Z3758,(R Z6826 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4021 u78 78) u112 112),(R Z6979 u47 47),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z4845 u78 78) u120 120),Z7463,(R u117 Z1058 117)⟩,⟨Z1969,(R Z5483 u91 91),Z1969,Z1969⟩,⟨(R u57 Z2926 57),Z6394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4195 u91 91),(R Z7119 u92 92),(R u4 Z351 4)⟩,⟨Z1180,(R Z4957 u91 91),Z7655,Z1180⟩,⟨Z2193,Z5674,Z2193,Z2193⟩,⟨Z3380,Z6561,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z590 68),(R Z4419 u127 127),(R Z7238 u92 92),(R u68 Z590 68)⟩,⟨(R u62 Z1510 62),(R Z5090 u91 91),(R (R Z7827 u46 46) u47 47),(R u62 Z1510 62)⟩,⟨Z2440,Z5974,Z2440,Z2440⟩,⟨Z3594,(R Z6744 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4736 u78 78) u91 91),(R (R Z7358 u46 46) u77 77),(R Z783 u32 32)⟩,⟨Z1770,Z5249,Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R Z6190 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3799,(R Z6860 u47 47),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z6910,(R u1 Z18 1)⟩,⟨(R u90 Z901 90),(R Z4762 u78 78),Z7399,(R u90 Z901 90)⟩,⟨(R u4 Z1833 4),(R Z5293 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z6254 u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4068,(R Z7042 u92 92),(R u65 Z207 65)⟩,⟨Z1103,(R Z4871 u78 78),Z7533,Z1103⟩,⟨Z2046,(R Z5531 u127 127),Z2046,Z2046⟩,⟨(R u57 Z3011 57),Z6460,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4314 u91 91),(R Z7160 u47 47),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4998 u120 120),(R (R Z7714 u46 46) u92 92),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2236,(R (R Z5743 u103 103) u120 120),Z2236,Z2236⟩,⟨Z3443,Z6622,Z3443,Z3443⟩⟩,⟨⟨Z669,(R (R Z4539 u103 103) u120 120),(R Z7280 u47 47),Z669⟩,⟨(R u96 Z1581 96),Z5129,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2572,Z6042,Z2572,Z2572⟩,⟨Z3671,(R Z6773 u77 77),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3974 u78 78),(R Z6927 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4799 u78 78) u91 91),Z7428,(R Z968 u91 91)⟩,⟨Z1871,(R (R Z5427 u91 91) u120 120),Z1871,Z1871⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6308 u92 92),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4118 u127 127),(R Z7066 u77 77),(R Z275 u78 78)⟩,⟨Z1126,(R (R Z4897 u78 78) u127 127),(R Z7580 u92 92),Z1126⟩,⟨(R u121 Z2115 121),(R Z5555 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6502 u92 92),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4354 u91 91) u120 120),(R (R Z7185 u47 47) u77 77),Z512⟩,⟨Z1348,(R Z5022 u112 112),(R Z7750 u46 46),Z1348⟩,⟨Z2270,(R (R Z5798 u112 112) u120 120),Z2270,Z2270⟩,⟨Z3493,(R Z6674 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z729 u47 47),(R Z4624 u112 112),(R (R Z7303 u46 46) u77 77),(R Z729 u47 47)⟩,⟨(R u1 Z1663 1),(R (R Z5177 u112 112) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6092 u47 47),Z2635,Z2635⟩,⟨Z3725,Z6798,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4005 u78 78) u103 103),Z6944,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4819 u78 78) u112 112),(R Z7449 u46 46),(R u68 Z1008 68)⟩,⟨Z1954,(R (R Z5466 u91 91) u112 112),Z1954,Z1954⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R Z329 u103 103),Z4166,(R Z7092 u47 47),(R Z329 u103 103)⟩,⟨Z1161,(R Z4926 u103 103),(R Z7619 u46 46),Z1161⟩,⟨Z2169,(R Z5654 u103 103),Z2169,Z2169⟩,⟨Z3341,Z6541,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),Z4392,Z7217,(R u4 Z555 4)⟩,⟨(R Z1470 u61 61),(R Z5058 u91 91),(R (R Z7791 u46 46) u47 47),(R Z1470 u61 61)⟩,⟨Z2332,(R Z5853 u120 120),Z2332,Z2332⟩,⟨Z3550,(R Z6728 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z756,(R Z4680 u120 120),(R (R Z7339 u46 46) u77 77),Z756⟩,⟨Z1744,(R (R Z5221 u91 91) u127 127),Z1744,Z1744⟩,⟨(R Z2690 u60 60),(R Z6156 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3763,(R Z6834 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4025 u78 78),Z6992,(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z4851 u78 78) u103 103),Z7469,(R u117 Z1065 117)⟩,⟨Z1973,(R (R Z5489 u91 91) u112 112),Z1973,Z1973⟩,⟨(R u121 Z2935 121),Z6410,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4200,(R (R Z7125 u47 47) u92 92),(R u68 Z365 68)⟩,⟨Z1189,(R Z4961 u91 91),Z7662,Z1189⟩,⟨(R Z2212 u47 47),(R (R Z5689 u112 112) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3386,Z6578,Z3386,Z3386⟩⟩,⟨⟨Z603,Z4482,Z7248,Z603⟩,⟨(R u96 Z1528 96),(R Z5094 u91 91),(R Z7838 u46 46),(R u96 Z1528 96)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z5989,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3606,Z6749,Z3606,Z3606⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4741 u78 78),(R Z7363 u77 77),(R (R Z806 u78 78) u112 112)⟩,⟨Z1788,(R (R Z5261 u103 103) u112 112),Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z6202,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3806,(R (R Z6878 u46 46) u47 47),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z6914 u47 47),(R u65 Z23 65)⟩,⟨Z913,(R (R Z4769 u78 78) u91 91),Z7403,Z913⟩,⟨(R u4 Z1838 4),(R Z5302 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6266 u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4085,(R Z7049 u46 46),(R Z225 u77 77)⟩,⟨Z1113,(R Z4877 u78 78),(R Z7553 u46 46),Z1113⟩,⟨Z2055,(R Z5536 u103 103),Z2055,Z2055⟩,⟨(R u57 Z3015 57),Z6472,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z440,(R (R Z4325 u91 91) u103 103),(R Z7168 u46 46),Z440⟩,⟨(R u121 Z1280 121),(R (R Z5005 u103 103) u112 112),(R (R Z7724 u47 47) u92 92),(R u121 Z1280 121)⟩,⟨Z2240,(R Z5757 u120 120),Z2240,Z2240⟩,⟨Z3452,(R Z6638 u46 46),Z3452,Z3452⟩⟩,⟨⟨Z705,(R (R Z4552 u103 103) u127 127),(R Z7288 u46 46),Z705⟩,⟨(R (R Z1605 u91 91) u127 127),Z5149,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2585,Z6054,Z2585,Z2585⟩,⟨Z3680,(R Z6777 u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3979 u78 78),Z6932,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4804 u78 78) u91 91),Z7432,(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z5445 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z6318,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4124,(R Z7071 u92 92),(R Z280 u78 78)⟩,⟨Z1132,Z4907,(R (R Z7584 u46 46) u92 92),Z1132⟩,⟨(R u121 Z2123 121),(R Z5565 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R Z3184 u46 46) 62) u64 64),(R Z6514 u92 92),(R (R u62 (R Z3184 u46 46) 62) u64 64),(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4366 u91 91) u127 127),(R Z7191 u92 92),Z518⟩,⟨Z1364,(R Z5029 u112 112),(R Z7760 u47 47),Z1364⟩,⟨(R u124 Z2278 124),(R Z5817 u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3501,Z6682,Z3501,Z3501⟩⟩,⟨⟨Z738,(R Z4646 u127 127),(R (R Z7316 u46 46) u77 77),Z738⟩,⟨(R u65 Z1694 65),(R Z5183 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6114,Z2649,Z2649⟩,⟨Z3730,Z6809,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4010 u78 78),Z6966,(R u4 Z146 4)⟩,⟨Z1023,(R (R Z4825 u78 78) u127 127),Z7454,Z1023⟩,⟨Z1961,(R Z5473 u91 91),Z1961,Z1961⟩,⟨(R Z2885 u64 64),Z6362,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z334,Z4170,(R Z7107 u92 92),Z334⟩,⟨Z1169,(R Z4930 u112 112),(R (R Z7639 u46 46) u92 92),Z1169⟩,⟨Z2177,(R Z5658 u103 103),Z2177,Z2177⟩,⟨Z3355,Z6549,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),Z4400,Z7222,(R u4 Z563 4)⟩,⟨Z1495,Z5064,Z7801,Z1495⟩,⟨(R Z2346 u77 77),Z5914,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3582,Z6735,Z3582,Z3582⟩⟩,⟨⟨Z760,(R Z4695 u120 120),(R (R Z7347 u77 77) u92 92),Z760⟩,⟨Z1752,Z5227,Z1752,Z1752⟩,⟨(R u124 Z2700 124),(R Z6170 u77 77),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3784,Z6842,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4029 u78 78),(R Z6998 u47 47),(R u68 Z168 68)⟩,⟨Z1076,(R (R (R Z4855 u78 78) u103 103) u120 120),(R Z7475 u46 46),Z1076⟩,⟨Z1984,(R (R Z5495 u91 91) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2939 121),Z6422,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4218,Z7131,(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),Z4969,(R Z7678 u46 46),(R Z1207 u32 32)⟩,⟨Z2220,(R (R Z5710 u103 103) u112 112),Z2220,Z2220⟩,⟨Z3413,(R Z6588 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z619,(R Z4499 u120 120),(R Z7253 u46 46),Z619⟩,⟨Z1564,(R (R Z5098 u91 91) u120 120),Z1564,Z1564⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6002,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3632,Z6754,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R Z4745 u78 78),(R (R Z7367 u47 47) u77 77),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z5267 u103 103) u127 127),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z6218 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3828,Z6888,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3835,(R Z6901 u77 77),(R u1 Z8 1)⟩,⟨(R Z885 u26 26),(R Z4754 u78 78),(R Z7377 u77 77),(R Z885 u26 26)⟩,⟨(R Z1817 u103 103),(R Z5273 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),(R Z6234 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4045 u78 78) u127 127),Z7007,(R u68 Z173 68)⟩,⟨Z1087,(R Z4862 u78 78),(R (R Z7483 u46 46) u47 47),Z1087⟩,⟨Z2030,(R Z5521 u103 103),Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z6438 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z384,(R Z4238 u120 120),Z7139,Z384⟩,⟨(R u96 Z1213 96),Z4974,(R Z7692 u92 92),(R u96 Z1213 96)⟩,⟨Z2225,(R (R Z5721 u103 103) u120 120),Z2225,Z2225⟩,⟨Z3422,Z6606,Z3422,Z3422⟩⟩,⟨⟨Z655,(R Z4522 u103 103),(R Z7262 u47 47),Z655⟩,⟨Z1569,Z5106,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6018 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3641,(R Z6761 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z6920 u77 77),(R u65 Z29 65)⟩,⟨Z940,(R Z4775 u78 78),Z7418,Z940⟩,⟨(R u68 Z1857 68),(R (R Z5420 u91 91) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R (R Z6282 u47 47) u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,Z4100,(R (R Z7057 u77 77) u92 92),Z250⟩,⟨Z1118,(R (R Z4884 u78 78) u112 112),Z7569,Z1118⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5544 u112 112),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6482 u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4334 u91 91),(R (R Z7177 u77 77) u92 92),(R u90 Z469 90)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5013,Z7734,(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2249,(R (R Z5773 u112 112) u127 127),Z2249,Z2249⟩,⟨Z3470,(R Z6657 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z711,(R Z4586 u127 127),(R (R Z7296 u77 77) u92 92),Z711⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5159,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2607 u122 122),Z6070,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3691,Z6784,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3989 u78 78) u91 91),Z6937,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z7440 u46 46) u92 92),(R u4 Z986 4)⟩,⟨Z1924,(R (R Z5455 u91 91) u103 103),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6330,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z303,Z4136,(R Z7078 u46 46),Z303⟩,⟨Z1150,(R Z4914 u112 112),Z7592,Z1150⟩,⟨Z2150,Z5572,Z2150,Z2150⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6524 u47 47) u92 92),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4377 u103 103),Z7197,(R Z543 u91 91)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R Z5038 u112 112) u120 120),(R Z7772 u46 46),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5824 u120 120),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3534,(R Z6704 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z749,(R (R Z4658 u112 112) u120 120),(R Z7327 u77 77),Z749⟩,⟨Z1723,(R (R Z5211 u91 91) u103 103),Z1723,Z1723⟩,⟨Z2663,Z6129,Z2663,Z2663⟩,⟨Z3739,Z6823,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4015 u78 78),Z6976,(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),(R (R Z4842 u78 78) u112 112),Z7459,(R u53 Z1039 53)⟩,⟨Z1966,(R (R Z5480 u91 91) u127 127),Z1966,Z1966⟩,⟨(R u57 Z2920 57),Z6382,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4186 u127 127),(R Z7114 u46 46),(R u4 Z345 4)⟩,⟨Z1177,(R Z4952 u91 91),Z7647,Z1177⟩,⟨(R Z2187 u122 122),(R Z5668 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3375,(R Z6556 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R Z4408 u120 120),Z7229,(R u68 Z581 68)⟩,⟨Z1500,(R Z5069 u120 120),Z7821,Z1500⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z5962,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3589,Z6740,Z3589,Z3589⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4719 u120 120) u127 127),(R Z7354 u77 77),(R Z779 u32 32)⟩,⟨Z1763,(R Z5234 u127 127),Z1763,Z1763⟩,⟨(R u53 Z2721 53),Z6182,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3793,Z6851,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z6906 u92 92),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R Z4759 u78 78),(R (R Z7388 u46 46) u77 77),(R u90 Z895 90)⟩,⟨(R u4 Z1827 4),(R Z5288 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z6246 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4052,(R (R Z7031 u46 46) u47 47),(R u1 Z180 1)⟩,⟨Z1099,(R Z4868 u78 78),Z7491,Z1099⟩,⟨Z2040,Z5526,Z2040,Z2040⟩,⟨(R u57 Z2954 57),Z6453,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4251 u127 127),(R Z7148 u46 46),(R u1 Z398 1)⟩,⟨(R Z1231 u120 120),Z4993,(R Z7699 u92 92),(R Z1231 u120 120)⟩,⟨Z2233,(R (R (R Z5734 u103 103) u112 112) u120 120),Z2233,Z2233⟩,⟨Z3428,(R Z6614 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z663,(R Z4533 u103 103),(R Z7274 u46 46),Z663⟩,⟨Z1573,(R Z5111 u120 120),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6036,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,(R (R Z6768 u77 77) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3914 u91 91),(R Z6924 u77 77),(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R Z4779 u78 78),Z7424,(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),Z6298,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z258,(R Z4107 u120 120),(R Z7063 u77 77),Z258⟩,⟨Z1123,(R (R Z4890 u78 78) u120 120),Z7576,Z1123⟩,⟨(R u57 Z2089 57),(R Z5550 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6494 u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z493,(R (R Z4344 u91 91) u112 112),(R Z7182 u77 77),Z493⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z5017 u120 120),Z7739,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R Z2266 u60 60),(R Z5792 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3488,(R Z6662 u47 47),Z3488,Z3488⟩⟩,⟨⟨Z719,Z4601,(R Z7300 u77 77),Z719⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5172 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2613,(R Z6086 u46 46),Z2613,Z2613⟩,⟨Z3716,(R Z6789 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3996 u78 78),Z6941,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4816 u78 78),Z7445,(R u68 Z999 68)⟩,⟨Z1947,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1947,Z1947⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z6338 u47 47),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z315,Z4154,Z7087,Z315⟩,⟨Z1154,(R Z4920 u127 127),Z7600,Z1154⟩,⟨(R Z2161 u46 46),(R Z5580 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z6537,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),Z4384,Z7209,(R u4 Z548 4)⟩,⟨Z1455,(R Z5046 u127 127),Z7785,Z1455⟩,⟨Z2322,(R (R Z5842 u112 112) u127 127),Z2322,Z2322⟩,⟨Z3546,Z6722,Z3546,Z3546⟩⟩,⟨⟨(R Z753 u77 77),Z4673,(R Z7334 u77 77),(R Z753 u77 77)⟩,⟨Z1735,(R Z5216 u91 91),Z1735,Z1735⟩,⟨Z2669,Z6146,Z2669,Z2669⟩,⟨Z3759,(R Z6829 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4022 u78 78) u112 112),(R Z6982 u92 92),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z4848 u78 78) u127 127),(R Z7465 u47 47),(R u117 Z1059 117)⟩,⟨Z1970,(R (R Z5484 u91 91) u120 120),Z1970,Z1970⟩,⟨(R u57 Z2927 57),Z6402,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4196 u91 91),(R Z7122 u92 92),(R u4 Z352 4)⟩,⟨Z1181,(R Z4958 u91 91),(R Z7656 u46 46),Z1181⟩,⟨Z2198,(R Z5676 u120 120),Z2198,Z2198⟩,⟨Z3382,Z6562,Z3382,Z3382⟩⟩,⟨⟨(R Z595 u92 92),(R Z4420 u127 127),(R Z7242 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1520 62),(R (R Z5091 u91 91) u103 103),(R Z7833 u46 46),(R u62 Z1520 62)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z5978,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3595,(R Z6745 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R Z784 u32 32),(R Z4737 u78 78),(R (R Z7359 u47 47) u77 77),(R Z784 u32 32)⟩,⟨Z1779,(R Z5251 u112 112),Z1779,Z1779⟩,⟨(R u53 Z2726 53),Z6193,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3800,(R Z6870 u46 46),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z6911,(R u65 Z20 65)⟩,⟨Z903,(R Z4763 u78 78),(R Z7400 u92 92),Z903⟩,⟨(R u4 Z1834 4),(R (R Z5294 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z6258 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4076,Z7043,(R u65 Z208 65)⟩,⟨Z1105,(R (R Z4872 u78 78) u120 120),(R Z7535 u46 46),Z1105⟩,⟨Z2047,(R Z5532 u103 103),Z2047,Z2047⟩,⟨(R u57 Z3012 57),Z6462,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4315 u91 91),Z7161,(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5001 u127 127),(R (R Z7719 u46 46) u92 92),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2237,(R (R Z5746 u103 103) u127 127),Z2237,Z2237⟩,⟨Z3445,Z6630,Z3445,Z3445⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4549 u103 103) u127 127),Z7281,(R Z675 u46 46)⟩,⟨(R u96 Z1582 96),Z5132,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2576,Z6044,Z2576,Z2576⟩,⟨Z3672,(R Z6774 u77 77),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3975 u78 78),(R (R Z6928 u46 46) u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4801 u78 78) u91 91),Z7429,(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5430 u91 91) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z6309,Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R Z4119 u127 127),Z7068,(R Z276 u78 78)⟩,⟨Z1127,(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z7581 u92 92),Z1127⟩,⟨(R u121 Z2117 121),(R Z5559 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6506 u92 92),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4355 u91 91) u120 120),(R Z7186 u77 77),Z514⟩,⟨Z1349,Z5023,(R Z7755 u46 46),Z1349⟩,⟨(R u124 Z2271 124),(R (R Z5801 u112 112) u127 127),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3495,(R Z6676 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R Z730 u47 47),Z4629,(R (R Z7304 u47 47) u77 77),(R Z730 u47 47)⟩,⟨(R u1 Z1666 1),Z5178,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2639,Z6094,Z2639,Z2639⟩,⟨Z3726,Z6799,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4007 u78 78) u103 103),(R Z6960 u92 92),(R u4 Z143 4)⟩,⟨(R u68 Z1012 68),(R Z4820 u78 78),(R Z7450 u47 47),(R u68 Z1012 68)⟩,⟨Z1955,(R Z5467 u91 91),Z1955,Z1955⟩,⟨(R Z2880 u64 64),Z6354,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z330 u103 103),Z4167,(R Z7096 u92 92),(R Z330 u103 103)⟩,⟨Z1163,Z4927,(R (R Z7627 u46 46) u47 47),Z1163⟩,⟨Z2171,(R Z5655 u103 103),Z2171,Z2171⟩,⟨Z3351,Z6542,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),(R Z4394 u112 112),Z7218,(R u4 Z557 4)⟩,⟨(R Z1471 u61 61),Z5059,(R Z7792 u46 46),(R Z1471 u61 61)⟩,⟨Z2342,(R Z5856 u127 127),Z2342,Z2342⟩,⟨Z3575,(R Z6732 u77 77),Z3575,Z3575⟩⟩,⟨⟨(R Z757 u77 77),(R Z4690 u127 127),(R (R Z7340 u47 47) u77 77),(R Z757 u77 77)⟩,⟨Z1746,Z5223,Z1746,Z1746⟩,⟨(R Z2691 u60 60),(R Z6158 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3776,(R (R Z6835 u46 46) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4026 u78 78),Z6995,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4852 u78 78) u103 103) u112 112),(R Z7470 u46 46),(R u117 Z1067 117)⟩,⟨Z1974,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1974,Z1974⟩,⟨(R u121 Z2936 121),Z6412,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4206,(R Z7126 u92 92),(R u68 Z366 68)⟩,⟨Z1195,(R (R Z4962 u91 91) u120 120),(R Z7669 u46 46),Z1195⟩,⟨(R Z2215 u47 47),(R (R Z5692 u112 112) u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3388,Z6582,Z3388,Z3388⟩⟩,⟨⟨Z605,Z4490,Z7249,Z605⟩,⟨(R u90 Z1531 90),(R (R Z5095 u91 91) u112 112),(R (R Z7843 u46 46) u47 47),(R u90 Z1531 90)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z5990,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3609,Z6750,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R Z4742 u78 78),(R Z7364 u77 77),(R u1 Z814 1)⟩,⟨Z1789,(R Z5262 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6206,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3823,(R Z6879 u46 46),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z6915,(R u65 Z24 65)⟩,⟨Z917,(R Z4770 u78 78),(R Z7407 u46 46),Z917⟩,⟨(R u68 Z1848 68),(R Z5303 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6270 u77 77),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z228,Z4087,(R Z7053 u77 77),Z228⟩,⟨Z1114,(R Z4878 u78 78),(R (R Z7561 u46 46) u47 47),Z1114⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5537 u103 103),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6474,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4326 u91 91) u103 103),(R Z7170 u47 47),(R Z461 u26 26)⟩,⟨(R u90 Z1319 90),(R Z5006 u103 103),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u90 Z1319 90)⟩,⟨Z2241,(R Z5764 u120 120),Z2241,Z2241⟩,⟨Z3456,(R Z6642 u47 47),Z3456,Z3456⟩⟩,⟨⟨Z706,(R Z4564 u112 112),(R Z7290 u47 47),Z706⟩,⟨(R u96 Z1635 96),(R Z5150 u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2598,(R Z6058 u92 92),Z2598,Z2598⟩,⟨Z3682,Z6780,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3981 u78 78),Z6933,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4805 u78 78) u91 91),(R Z7434 u92 92),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R (R Z5447 u91 91) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),Z6320,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z4129 u91 91),Z7072,Z281⟩,⟨Z1134,Z4909,(R Z7586 u92 92),Z1134⟩,⟨(R u121 Z2125 121),(R Z5566 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6516 u92 92),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4367 u91 91) u127 127),Z7192,Z526⟩,⟨Z1367,Z5030,(R (R Z7763 u46 46) u47 47),Z1367⟩,⟨(R u124 Z2282 124),(R Z5818 u112 112),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3503,(R (R Z6690 u46 46) u47 47),Z3503,Z3503⟩⟩,⟨⟨Z739,(R Z4648 u127 127),(R (R Z7321 u77 77) u92 92),Z739⟩,⟨(R u65 Z1698 65),(R Z5186 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6118,Z2658,Z2658⟩,⟨Z3732,Z6813,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4011 u78 78),(R Z6967 u46 46),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R (R Z4838 u78 78) u103 103),Z7455,(R u53 Z1027 53)⟩,⟨Z1962,(R (R Z5474 u91 91) u112 112),Z1962,Z1962⟩,⟨(R u57 Z2914 57),Z6366,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4171,Z7108,(R u4 Z335 4)⟩,⟨Z1172,Z4931,(R (R Z7640 u47 47) u92 92),Z1172⟩,⟨Z2180,(R (R Z5659 u103 103) u120 120),Z2180,Z2180⟩,⟨Z3357,Z6550,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),Z4401,(R Z7223 u46 46),(R u4 Z564 4)⟩,⟨(R Z1496 u77 77),Z5065,(R Z7804 u46 46),(R Z1496 u77 77)⟩,⟨(R Z2347 u77 77),Z5954,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3583,Z6736,Z3583,Z3583⟩⟩,⟨⟨Z762,(R Z4696 u120 120),(R (R Z7348 u77 77) u92 92),Z762⟩,⟨Z1755,(R Z5228 u112 112),Z1755,Z1755⟩,⟨(R u124 Z2701 124),(R Z6172 u77 77),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3786,Z6843,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4032 u78 78),Z7003,(R u68 Z169 68)⟩,⟨Z1077,(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z7476 u47 47),Z1077⟩,⟨(R Z1998 u47 47),(R (R Z5498 u91 91) u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2940 121),Z6426,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4224,Z7132,(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),Z4970,(R Z7679 u47 47),(R Z1208 u32 32)⟩,⟨Z2221,(R (R Z5716 u103 103) u127 127),Z2221,Z2221⟩,⟨Z3415,(R Z6590 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4510 u127 127),(R Z7254 u47 47),Z621⟩,⟨Z1565,(R (R Z5101 u91 91) u127 127),Z1565,Z1565⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6006,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3633,Z6755,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4747 u78 78) u120 120),(R Z7368 u77 77),(R u65 Z851 65)⟩,⟨(R Z1813 u103 103),Z5268,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),(R Z6220 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3829,Z6891,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3837,Z6902,(R u1 Z10 1)⟩,⟨Z887,(R Z4756 u78 78),(R (R Z7379 u46 46) u77 77),Z887⟩,⟨Z1818,Z5277,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R Z6236 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4046 u78 78) u127 127),(R Z7018 u46 46),(R u68 Z174 68)⟩,⟨Z1088,(R Z4863 u78 78),(R Z7484 u46 46),Z1088⟩,⟨Z2032,Z5522,Z2032,Z2032⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6440 u47 47),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z387,(R Z4240 u120 120),Z7140,Z387⟩,⟨(R u96 Z1216 96),(R Z4975 u120 120),(R (R Z7693 u46 46) u92 92),(R u96 Z1216 96)⟩,⟨Z2226,(R (R Z5724 u103 103) u127 127),Z2226,Z2226⟩,⟨Z3424,Z6608,Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4524 u103 103),Z7263,Z657⟩,⟨Z1570,(R Z5108 u112 112),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6020 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3642,(R Z6764 u77 77),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R (R Z6921 u77 77) u92 92),(R u65 Z30 65)⟩,⟨Z941,(R Z4776 u78 78),(R Z7419 u46 46),Z941⟩,⟨(R u68 Z1859 68),(R Z5421 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6284 u47 47) u77 77),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z251,Z4101,(R Z7058 u77 77),Z251⟩,⟨Z1119,(R (R (R Z4885 u78 78) u112 112) u120 120),Z7572,Z1119⟩,⟨(R (R Z2082 u112 112) u120 120),Z5545,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3086 124),(R Z6484 u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4338 u91 91),(R Z7178 u77 77),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z5014 u112 112),Z7735,(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R Z2263 u60 60),(R Z5775 u120 120),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3471,(R Z6658 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z713,(R Z4588 u127 127),(R Z7297 u77 77),Z713⟩,⟨(R u96 Z1646 96),(R Z5161 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2608 u122 122),Z6074,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3707,Z6785,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3990 u78 78) u91 91),Z6938,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R (R Z7441 u47 47) u92 92),(R u4 Z987 4)⟩,⟨Z1928,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1928,Z1928⟩,⟨(R u53 Z2821 53),Z6332,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4142,(R Z7079 u47 47),Z304⟩,⟨Z1151,Z4915,(R Z7594 u47 47),Z1151⟩,⟨Z2151,(R Z5573 u120 120),Z2151,Z2151⟩,⟨Z3317,(R Z6526 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z544 u91 91),(R Z4379 u103 103),(R Z7198 u46 46),(R Z544 u91 91)⟩,⟨Z1447,(R (R Z5041 u112 112) u127 127),(R Z7778 u46 46),Z1447⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5834 u120 120) u127 127),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3540,Z6716,Z3540,Z3540⟩⟩,⟨⟨Z750,(R (R Z4660 u112 112) u120 120),(R (R Z7328 u46 46) u77 77),Z750⟩,⟨Z1726,(R Z5212 u91 91),Z1726,Z1726⟩,⟨Z2665,Z6130,Z2665,Z2665⟩,⟨Z3741,Z6824,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4016 u78 78),Z6977,(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R Z4843 u78 78),Z7461,(R u117 Z1053 117)⟩,⟨Z1967,(R (R Z5481 u91 91) u112 112),Z1967,Z1967⟩,⟨(R u57 Z2921 57),(R Z6386 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4187 u127 127),(R Z7115 u47 47),(R u4 Z346 4)⟩,⟨Z1178,(R (R Z4955 u91 91) u103 103),(R Z7648 u46 46),Z1178⟩,⟨(R Z2188 u122 122),(R Z5671 u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3376,(R Z6557 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z583 68),(R Z4417 u127 127),(R Z7234 u46 46),(R u68 Z583 68)⟩,⟨Z1508,(R Z5072 u127 127),(R Z7823 u46 46),Z1508⟩,⟨(R (R Z2399 u78 78) u126 126),(R Z5966 u77 77),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3591,Z6742,Z3591,Z3591⟩⟩,⟨⟨Z780,(R (R Z4720 u120 120) u127 127),(R Z7356 u77 77),Z780⟩,⟨Z1764,(R Z5247 u103 103),Z1764,Z1764⟩,⟨(R u53 Z2722 53),Z6184,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3794,(R Z6852 u46 46),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z6907,(R u1 Z14 1)⟩,⟨Z897,(R Z4760 u78 78),(R (R (R Z7392 u46 46) u47 47) u77 77),Z897⟩,⟨(R u4 Z1828 4),(R Z5291 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R (R Z6250 u77 77) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4062 u91 91),Z7038,(R u1 Z186 1)⟩,⟨Z1100,(R (R Z4869 u78 78) u112 112),Z7506,Z1100⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨Z2999,Z6454,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),(R Z4252 u127 127),(R Z7149 u47 47),(R u65 Z415 65)⟩,⟨Z1235,(R Z4995 u112 112),(R Z7700 u92 92),Z1235⟩,⟨Z2234,(R (R (R Z5737 u103 103) u112 112) u127 127),Z2234,Z2234⟩,⟨Z3430,(R Z6618 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z664,(R Z4534 u103 103),(R Z7275 u47 47),Z664⟩,⟨(R Z1576 u32 32),(R Z5114 u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6038 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,(R Z6769 u77 77),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3959 u120 120),(R Z6925 u77 77),(R u65 Z34 65)⟩,⟨Z966,(R (R Z4780 u78 78) u120 120),Z7425,Z966⟩,⟨(R u68 Z1864 68),(R Z5425 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),Z6302,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z264,(R Z4108 u120 120),(R (R Z7064 u46 46) u77 77),Z264⟩,⟨Z1124,(R (R Z4893 u78 78) u127 127),(R Z7578 u92 92),Z1124⟩,⟨(R u57 Z2095 57),(R Z5552 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6496 u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z503,(R Z4346 u91 91),(R Z7183 u77 77),Z503⟩,⟨Z1346,(R Z5020 u127 127),Z7743,Z1346⟩,⟨(R Z2267 u60 60),(R Z5796 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3489,(R Z6664 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z722,(R Z4606 u120 120),(R Z7301 u77 77),Z722⟩,⟨(R u96 (R Z1653 u92 92) 96),(R Z5173 u112 112),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2623,(R Z6088 u46 46),Z2623,Z2623⟩,⟨Z3718,(R Z6790 u47 47),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4003 u78 78),(R Z6942 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4817 u78 78),Z7447,(R u68 Z1002 68)⟩,⟨(R Z1948 u46 46),(R (R (R Z5463 u91 91) u103 103) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2866,(R Z6340 u47 47),Z2866,Z2866⟩⟩,⟨⟨Z321,Z4158,Z7090,Z321⟩,⟨Z1155,(R Z4922 u91 91),(R Z7601 u46 46),Z1155⟩,⟨Z2163,(R (R Z5583 u120 120) u127 127),Z2163,Z2163⟩,⟨Z3337,Z6538,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z551 4),Z4388,(R Z7212 u47 47),(R u4 Z551 4)⟩,⟨Z1461,(R Z5047 u120 120),(R Z7787 u46 46),Z1461⟩,⟨Z2323,(R (R Z5846 u112 112) u127 127),Z2323,Z2323⟩,⟨Z3547,Z6726,Z3547,Z3547⟩⟩,⟨⟨(R Z754 u77 77),(R Z4678 u120 120),(R Z7335 u77 77),(R Z754 u77 77)⟩,⟨Z1736,(R Z5217 u91 91),Z1736,Z1736⟩,⟨Z2670,Z6150,Z2670,Z2670⟩,⟨Z3761,(R Z6830 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4023 u78 78) u112 112),(R Z6983 u92 92),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z4849 u78 78) u103 103),Z7466,(R u117 Z1062 117)⟩,⟨Z1971,(R (R Z5487 u91 91) u127 127),Z1971,Z1971⟩,⟨(R u57 Z2928 57),(R Z6406 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4198,(R Z7123 u92 92),(R u4 Z353 4)⟩,⟨Z1182,(R (R Z4959 u91 91) u112 112),(R Z7657 u47 47),Z1182⟩,⟨Z2204,(R Z5679 u127 127),Z2204,Z2204⟩,⟨Z3384,Z6570,Z3384,Z3384⟩⟩,⟨⟨Z600,(R Z4470 u103 103),(R Z7243 u92 92),Z600⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5092 u91 91),Z7835,(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R Z2449 u103 103) u112 112),Z5982,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3596,Z6746,Z3596,Z3596⟩⟩,⟨⟨(R u96 Z790 96),(R Z4739 u78 78),(R Z7360 u77 77),(R u96 Z790 96)⟩,⟨Z1782,Z5252,Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z6194,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3801,(R Z6874 u46 46),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z6912,(R u65 Z21 65)⟩,⟨(R u90 Z905 90),(R (R Z4764 u78 78) u120 120),Z7401,(R u90 Z905 90)⟩,⟨(R u4 Z1836 4),(R (R Z5297 u112 112) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z6260 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4080 u103 103),Z7044,(R u65 Z213 65)⟩,⟨Z1108,(R (R Z4875 u78 78) u127 127),Z7540,Z1108⟩,⟨Z2050,(R Z5533 u103 103),Z2050,Z2050⟩,⟨(R u57 Z3013 57),Z6466,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u91 91),(R Z7164 u47 47),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5002 u103 103),(R (R Z7720 u47 47) u92 92),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2238,(R (R (R Z5749 u103 103) u120 120) u127 127),Z2238,Z2238⟩,⟨Z3446,Z6634,Z3446,Z3446⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4550 u103 103) u127 127),(R Z7283 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1587 96),(R Z5142 u103 103),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2581,Z6046,Z2581,Z2581⟩,⟨Z3675,(R (R Z6775 u46 46) u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3976 u78 78),(R (R Z6929 u47 47) u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z7430 u46 46),Z970⟩,⟨(R u53 Z1879 53),(R (R Z5443 u91 91) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z6310,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R Z4120 u127 127),Z7069,Z277⟩,⟨Z1128,Z4904,(R Z7582 u92 92),Z1128⟩,⟨(R u121 Z2119 121),Z5561,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6510 u92 92),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4356 u91 91) u120 120),Z7189,Z515⟩,⟨Z1353,(R Z5025 u120 120),(R Z7756 u47 47),Z1353⟩,⟨Z2272,(R Z5803 u120 120),Z2272,Z2272⟩,⟨Z3498,(R Z6678 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z736,(R Z4634 u120 120),(R Z7305 u77 77),Z736⟩,⟨(R u65 Z1689 65),(R Z5179 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6106 u77 77),Z2645,Z2645⟩,⟨Z3727,(R Z6802 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4008 u78 78) u103 103),Z6961,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z4821 u78 78),Z7451,(R u68 Z1015 68)⟩,⟨Z1957,(R (R Z5469 u91 91) u120 120),Z1957,Z1957⟩,⟨(R Z2881 u64 64),(R Z6358 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z332 u103 103),Z4168,Z7097,(R Z332 u103 103)⟩,⟨Z1165,Z4928,(R Z7633 u92 92),Z1165⟩,⟨Z2173,(R (R Z5656 u103 103) u112 112),Z2173,Z2173⟩,⟨Z3352,Z6545,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),(R Z4396 u112 112),Z7220,(R u4 Z560 4)⟩,⟨(R Z1472 u61 61),Z5061,Z7797,(R Z1472 u61 61)⟩,⟨(R Z2344 u77 77),(R (R Z5859 u120 120) u127 127),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3579,Z6733,Z3579,Z3579⟩⟩,⟨⟨Z758,(R Z4692 u127 127),(R (R Z7343 u77 77) u92 92),Z758⟩,⟨Z1749,Z5225,Z1749,Z1749⟩,⟨(R Z2692 u60 60),(R Z6160 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3778,(R (R Z6836 u47 47) u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4027 u78 78),Z6996,(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R Z4853 u78 78) u103 103),Z7472,(R u117 Z1069 117)⟩,⟨Z1975,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2937 121),Z6414,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4214,Z7128,(R u68 Z367 68)⟩,⟨Z1198,(R (R Z4965 u91 91) u127 127),(R Z7674 u46 46),Z1198⟩,⟨Z2216,(R Z5698 u120 120),Z2216,Z2216⟩,⟨Z3390,Z6584,Z3390,Z3390⟩⟩,⟨⟨Z609,Z4493,Z7251,Z609⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z5096 u91 91),(R Z7844 u46 46),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2472,Z5994,Z2472,Z2472⟩,⟨Z3613,Z6751,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z4743 u78 78),(R Z7365 u77 77),(R u65 Z840 65)⟩,⟨Z1793,(R Z5263 u103 103),Z1793,Z1793⟩,⟨(R u53 Z2735 53),Z6210,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3826,(R Z6885 u77 77),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R Z6917 u77 77),(R u65 Z25 65)⟩,⟨Z922,(R Z4772 u78 78),(R Z7412 u92 92),Z922⟩,⟨(R u68 Z1851 68),(R Z5306 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R Z6274 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z243,Z4088,(R Z7054 u77 77),Z243⟩,⟨Z1115,(R (R Z4879 u78 78) u120 120),(R Z7562 u46 46),Z1115⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5538 u103 103) u120 120),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6476,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z462,(R (R Z4327 u91 91) u103 103),(R Z7173 u77 77),Z462⟩,⟨(R u90 Z1320 90),(R Z5007 u103 103),(R (R Z7728 u46 46) u92 92),(R u90 Z1320 90)⟩,⟨Z2242,(R Z5767 u127 127),Z2242,Z2242⟩,⟨Z3465,(R Z6644 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z707,Z4566,(R Z7293 u77 77),Z707⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5151,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2599,Z6061,Z2599,Z2599⟩,⟨Z3683,Z6781,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3982 u78 78),Z6934,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7435 u92 92),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R Z5448 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),Z6322,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z291,(R Z4130 u91 91),Z7073,Z291⟩,⟨Z1135,(R Z4910 u103 103),Z7588,Z1135⟩,⟨(R u121 Z2126 121),(R Z5567 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6518 u46 46) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4368 u91 91) u127 127),Z7193,Z532⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5032 u120 120),(R Z7764 u46 46),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u124 Z2284 124),(R (R Z5819 u112 112) u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3505,(R (R Z6692 u46 46) u47 47),Z3505,Z3505⟩⟩,⟨⟨Z740,(R Z4650 u112 112),(R Z7322 u77 77),Z740⟩,⟨(R u65 Z1700 65),(R (R Z5189 u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6121,Z2659,Z2659⟩,⟨Z3733,(R Z6814 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4012 u78 78),(R Z6968 u47 47),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4839 u78 78),Z7456,(R u53 Z1032 53)⟩,⟨Z1963,(R Z5475 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2916 57),Z6370,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u120 120),Z7109,(R u4 Z339 4)⟩,⟨Z1174,Z4932,(R Z7641 u92 92),Z1174⟩,⟨(R Z2183 u122 122),(R (R Z5662 u103 103) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3359,Z6552,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),Z4403,(R Z7224 u47 47),(R u4 Z566 4)⟩,⟨(R Z1497 u77 77),(R Z5066 u112 112),(R (R Z7812 u46 46) u47 47),(R Z1497 u77 77)⟩,⟨Z2379,Z5957,Z2379,Z2379⟩,⟨Z3585,(R Z6737 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z767,(R Z4705 u127 127),(R (R (R Z7349 u46 46) u77 77) u92 92),Z767⟩,⟨Z1760,Z5229,Z1760,Z1760⟩,⟨(R u124 Z2706 124),Z6174,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3787,(R Z6844 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4034 u78 78) u120 120),Z7004,(R u68 Z170 68)⟩,⟨Z1078,(R Z4859 u78 78),Z7477,Z1078⟩,⟨(R Z2001 u47 47),(R (R Z5499 u91 91) u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2941 121),Z6430,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4228 u112 112),(R Z7133 u46 46),(R u68 Z377 68)⟩,⟨Z1209,Z4971,(R (R Z7682 u46 46) u47 47),Z1209⟩,⟨Z2222,(R (R Z5718 u103 103) u112 112),Z2222,Z2222⟩,⟨Z3417,(R Z6592 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z625,(R Z4513 u103 103),Z7259,Z625⟩,⟨Z1566,Z5103,Z1566,Z1566⟩,⟨Z2507,Z6010,Z2507,Z2507⟩,⟨Z3635,Z6758,Z3635,Z3635⟩⟩,⟨⟨Z859,(R (R Z4750 u78 78) u127 127),(R Z7370 u77 77),Z859⟩,⟨(R Z1814 u103 103),Z5269,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6222 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3830,Z6892,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,Z6904,(R u1 Z11 1)⟩,⟨(R Z888 u26 26),(R (R Z4757 u78 78) u103 103),(R Z7383 u77 77),(R Z888 u26 26)⟩,⟨(R u4 Z1822 4),(R Z5278 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z6238 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,(R (R Z4047 u78 78) u127 127),(R Z7023 u46 46),Z175⟩,⟨Z1090,(R (R Z4864 u78 78) u120 120),(R Z7486 u47 47),Z1090⟩,⟨Z2033,Z5523,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6442,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4249 u127 127),(R Z7141 u46 46),(R u1 Z389 1)⟩,⟨(R u96 Z1219 96),(R Z4978 u127 127),(R (R Z7694 u47 47) u92 92),(R u96 Z1219 96)⟩,⟨Z2228,(R Z5727 u103 103),Z2228,Z2228⟩,⟨Z3425,Z6610,Z3425,Z3425⟩⟩,⟨⟨Z658,(R (R Z4528 u103 103) u112 112),(R Z7269 u47 47),Z658⟩,⟨Z1571,Z5109,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6022,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3644,(R Z6766 u77 77),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z6922 u77 77),(R u65 Z31 65)⟩,⟨Z950,(R (R Z4777 u78 78) u112 112),Z7421,Z950⟩,⟨(R u68 Z1860 68),(R Z5422 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6286 u77 77),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z254,Z4103,(R Z7059 u77 77),Z254⟩,⟨Z1121,(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z7574 u46 46),Z1121⟩,⟨Z2083,Z5546,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6486,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4340 u91 91),(R Z7179 u77 77),(R u90 Z482 90)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5015,(R Z7737 u46 46),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2264,(R Z5779 u120 120),Z2264,Z2264⟩,⟨Z3472,(R Z6660 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z716,(R Z4594 u112 112),(R Z7298 u77 77),Z716⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5166,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2610 u122 122),Z6078,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3710,Z6787,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3992 u78 78) u91 91),Z6939,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4814 u78 78),(R Z7442 u92 92),(R u4 Z989 4)⟩,⟨Z1937,(R (R Z5458 u91 91) u103 103),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R Z6334 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z306,Z4143,Z7080,Z306⟩,⟨Z1152,Z4916,Z7595,Z1152⟩,⟨(R Z2157 u46 46),(R Z5576 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3319,Z6533,Z3319,Z3319⟩⟩,⟨⟨(R Z545 u91 91),(R Z4380 u103 103),(R Z7199 u47 47),(R Z545 u91 91)⟩,⟨Z1449,Z5042,(R Z7783 u46 46),Z1449⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5838 u112 112),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3543,Z6718,Z3543,Z3543⟩⟩,⟨⟨Z751,(R (R Z4670 u112 112) u127 127),(R (R Z7329 u47 47) u77 77),Z751⟩,⟨Z1729,(R Z5214 u91 91),Z1729,Z1729⟩,⟨Z2666,Z6138,Z2666,Z2666⟩,⟨Z3756,(R Z6825 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4019 u78 78),(R Z6978 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z4844 u78 78),Z7462,(R u117 Z1056 117)⟩,⟨Z1968,(R Z5482 u91 91),Z1968,Z1968⟩,⟨(R u57 Z2922 57),(R Z6390 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4194 u91 91),(R Z7118 u92 92),(R u4 Z347 4)⟩,⟨Z1179,(R Z4956 u91 91),(R Z7649 u47 47),Z1179⟩,⟨Z2189,(R Z5673 u112 112),Z2189,Z2189⟩,⟨Z3378,(R Z6560 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z587 68),(R Z4418 u127 127),(R Z7235 u47 47),(R u68 Z587 68)⟩,⟨(R u62 Z1509 62),(R Z5088 u91 91),Z7825,(R u62 Z1509 62)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z5970,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3593,Z6743,Z3593,Z3593⟩⟩,⟨⟨(R Z781 u32 32),(R Z4733 u78 78),(R Z7357 u77 77),(R Z781 u32 32)⟩,⟨Z1765,Z5248,Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6186,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3795,(R Z6853 u47 47),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,Z6908,(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R (R Z4761 u78 78) u112 112),(R (R Z7393 u46 46) u77 77),(R u90 Z899 90)⟩,⟨(R u4 Z1831 4),(R Z5292 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z6253 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4064 u91 91),Z7039,(R u65 Z202 65)⟩,⟨Z1101,(R Z4870 u78 78),(R (R Z7518 u46 46) u92 92),Z1101⟩,⟨Z2044,(R Z5528 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3010 57),Z6458,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4313 u91 91),(R Z7159 u46 46),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z4996,(R (R Z7701 u46 46) u92 92),(R u57 Z1248 57)⟩,⟨Z2235,(R (R Z5742 u103 103) u127 127),Z2235,Z2235⟩,⟨Z3441,(R Z6620 u47 47),Z3441,Z3441⟩⟩,⟨⟨Z666,(R (R Z4538 u103 103) u120 120),(R Z7279 u46 46),Z666⟩,⟨(R Z1578 u32 32),Z5128,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2560,(R Z6040 u77 77),Z2560,Z2560⟩,⟨Z3651,(R Z6770 u77 77),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z3973 u78 78),(R Z6926 u77 77),Z35⟩,⟨(R Z967 u91 91),(R (R Z4783 u78 78) u127 127),Z7426,(R Z967 u91 91)⟩,⟨Z1865,(R Z5426 u91 91),Z1865,Z1865⟩,⟨(R u117 Z2789 117),(R Z6306 u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,(R Z4117 u127 127),(R (R Z7065 u47 47) u77 77),Z270⟩,⟨Z1125,(R (R Z4894 u78 78) u120 120),(R Z7579 u92 92),Z1125⟩,⟨(R u121 Z2112 121),Z5554,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6498 u92 92),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,(R Z4349 u91 91),(R (R Z7184 u46 46) u77 77),Z509⟩,⟨Z1347,Z5021,(R Z7744 u46 46),Z1347⟩,⟨(R Z2268 u60 60),(R Z5797 u112 112),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3491,Z6666,Z3491,Z3491⟩⟩,⟨⟨(R Z728 u47 47),(R Z4618 u127 127),(R Z7302 u77 77),(R Z728 u47 47)⟩,⟨Z1659,(R (R Z5174 u112 112) u120 120),Z1659,Z1659⟩,⟨Z2634,(R Z6090 u47 47),Z2634,Z2634⟩,⟨Z3719,Z6791,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4004 u78 78),(R Z6943 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4818 u78 78),Z7448,(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R Z5465 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2875,Z6342,Z2875,Z2875⟩⟩,⟨⟨Z328,(R Z4162 u112 112),(R Z7091 u46 46),Z328⟩,⟨Z1158,Z4923,(R Z7602 u47 47),Z1158⟩,⟨Z2166,(R Z5653 u103 103),Z2166,Z2166⟩,⟨Z3339,Z6540,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z554 4),Z4390,(R Z7216 u92 92),(R u4 Z554 4)⟩,⟨(R Z1469 u61 61),(R (R Z5053 u120 120) u127 127),(R Z7788 u47 47),(R Z1469 u61 61)⟩,⟨Z2326,(R (R (R Z5849 u112 112) u120 120) u127 127),Z2326,Z2326⟩,⟨Z3548,(R Z6727 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R Z755 u77 77),(R Z4679 u120 120),(R Z7337 u77 77),(R Z755 u77 77)⟩,⟨Z1743,(R (R Z5218 u91 91) u120 120),Z1743,Z1743⟩,⟨Z2673,(R Z6154 u46 46),Z2673,Z2673⟩,⟨Z3762,(R Z6833 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4024 u78 78) u112 112),(R Z6984 u92 92),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z4850 u78 78) u103 103),Z7468,(R u117 Z1064 117)⟩,⟨Z1972,(R (R Z5488 u91 91) u112 112),Z1972,Z1972⟩,⟨(R (R u57 Z2929 57) u61 61),Z6409,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z361 68),Z4199,(R (R Z7124 u46 46) u92 92),(R u68 Z361 68)⟩,⟨Z1186,(R Z4960 u91 91),Z7661,Z1186⟩,⟨(R Z2210 u47 47),(R Z5683 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3385,Z6574,Z3385,Z3385⟩⟩,⟨⟨Z602,(R Z4472 u103 103),(R (R Z7244 u46 46) u92 92),Z602⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5093 u91 91),(R (R Z7837 u46 46) u47 47),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z5986 u92 92),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3603,(R Z6748 u77 77),Z3603,Z3603⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4740 u78 78) u103 103),(R Z7362 u77 77),(R u96 Z792 96)⟩,⟨Z1787,(R Z5258 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z6198,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3803,(R Z6875 u47 47),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R Z6913 u46 46),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),(R (R Z4767 u78 78) u127 127),Z7402,(R u90 Z908 90)⟩,⟨(R u4 Z1837 4),(R Z5299 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z6262 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),Z4084,Z7047,(R u65 Z214 65)⟩,⟨Z1110,(R (R Z4876 u78 78) u112 112),Z7541,Z1110⟩,⟨Z2053,(R (R Z5535 u103 103) u112 112),Z2053,Z2053⟩,⟨(R u57 Z3014 57),Z6470,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4322 u91 91),(R (R Z7167 u46 46) u47 47),(R Z436 u77 77)⟩,⟨(R u121 Z1279 121),(R Z5003 u103 103),(R (R Z7723 u46 46) u92 92),(R u121 Z1279 121)⟩,⟨Z2239,(R Z5754 u112 112),Z2239,Z2239⟩,⟨Z3451,Z6636,Z3451,Z3451⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4551 u103 103) u127 127),(R (R Z7287 u46 46) u47 47),(R Z678 u46 46)⟩,⟨Z1593,(R (R Z5147 u103 103) u127 127),Z1593,Z1593⟩,⟨Z2582,Z6050,Z2582,Z2582⟩,⟨Z3677,(R (R Z6776 u47 47) u77 77),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3977 u78 78),(R Z6930 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4803 u78 78) u91 91),(R Z7431 u47 47),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5444 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z6314,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4122,Z7070,(R Z279 u78 78)⟩,⟨Z1129,(R Z4906 u91 91),(R Z7583 u92 92),Z1129⟩,⟨(R u121 Z2121 121),(R Z5562 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6512 u92 92),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z517,(R (R Z4365 u91 91) u127 127),Z7190,Z517⟩,⟨Z1358,(R Z5028 u127 127),(R Z7759 u46 46),Z1358⟩,⟨(R u124 Z2276 124),(R (R Z5813 u120 120) u127 127),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3500,(R Z6680 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z737,(R Z4636 u120 120),(R Z7311 u77 77),Z737⟩,⟨(R u65 Z1692 65),(R Z5182 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6110,Z2648,Z2648⟩,⟨Z3729,Z6806,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4009 u78 78),Z6965,(R u4 Z145 4)⟩,⟨(R Z1018 u92 92),(R (R Z4822 u78 78) u120 120),Z7453,(R Z1018 u92 92)⟩,⟨Z1959,(R (R Z5472 u91 91) u127 127),Z1959,Z1959⟩,⟨(R Z2883 u64 64),Z6361,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z333 u103 103),Z4169,Z7098,(R Z333 u103 103)⟩,⟨Z1167,Z4929,(R Z7634 u92 92),Z1167⟩,⟨Z2175,(R Z5657 u103 103),Z2175,Z2175⟩,⟨Z3353,Z6546,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z561 4),Z4398,Z7221,(R u4 Z561 4)⟩,⟨(R Z1473 u61 61),Z5063,Z7798,(R Z1473 u61 61)⟩,⟨(R Z2345 u77 77),(R (R Z5865 u120 120) u127 127),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3581,Z6734,Z3581,Z3581⟩⟩,⟨⟨Z759,(R Z4693 u120 120),(R (R Z7344 u77 77) u92 92),Z759⟩,⟨Z1750,Z5226,Z1750,Z1750⟩,⟨(R u124 Z2694 124),Z6162,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3780,Z6839,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4028 u78 78),(R Z6997 u46 46),(R u68 Z167 68)⟩,⟨Z1070,(R (R Z4854 u78 78) u103 103),Z7474,Z1070⟩,⟨Z1976,(R Z5494 u91 91),Z1976,Z1976⟩,⟨(R u121 Z2938 121),Z6418,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4216,Z7129,(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R Z4968 u103 103),(R Z7675 u47 47),(R Z1203 u32 32)⟩,⟨Z2217,(R (R Z5704 u120 120) u127 127),Z2217,Z2217⟩,⟨Z3412,(R Z6586 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z615,(R Z4498 u120 120),Z7252,Z615⟩,⟨Z1553,(R Z5097 u91 91),(R (R Z7849 u46 46) u47 47),Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5998,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3620,(R Z6753 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4744 u78 78) u112 112),(R (R Z7366 u46 46) u77 77),(R u65 Z843 65)⟩,⟨Z1799,(R (R Z5264 u103 103) u120 120),Z1799,Z1799⟩,⟨(R (R u53 Z2736 53) u61 61),Z6214,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3827,Z6886,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R Z6918 u77 77),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4773 u78 78) u103 103),Z7413,Z935⟩,⟨(R u68 Z1853 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R (R Z6278 u46 46) u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z248,(R Z4096 u112 112),(R Z7055 u77 77),Z248⟩,⟨Z1116,(R (R Z4882 u78 78) u127 127),(R Z7567 u92 92),Z1116⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5541 u103 103) u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z3039 121),(R Z6478 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4328 u91 91) u103 103),(R Z7175 u77 77),(R Z464 u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z5008 u103 103) u120 120),(R (R Z7730 u47 47) u92 92),(R u90 Z1322 90)⟩,⟨Z2243,(R Z5768 u112 112),Z2243,Z2243⟩,⟨Z3467,Z6646,Z3467,Z3467⟩⟩,⟨⟨Z708,Z4569,(R Z7294 u77 77),Z708⟩,⟨(R u96 Z1640 96),(R Z5153 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2602,Z6062,Z2602,Z2602⟩,⟨Z3684,(R Z6782 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3983 u78 78),(R Z6935 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4807 u78 78) u91 91),(R Z7438 u92 92),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R (R Z5450 u91 91) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),Z6326,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z301,Z4133,Z7076,Z301⟩,⟨Z1137,Z4911,Z7589,Z1137⟩,⟨(R u121 Z2128 121),(R (R Z5568 u112 112) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6520 u46 46) u92 92),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4374,Z7195,(R Z540 u91 91)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R Z5035 u127 127),(R Z7766 u47 47),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R Z2290 u112 112),(R (R Z5822 u112 112) u127 127),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3527,(R Z6694 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z741,(R Z4653 u112 112),(R Z7323 u77 77),Z741⟩,⟨Z1706,(R Z5208 u91 91),Z1706,Z1706⟩,⟨Z2660,Z6122,Z2660,Z2660⟩,⟨Z3735,Z6819,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4013 u78 78),Z6972,(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),(R Z4840 u78 78),(R Z7457 u46 46),(R u53 Z1036 53)⟩,⟨Z1964,(R Z5476 u91 91),Z1964,Z1964⟩,⟨(R u57 Z2917 57),Z6374,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4175 u120 120),Z7110,(R u4 Z340 4)⟩,⟨Z1175,(R Z4933 u120 120),Z7643,Z1175⟩,⟨(R Z2185 u122 122),Z5666,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3372,(R Z6553 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z574 68),(R Z4406 u120 120),Z7225,(R u68 Z574 68)⟩,⟨(R Z1498 u77 77),Z5067,Z7818,(R Z1498 u77 77)⟩,⟨(R (R Z2395 u112 112) u126 126),Z5958,(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩,⟨Z3586,Z6738,Z3586,Z3586⟩⟩,⟨⟨Z771,(R Z4708 u127 127),(R (R (R Z7350 u47 47) u77 77) u92 92),Z771⟩,⟨Z1761,Z5230,Z1761,Z1761⟩,⟨(R u124 Z2707 124),Z6176,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3789,(R Z6845 u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4035 u78 78) u120 120),(R Z7005 u46 46),(R u68 Z171 68)⟩,⟨Z1079,(R Z4860 u78 78),(R Z7479 u46 46),Z1079⟩,⟨(R Z2002 u47 47),(R (R Z5502 u91 91) u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2942 121),(R Z6434 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4230,(R Z7134 u47 47),(R u68 Z378 68)⟩,⟨(R u96 Z1210 96),(R Z4972 u112 112),(R Z7688 u92 92),(R u96 Z1210 96)⟩,⟨Z2223,(R Z5719 u103 103),Z2223,Z2223⟩,⟨Z3418,Z6594,Z3418,Z3418⟩⟩,⟨⟨Z653,(R Z4514 u103 103),Z7260,Z653⟩,⟨Z1567,(R Z5104 u103 103),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6014 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3637,Z6759,Z3637,Z3637⟩⟩,⟨⟨Z864,(R Z4751 u78 78),(R Z7371 u77 77),Z864⟩,⟨Z1815,(R Z5270 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z6224 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3831,(R Z6897 u46 46),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36764 ok36764)
