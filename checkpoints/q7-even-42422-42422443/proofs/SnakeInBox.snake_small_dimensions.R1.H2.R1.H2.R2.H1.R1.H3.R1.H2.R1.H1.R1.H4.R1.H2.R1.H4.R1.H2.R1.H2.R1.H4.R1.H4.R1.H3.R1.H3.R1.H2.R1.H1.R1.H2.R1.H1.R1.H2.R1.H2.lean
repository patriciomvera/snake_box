import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s40584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260685) (lf 6789140497428692369440) (lf 90117)) (node (lf 88255274414894044026257412) (lf 8486313016404165951532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1423205656064065580) (lf 9372081016405773746266) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 68725987057755) (lf 7231790287708884205582) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1384601) (lf 3227973) (lf 1153024869706203172) (lf 1384601)) (node (lf 26941055131661) (lf 1144009971320356910) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777987) (lf 1022425977131155478) (lf 15503777987) (lf 15503777987)) (node (lf 6913040457) (lf 140747018584078) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812127763) (lf 3506547) (lf 1153029269094957112) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 1144014369366933558) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 13624729743) (lf 1130517868027969592) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 936830092662407188) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698373275) (lf 819207) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091763) (lf 15435956326) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 7969660049559096819724) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 7969840199041750106134) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204357) (lf 3522847) (lf 792721501521838112) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 918828890037256236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216705583) (lf 1022405085738827788) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1153003977508569102) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624369291) (lf 3342673) (lf 1153025969352065062) (lf 13624369291)) (node (lf 130304007577765) (lf 139650057355316) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 792721501991600160) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 6051252713483388846100) (lf 892971) (lf 892971))) (node (node (lf 10182981059645284720644) (lf 3539325) (lf 882808887232200764) (lf 10182981059645284720644)) (node (lf 12550840499) (lf 981886980865081402) (lf 12550840499) (lf 12550840499)) (node (lf 12396716473473078755344) (lf 140752723623998) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 679987) (lf 1153006177068728342) (lf 679987) (lf 679987))) (node (node (lf 103364428988556) (lf 17046741118) (lf 103364428988556) (lf 103364428988556)) (node (lf 9076653869361651925142) (lf 981896876469731404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 6493974566855176880140) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 936831192174034966) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3457325) (lf 7231979448788838760480) (lf 1155205)) (node (lf 2751782949) (lf 837765194913890350) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 1022407284896333838) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 720654012013346830) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 96216999387275) (lf 3440987) (lf 7969840213335401267248) (lf 96216999387275)) (node (lf 34637904994343) (lf 98963563511860) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504387) (lf 1022408385884373028) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 1153012774004375572) (lf 1958059) (lf 1958059))) (node (node (lf 7896026202252887867526) (lf 94565516541959) (lf 972881979291402302) (lf 7896026202252887867526)) (node (lf 33538661720085) (lf 14227898452) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 124808529166416) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 7231862349700968775702) (lf 1728691) (lf 1728691))) (node (node (lf 6375563279) (lf 117656670470230) (lf 6375563279) (lf 6375563279)) (node (lf 101717040857256) (lf 1008922871475208276) (lf 101717040857256) (lf 101717040857256)) (node (lf 103972048137830297584074776) (lf 6789194529629104635916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 115457101795695841518534718) (lf 1153009475872096282) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3277113) (lf 972865486751203360) (lf 335889)) (node (lf 828759099802173604) (lf 963865985285799982) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117111747289283) (lf 1022413882368851988) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 846754801579950094) (lf 1859779) (lf 1859779))) (node (node (lf 82209907429036952849072140) (lf 3506533) (lf 1153035865627951152) (lf 82209907429036952849072140)) (node (lf 105015105904783) (lf 126456051843126) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 1022418282294476848) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 7231970434992514236436) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393367) (lf 12483354682) (lf 108857960136774) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 126458467762266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 17180680286) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554908508340) (lf 792716003963699222) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1335331) (lf 139647037456496) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 1035945568885309526) (lf 103916399583387) (lf 103916399583387)) (node (lf 52233044189211) (lf 7674728317161321299980) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249042656) (lf 828747000140202010) (lf 17249042656) (lf 17249042656))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 738678306127511584) (lf 90119)) (node (lf 99517413499043) (lf 116559775957036) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685107373) (lf 1035951067114553440) (lf 12685107373) (lf 12685107373)) (node (lf 53332555767885) (lf 5682272792713718054926) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 1138699) (lf 3162439) (lf 1153035864822644772) (lf 1138699)) (node (lf 33538393350157) (lf 819754096281436212) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 124804636835862) (lf 1646665) (lf 1646665)) (node (lf 8121098341) (lf 6789077440436839301140) (lf 8121098341) (lf 8121098341))) (node (node (lf 14161191059) (lf 3408249) (lf 936849883737489464) (lf 14161191059)) (node (lf 797232803100295312) (lf 119859250413626) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074081079438) (lf 101161714303032) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194609) (lf 81370169442324) (lf 7584194609) (lf 7584194609))) (node (node (lf 12684894363) (lf 15436144742) (lf 12684894363) (lf 12684894363)) (node (lf 135802505339063) (lf 983152) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775721031) (lf 5903633720499123699724) (lf 52232775721031) (lf 52232775721031)) (node (lf 8120901689) (lf 7674701301061115166742) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1597575) (lf 3178789) (lf 7674674284960909033504) (lf 1597575)) (node (lf 127005338443943) (lf 9298140892434703007788) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341879) (lf 1022420478901846028) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 7010456380421731205134) (lf 1843297) (lf 1843297))) (node (node (lf 9887797105876965343236) (lf 3490133) (lf 140748629180454) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 954862083760619572) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564335817) (lf 1022421579755667488) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 7010483405318030360596) (lf 909355) (lf 909355))) (node (node (lf 14295441557) (lf 3441023) (lf 7969930291925018607676) (lf 14295441557)) (node (lf 12282388643) (lf 117661435084876) (lf 12282388643) (lf 12282388643)) (node (lf 15101206733) (lf 124807723843652) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 6789122477532624715798) (lf 2007267) (lf 2007267))) (node (node (lf 4228128795) (lf 112157702848519) (lf 4228128795) (lf 4228128795)) (node (lf 1515577) (lf 9298167931624653324364) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 7305631306099873546252) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852565098911132447113276) (lf 1153040261929697302) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3244337) (lf 7674728328156437577760) (lf 122887)) (node (lf 3288670245) (lf 116559910174766) (lf 3288670245) (lf 3288670245)) (node (lf 13624729795) (lf 1022425976594284558) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 1153012773601722382) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 783705509597364358) (lf 3195229) (lf 855780692532379696) (lf 783705509597364358)) (node (lf 34637770711055) (lf 9371981916323250487348) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 1022424878559035428) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 7305703368091958116372) (lf 2056363) (lf 2056363))) (node (node (lf 1677910037) (lf 95665565057031) (lf 936856480807256132) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 138552693194836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 118753900331096) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 6936723451720333836310) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375858199) (lf 119855827943514) (lf 6375858199) (lf 6375858199)) (node (lf 101716906541208) (lf 1035944469373681748) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764505) (lf 7969786150348663422988) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310388927) (lf 6494001596149522546714) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 598057) (lf 3440955) (lf 140748226543648) (lf 598057)) (node (lf 11745468587) (lf 981880384332185646) (lf 11745468587) (lf 11745468587)) (node (lf 954873085387358340) (lf 1022425976996937748) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 7674728318260832927758) (lf 1892455) (lf 1892455))) (node (node (lf 14026940559) (lf 3309929) (lf 96763332231216) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 1130506872374657072) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 1153024868632461332) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877013) (lf 14228168788) (lf 1153040265822011472) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 139652607492186) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 5534662810227242549260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029098) (lf 1035945569556414550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961290) (lf 7969930265536739541004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3416479) (lf 882790195668746266) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 1153012774809681952) (lf 155659)) (node (lf 810740302977712260) (lf 11543543852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139100905971885) (lf 138546787582052) (lf 139100905971885) (lf 139100905971885)) (node (lf 12839366271999406669900) (lf 6493929531958414721038) (lf 12839366271999406669900) (lf 12839366271999406669900))) (node (node (lf 9597722763) (lf 3293511) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 598087) (lf 1022413882771505178) (lf 598087) (lf 598087)) (node (lf 8121098313) (lf 675621314140225556) (lf 8121098313) (lf 8121098313))) (node (node (lf 12013756563) (lf 3187075) (lf 972878680890736696) (lf 12013756563)) (node (lf 97318323159184) (lf 12483166266) (lf 97318323159184) (lf 97318323159184)) (node (lf 1712209) (lf 140754334187576) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 6493947550754970746902) (lf 958563) (lf 958563))) (node (node (lf 10805747853) (lf 983045) (lf 10805747853) (lf 10805747853)) (node (lf 105015642841255) (lf 17046683768) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 6936651388628737638412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 882787996645490710) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1153022670414479392) (lf 1335443)) (node (lf 127005875298467) (lf 1035922480349102124) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866543) (lf 1022435872064864268) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 1153006176531857422) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11610988683) (lf 3490135) (lf 7674674293757002055728) (lf 11610988683)) (node (lf 8707709976289488486564) (lf 963869283820683316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521035) (lf 1130517866417356832) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 720657310548230164) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 810742499852582956) (lf 972880879779774524) (lf 1237015)) (node (lf 6863008549520194945170) (lf 126457528238156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 1022431477910601798) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 6375612439) (lf 1008922871206674439) (lf 6375612439) (lf 6375612439)) (node (lf 66524279136281) (lf 8486466160781729382484) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 720652912501719052) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975676) (lf 6493974574551758274586) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1171591) (lf 3424565) (lf 7674737335355692335136) (lf 1171591)) (node (lf 401449) (lf 11677761582) (lf 401449) (lf 401449)) (node (lf 1613893) (lf 124804099981326) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 7674638246268285353998) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 3288473615) (lf 3318163) (lf 882802290296651824) (lf 3288473615)) (node (lf 97318524510351) (lf 837769593765707830) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 140754334023716) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 792714904586289172) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 954862082686615559) (lf 107758448508996) (lf 2214797333)) (node (lf 103916265447589) (lf 14362116182) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 140751984681048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 1153012774138593302) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613441822734) (lf 1035951068658057312) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 94905178124558541550665754) (lf 1135023662652325972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622493337) (lf 7674674273965792755724) (lf 123709622493337) (lf 123709622493337)) (node (lf 1153061709118554302) (lf 7231916395095520575514) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1384583) (lf 3195197) (lf 792723700545093668) (lf 1384583)) (node (lf 11745452195) (lf 1035923578652753966) (lf 11745452195) (lf 11745452195)) (node (lf 12027664485213765386246) (lf 140754333892628) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805189808295) (lf 7969930266636251168782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 3285391) (lf 1153024871048380472) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 981884781841825846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697804) (lf 124806381666352) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 7674728321559367811092) (lf 7584210991) (lf 7584210991))) (node (node (lf 7969822190145161576596) (lf 14630821978) (lf 118753564786776) (lf 7969822190145161576596)) (node (lf 31339772698647) (lf 15033368672) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 639588119074684940) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 7969822184643240591382) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013854883) (lf 9297942734051098345516) (lf 12013854883) (lf 12013854883)) (node (lf 9224227823600260169882) (lf 1135024762164019286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 1153040261258608652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 936833391197290522) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 7231916398394055458848) (lf 548883)) (node (lf 56628540203047) (lf 138550008840236) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 1022395190134030348) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 7674521152677973508110) (lf 6510338139) (lf 6510338139))) (node (node (lf 10403045515) (lf 3490125) (lf 7674674288259443916838) (lf 10403045515)) (node (lf 95119232770189) (lf 126455917625396) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 124804905271322) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 6493947549655459119124) (lf 909421) (lf 909421))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 140749837156408) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 9298077849736501100602) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 140754334220348) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 7231817313704694988822) (lf 974931) (lf 974931))) (node (node (lf 846764701211852940) (lf 16912449541) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 135802505322647) (lf 954875278705459276) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 6493947545257412608012) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 891795195900248086) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3227943) (lf 7969840204539308245024) (lf 106501)) (node (lf 8486322021408760414342) (lf 100067235512366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796044470) (lf 1022398488803180558) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332555800609) (lf 7010483402019495477262) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13758734477) (lf 3293529) (lf 7010609521500759752752) (lf 13758734477)) (node (lf 8707709976289488437388) (lf 981883682330198068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 137999447457824) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 7674584206371291693076) (lf 1941675) (lf 1941675))) (node (node (lf 84023517546404981246148614) (lf 11543085063) (lf 140750105575484) (lf 84023517546404981246148614)) (node (lf 33538930286629) (lf 139651667968076) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1022435876628267088) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 720658410059857942) (lf 2056403) (lf 2056403))) (node (node (lf 1812127759) (lf 1144030862511161428) (lf 1812127759) (lf 1812127759)) (node (lf 11511308765289616048152) (lf 8265123246295321624660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882073) (lf 7674584201973245181964) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529118) (lf 7231844337501482516506) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204807) (lf 3424567) (lf 936836689597956128) (lf 204807)) (node (lf 12416524455) (lf 138550143057966) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 1022401787740766228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214162190496) (lf 1153018271159943182) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 5435957261) (lf 3514795) (lf 1153030368069730352) (lf 5435957261)) (node (lf 131404458762415) (lf 117659958689846) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939107644646129676) (lf 1022431475763118118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 7969822183543728963604) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972959257) (lf 12214919222) (lf 936857580318883910) (lf 5972959257)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995625029) (lf 16845095004) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852433461) (lf 7231916392896497319958) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471455625232) (lf 139647037456484) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105016045559987) (lf 981902374564741206) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905540248) (lf 7674692288364302270476) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249059068) (lf 792718203121172506) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1384581) (lf 3350935) (lf 828752497564123172) (lf 1384581)) (node (lf 12550758539) (lf 1144009971320258606) (lf 12550758539) (lf 12550758539)) (node (lf 14430052551) (lf 1022418280549646358) (lf 14430052551) (lf 14430052551)) (node (lf 1108012517094375590) (lf 972855591146553358) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 3359091) (lf 7674728341350577111096) (lf 1204243)) (node (lf 62125695688721) (lf 1035927977370370102) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027415695) (lf 1022420481854636088) (lf 14027415695) (lf 14027415695)) (node (lf 17114718439) (lf 7969885233938512265236) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 15033171975) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855654) (lf 917604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070630109380) (lf 6051198665889813790732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 7010609507207108591638) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 1135026961187111002) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020317460381850) (lf 5534689832924518449166) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326217) (lf 140747823874074) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 6936714450018637217824) (lf 155653)) (node (lf 88255274414894044227608580) (lf 100067101294636) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103916399665325) (lf 1035951066443448416) (lf 103916399665325) (lf 103916399665325)) (node (lf 51133398294605) (lf 7674512145478718750734) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1646745) (lf 3260741) (lf 7674728330355460833316) (lf 1646745)) (node (lf 24741897609229) (lf 1135002771931463726) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044291) (lf 1022431474689376278) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121098343) (lf 5682272796012252938260) (lf 8121098343) (lf 8121098343))) (node (node (lf 10134659219) (lf 3539315) (lf 7674737348549831868472) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 112162668904506) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040648847) (lf 972878681226281016) (lf 16040648847) (lf 16040648847)) (node (lf 1958063) (lf 1153035863748902932) (lf 1958063) (lf 1958063))) (node (node (lf 981886983751221386) (lf 1106020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107957911) (lf 15436021862) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070629994644) (lf 666609716838957068) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577650871) (lf 846759199492243478) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1138823) (lf 3211553) (lf 792721501656055840) (lf 1138823)) (node (lf 96218610196643) (lf 963864885774172204) (lf 96218610196643) (lf 96218610196643)) (node (lf 8523341883) (lf 1022407284762116108) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 5903651735997144842254) (lf 6376087639) (lf 6376087639))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 882796792738512934) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 8043699249423435006004) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 1022413883174158368) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 6493974571253223391252) (lf 909411) (lf 909411))) (node (node (lf 12147925139) (lf 3359103) (lf 882808887366418492) (lf 12147925139)) (node (lf 12148170915) (lf 1135009369001164858) (lf 12148170915) (lf 12148170915)) (node (lf 12396716473473078722576) (lf 1022425980218163268) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 111830139851395718072385586) (lf 6051252714582900473878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103364831641740) (lf 17046683655) (lf 103364831641740) (lf 103364831641740)) (node (lf 9076626847213796245654) (lf 981896877006602316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 6789122472035066576908) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 1153035863883120662) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3522861) (lf 7674701306558673305632) (lf 1220741)) (node (lf 3288670247) (lf 837765195719196718) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 1022408384407977998) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600452128) (lf 1153009475066789902) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9731956875) (lf 3473755) (lf 846773493143404592) (lf 9731956875)) (node (lf 26941189316623) (lf 98964100382772) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504331) (lf 1022413883442593828) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 6789194534027151147028) (lf 1859787) (lf 1859787))) (node (node (lf 963870386017198214) (lf 94566053412871) (lf 1153040264614051902) (lf 963870386017198214)) (node (lf 93091568025198314593337380) (lf 126458065109076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 138002668699728) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 7674584207470803320854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375858203) (lf 117654455762951) (lf 6375858203) (lf 6375858203)) (node (lf 101717040857240) (lf 8486511196778003169364) (lf 101717040857240) (lf 101717040857240)) (node (lf 103972048137830297449857048) (lf 6936768482219049484300) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304358953199) (lf 6493992588950267789338) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 598033) (lf 3309881) (lf 1153040262600785952) (lf 598033)) (node (lf 3154485291) (lf 9298122879135705120814) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 1022418280415428628) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 1153024868229808142) (lf 1859747) (lf 1859747))) (node (node (lf 9731956877) (lf 3408231) (lf 972874282710007856) (lf 9731956877)) (node (lf 105015105872015) (lf 12214730806) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 846773493613166640) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 7674692292762348781588) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877015) (lf 963872583764852794) (lf 140750776680518) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 14630649946) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 17181728862) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 792716004097916950) (lf 2023543) (lf 2023543))) (node (node (lf 2617548835) (lf 139646433427463) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 117655261184086) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 882782499087351820) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 1153022670011826202) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 1153011675298037792) (lf 155655)) (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 126451354222692) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057749) (lf 5903633721598635327502) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1006739467) (lf 3211591) (lf 972867685774458916) (lf 1006739467)) (node (lf 33538124849165) (lf 102266661453876) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 124804636852246) (lf 4899528773) (lf 4899528773)) (node (lf 7584129097) (lf 6936651393026784149524) (lf 7584129097) (lf 7584129097))) (node (node (lf 10403111059) (lf 3424633) (lf 936849883871707192) (lf 10403111059)) (node (lf 97318457409704) (lf 123157785346106) (lf 97318457409704) (lf 97318457409704)) (node (lf 130855844003982) (lf 140749837197368) (lf 130855844003982) (lf 130855844003982)) (node (lf 7583965233) (lf 140747421220884) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403094669) (lf 1089648) (lf 10403094669) (lf 10403094669)) (node (lf 101717107859607) (lf 16912449648) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 6051207673089068548108) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466033208) (lf 855766398881218582) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 3195173) (lf 7969822190140798730272) (lf 1204363)) (node (lf 127005875314855) (lf 1035922479141126188) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341871) (lf 1022424876948422668) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051161) (lf 7231817309306648477710) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 140748629196838) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 954862084565925940) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1022424878290599968) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 7674566191972782178324) (lf 811083) (lf 811083))) (node (node (lf 117110136316053) (lf 3473791) (lf 936852082760745020) (lf 117110136316053)) (node (lf 12282388627) (lf 119860458373196) (lf 12282388627) (lf 12282388627)) (node (lf 14027432081) (lf 124807723860036) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 6936696430122569564182) (lf 2007251) (lf 2007251))) (node (node (lf 6375612443) (lf 1144026464464650316) (lf 6375612443) (lf 6375612443)) (node (lf 31339772813337) (lf 1135019264605716556) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 7674566187574735667212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653501) (lf 82469681070102) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 188423) (lf 3260721) (lf 882793494069411872) (lf 188423)) (node (lf 3825541157) (lf 117659421818926) (lf 3825541157) (lf 3825541157)) (node (lf 14161600707) (lf 1022431474152505358) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441441) (lf 6789194530728616263694) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1187857) (lf 3244381) (lf 1153025970023153712) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 1135006070466281524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 1022431475628900388) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 7674638249566820237332) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 12080685108) (lf 936856480941473860) (lf 2214797335)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 124809066020952) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 7305658333195195957270) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375858191) (lf 1035947770123173978) (lf 6375858191) (lf 6375858191)) (node (lf 1531963) (lf 116556286427220) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 792710506405560332) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153061709118619886) (lf 6789194537325686030362) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 6936768495413189017636) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 9298140893534214635566) (lf 11611234467) (lf 11611234467)) (node (lf 954875284410613892) (lf 1022431474555158548) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912794663) (lf 882783598464761870) (lf 6912794663) (lf 6912794663))) (node (node (lf 10805715085) (lf 3359083) (lf 140749300269104) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 918834387595395126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062963875027697860) (lf 1022424879364341808) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 138554371571884) (lf 7674701299961603538964) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 12416458905) (lf 14228185172) (lf 114355518275664) (lf 12416458905)) (node (lf 1499191) (lf 15033204832) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 5903597691702104670220) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 7231952421693516349462) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476967587) (lf 8043564137036567134252) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029082) (lf 1035945570093285462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 936825694481678348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 1153029267081691162) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 6789194540624220913696) (lf 286731)) (node (lf 810742502000967812) (lf 126455380754476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091061) (lf 1135033558257041510) (lf 16980091061) (lf 16980091061)) (node (lf 12839492374438441812044) (lf 6789077437138304417806) (lf 12839492374438441812044) (lf 12839492374438441812044))) (node (node (lf 10403029131) (lf 3342663) (lf 6936768496512700645414) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 119858847760436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 1022424877887946778) (lf 5436416069) (lf 5436416069)) (node (lf 8121098281) (lf 675621314274443284) (lf 8121098281) (lf 8121098281))) (node (node (lf 14161240211) (lf 3219847) (lf 1153040264211398712) (lf 14161240211)) (node (lf 1466419) (lf 12483231802) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1022424880169648188) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 6789095455934860443670) (lf 958547) (lf 958547))) (node (node (lf 12684894357) (lf 1089656) (lf 12684894357) (lf 12684894357)) (node (lf 105015642841239) (lf 139654889193596) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 7674521151578461880332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 1153029266813255702) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3326245) (lf 7010609512704666730528) (lf 1597587)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 124803965747212) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 6125039686479826386958) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13758472331) (lf 3211609) (lf 828759094633889840) (lf 13758472331)) (node (lf 8707655931444491223180) (lf 9371909858729212428340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 1022435873407041568) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 1153009475469443092) (lf 1958125) (lf 1958125))) (node (node (lf 3691192343) (lf 810742494416699399) (lf 972880879913992252) (lf 3691192343)) (node (lf 1482805) (lf 13691125836) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1022435875957178438) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 7674566193072293806102) (lf 2023635) (lf 2023635))) (node (node (lf 4228128783) (lf 116554944118791) (lf 4228128783) (lf 4228128783)) (node (lf 11511025036863824265240) (lf 963886876006727764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 1153009474932572172) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606910140) (lf 6789122479731647971354) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1237127) (lf 3473717) (lf 891800693324169248) (lf 1237127)) (node (lf 466985) (lf 126455514972206) (lf 466985) (lf 466985)) (node (lf 55531042021443) (lf 140752723230734) (lf 55531042021443) (lf 55531042021443)) (node (lf 140752589619360) (lf 7969786151448175050766) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 5435957263) (lf 3375457) (lf 1153029268558086192) (lf 5435957263)) (node (lf 105015240155303) (lf 837769594302578742) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 1022413883576811558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 1153018271562596372) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410069) (lf 963869285229969460) (lf 140750642446404) (lf 3825410069)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 140752723837016) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 6789194535126662774806) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 123153356161031) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 1144030862041284692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905638600) (lf 7969822179145682452492) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1148555360443678910) (lf 7674638252865355120666) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1646727) (lf 3244349) (lf 792723700679311396) (lf 1646727)) (node (lf 12550791339) (lf 95665028628526) (lf 12550791339) (lf 12550791339)) (node (lf 12027736542807803314182) (lf 1022401787874983958) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846534) (lf 936826794127523854) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027071633) (lf 3375473) (lf 7674701319752812838968) (lf 14027071633)) (node (lf 1450033) (lf 981884782378696758) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 96763667791920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 882786897133862932) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 14630469639) (lf 140751984623704) (lf 1269787)) (node (lf 65424767508519) (lf 138553498501216) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 639588119208902668) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 828744800982728726) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013887651) (lf 9371729710346070769708) (lf 12013887651) (lf 12013887651)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 137453652033738) (lf 76972122931212) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227913) (lf 1153035864151556122) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3359007) (lf 7305703374689027883040) (lf 548899)) (node (lf 88858040197222780681601030) (lf 139649520484396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228341815) (lf 1022398488668962828) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701911) (lf 7969669057857863204878) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11476787339) (lf 3211601) (lf 1153022670817132582) (lf 11476787339)) (node (lf 103915460059277) (lf 12080513076) (lf 103915460059277) (lf 103915460059277)) (node (lf 663625) (lf 124804905287706) (lf 663625) (lf 663625)) (node (lf 893027) (lf 7674539170375017906196) (lf 893027) (lf 893027))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 1153025970828460092) (lf 10182981044251920580612)) (node (lf 3959840803) (lf 954865383100809274) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192721) (lf 1022424880303865918) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 7674539171474529533974) (lf 974899) (lf 974899))) (node (node (lf 87971266199692) (lf 16912449543) (lf 87971266199692) (lf 87971266199692)) (node (lf 135801968320663) (lf 954875279242330188) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 7674539165976971395084) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 1153030366324899862) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3309863) (lf 846764697050382368) (lf 172037)) (node (lf 8486322024707362447494) (lf 8043600166933097791534) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139650796044462) (lf 1022399588314824718) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555735073) (lf 7674566188674247294990) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 7231970450385677025328) (lf 7527046280383705464964)) (node (lf 1433647) (lf 9371927873127721943092) (lf 1433647) (lf 1433647)) (node (lf 1663171) (lf 124805307940896) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 1153011674492731412) (lf 1958115) (lf 1958115))) (node (node (lf 118209782145171) (lf 11543830572) (lf 140750105591868) (lf 118209782145171)) (node (lf 33538930286613) (lf 117661971955796) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 114355853819984) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1153009475603660822) (lf 2056371) (lf 2056371))) (node (node (lf 4228079639) (lf 981902375571374166) (lf 4228079639) (lf 4228079639)) (node (lf 101717107974313) (lf 981901274516242516) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526963769429) (lf 738667311011233804) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 7674566195271317061658) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335879) (lf 3506487) (lf 936836689732173856) (lf 335879)) (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 97926681079912863791333380) (lf 1022405086275698708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 828740402936217614) (lf 827491) (lf 827491))) (node (node (lf 3288604689) (lf 3375461) (lf 7969930285327948841008) (lf 3288604689)) (node (lf 131403519221903) (lf 119858981978166) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 1022435873809694758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 828743701471100948) (lf 7315693645) (lf 7315693645))) (node (node (lf 5973155865) (lf 100063611633671) (lf 936857580453101638) (lf 5973155865)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 17180680284) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 7305703369191469744150) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100813465) (lf 126451354222599) (lf 15100813465) (lf 15100813465)) (node (lf 105016045559979) (lf 9371927891819419615318) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008925627771322520) (lf 846753702068322316) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304291885280) (lf 1153018271965249562) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1253521) (lf 3547567) (lf 828752497698340900) (lf 1253521)) (node (lf 6862972516324592599178) (lf 1035923579323858990) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503794375) (lf 1022420479572934678) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 1153040261392826382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3391859) (lf 7969876246530466807864) (lf 1543675923)) (node (lf 62125695672337) (lf 1035927977907241014) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730823) (lf 855785090914435128) (lf 16040730823) (lf 16040730823)) (node (lf 1958119) (lf 1153030366190682132) (lf 1958119) (lf 1958119))) (node (node (lf 14698111123) (lf 15033491552) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730989123407855638) (lf 983140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972894631594852500) (lf 6493920523659648335884) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783959) (lf 7231970436092025864214) (lf 17114783959) (lf 17114783959))) (node (node (lf 88253503491431971867082756) (lf 7822230229749414133804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 1144034160576168026) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126020317460381850) (lf 5682263785514463297550) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178765) (lf 140747823890458) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 7674584212968361459744) (lf 286725)) (node (lf 95119098552483) (lf 102266124582956) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685107381) (lf 123152819322976) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605909) (lf 666610816484802574) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1646761) (lf 3293509) (lf 7969930278730879074340) (lf 1646761)) (node (lf 33538393350181) (lf 9372080992216517935150) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 1130517865746268182) (lf 15503909063) (lf 15503909063)) (node (lf 7584145481) (lf 5903633724897170210836) (lf 7584145481) (lf 7584145481))) (node (node (lf 10403094675) (lf 3252619) (lf 7969885253729721565240) (lf 10403094675)) (node (lf 97318524526761) (lf 116560715481146) (lf 97318524526761) (lf 97318524526761)) (node (lf 130855844004038) (lf 1022435875017654328) (lf 130855844004038) (lf 130855844004038)) (node (lf 7584211025) (lf 972858889681436692) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805797013) (lf 15435874309) (lf 10805797013) (lf 10805797013)) (node (lf 105015777091751) (lf 138553901154406) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 666609716973174796) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 846759199626461206) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1204359) (lf 3244321) (lf 1153018272367902752) (lf 1204359)) (node (lf 100616656707747) (lf 8265123224305089069100) (lf 100616656707747) (lf 100616656707747)) (node (lf 4228309039) (lf 1022413881831981068) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 6493947546356924235790) (lf 8523604059) (lf 8523604059))) (node (node (lf 1155085) (lf 3424597) (lf 936839988267057190) (lf 1155085)) (node (lf 130304812916909) (lf 8265060178308352278580) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 1022418281220735008) (lf 14027399365) (lf 14027399365)) (node (lf 1007727) (lf 6789122476433113088020) (lf 1007727) (lf 1007727))) (node (node (lf 14295408787) (lf 3383707) (lf 1153029269363392572) (lf 14295408787)) (node (lf 12148170899) (lf 1144016568390123578) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 1022431477776384068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023669) (lf 6125039690877872898070) (lf 2023669) (lf 2023669))) (node (node (lf 2214813719) (lf 17046757502) (lf 2214813719) (lf 2214813719)) (node (lf 9076653869361651826838) (lf 9298140910026889052236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068102) (lf 7010483400919983849484) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675216444) (lf 972859989058846742) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1351813) (lf 3457327) (lf 855771896439357472) (lf 1351813)) (node (lf 3825541159) (lf 837765196256067630) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 1022418280012775438) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 6789140487533087719438) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11745239183) (lf 3490139) (lf 846773493277622320) (lf 11745239183)) (node (lf 61026184060967) (lf 1035926877858742324) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1022418281489170468) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 6936768486617095995412) (lf 1859755) (lf 1859755))) (node (node (lf 963870385950048390) (lf 11678048302) (lf 140750239793214) (lf 963870385950048390)) (node (lf 93091568025198314593337364) (lf 14227996756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 140752723771472) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 738672808435154966) (lf 2007157) (lf 2007157))) (node (node (lf 4228046863) (lf 1035945570965700694) (lf 4228046863) (lf 4228046863)) (node (lf 833265998702641304) (lf 1008922872817385556) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622509781) (lf 7231916387398939181068) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304358953151) (lf 738675007592628250) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 335897) (lf 3359035) (lf 87967239208992) (lf 335897)) (node (lf 3959791659) (lf 981880382990008366) (lf 3959791659) (lf 3959791659)) (node (lf 7822338331541218279556) (lf 1022420479438716948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 855762000834707470) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715087) (lf 3457383) (lf 972874282844225584) (lf 10805715087)) (node (lf 131404458745999) (lf 12214796342) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 1022420481317765168) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 7969840197942238478356) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780629) (lf 102262634921991) (lf 972891874896052304) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 14630715482) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 17181925470) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 1153018271696814102) (lf 8523817079) (lf 8523817079))) (node (node (lf 2885984291) (lf 139647037456504) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 117655798054998) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 1153029266142167052) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1153024869035114522) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 6494001599448057430048) (lf 286727)) (node (lf 6641602578041397330052) (lf 119858310889516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091067) (lf 126451891093604) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 6051207674188580175886) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1812045835) (lf 3227975) (lf 90166262464548) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 137998776385558) (lf 5436416071) (lf 5436416071)) (node (lf 7584129065) (lf 7674521155976508391444) (lf 7584129065) (lf 7584129065))) (node (node (lf 12013723795) (lf 3449251) (lf 1153035866164822072) (lf 12013723795)) (node (lf 97318457409680) (lf 12483067962) (lf 97318457409680) (lf 97318457409680)) (node (lf 130855843971214) (lf 140752723574840) (lf 130855843971214) (lf 130855843971214)) (node (lf 13577312605488510795824) (lf 140747421237268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684845205) (lf 917511) (lf 12684845205) (lf 12684845205)) (node (lf 135802102669479) (lf 17046683760) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 6493929530858903093260) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 1153025968278323222) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3227941) (lf 828750298540867616) (lf 1335435)) (node (lf 100617059360931) (lf 94565517000748) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309487) (lf 1022425976460066828) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690051153) (lf 7674539167076483022862) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 6936804530807277813808) (lf 9887797121270128132100)) (node (lf 130304812884109) (lf 954862085102796852) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1022425977802244128) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 7969714097152671875092) (lf 811051) (lf 811051))) (node (node (lf 14295670933) (lf 3506559) (lf 936852082894962748) (lf 14295670933)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 15101206729) (lf 140752723673156) (lf 15101206729) (lf 15101206729)) (node (lf 2007219) (lf 7010483406417541988374) (lf 2007219) (lf 2007219))) (node (node (lf 2214780943) (lf 963886877416013908) (lf 2214780943) (lf 2214780943)) (node (lf 66524279136309) (lf 1135019264605814860) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270018969750) (lf 7969714092754625363980) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606975724) (lf 140747555438614) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 319495) (lf 3309873) (lf 882793494203629600) (lf 319495)) (node (lf 335909) (lf 119858445107246) (lf 335909) (lf 335909)) (node (lf 14161633475) (lf 1022435872199081998) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 6936768483318561112078) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1140973581) (lf 3277149) (lf 7674728336952530599984) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 1144013269855240244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 1022435873675477028) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 7969786154746709934100) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410071) (lf 12080021511) (lf 1153035866970128452) (lf 3825410071)) (node (lf 101716973740197) (lf 119861129461846) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 118753900347480) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 7674593214670058078230) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613844508694) (lf 119855828041818) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 34638710399003) (lf 1035944470581657684) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509721) (lf 792710506539778060) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445881521099734106302) (lf 6936768489915630878746) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1187975) (lf 3506491) (lf 7305703376888051138596) (lf 1187975)) (node (lf 12550774955) (lf 9371927869829187059758) (lf 12550774955) (lf 12550774955)) (node (lf 954875284611965060) (lf 124804502618132) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108203214782563297027211302) (lf 1153029266276384782) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879456909) (lf 3391851) (lf 140749300285488) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 954863184077553718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936861435992506508) (lf 1022425978875985968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 855765299369590804) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563942553) (lf 14362402902) (lf 140751447752784) (lf 14563942553)) (node (lf 34638441930791) (lf 126458870415456) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 6493893502061884063756) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 7305739397988488773654) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 783720900679024684) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150619963546) (lf 117655798153302) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 936825694615896076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 891797394923503642) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 6936768493214165762080) (lf 548875)) (node (lf 810742502202318980) (lf 11543642156) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091053) (lf 1144052852273938552) (lf 16980091053) (lf 16980091053)) (node (lf 53332690034775) (lf 6936651389728249266190) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11476770955) (lf 3375437) (lf 1153018272770555942) (lf 11476770955)) (node (lf 97318390292645) (lf 123157382692916) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 1022425977399590938) (lf 5973286981) (lf 5973286981)) (node (lf 13282196221107966115880) (lf 1153003977911222292) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 101161378742328) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 138550948364346) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1022431477239513148) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 6936669408524805292054) (lf 958515) (lf 958515))) (node (node (lf 12684894349) (lf 983047) (lf 12684894349) (lf 12684894349)) (node (lf 100617327796375) (lf 8043735291414593568844) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511405016791359471638) (lf 675616916227932172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072827) (lf 7674737329858134196246) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3162407) (lf 7231970441589584003104) (lf 1597603)) (node (lf 6715398561535624495238) (lf 9297969756748374245422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015844192430) (lf 124803965763596) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332689952801) (lf 6493974567954688507918) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11611021453) (lf 3227993) (lf 828759094768107568) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 8265123228703135580212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 87967574753312) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 6493992585651732906004) (lf 1941731) (lf 1941731))) (node (node (lf 3691175955) (lf 810742499986800684) (lf 1153040264479834172) (lf 3691175955)) (node (lf 31339638579221) (lf 13691191372) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229187940496) (lf 124807858061382) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603))) (node (node (lf 6375612431) (lf 116556286296071) (lf 6375612431) (lf 6375612431)) (node (lf 94300641405253634983526424) (lf 963886876543598676) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 6493992581253686394892) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548161054703804) (lf 6936696432321592819738) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1368199) (lf 3359031) (lf 1153030366995988512) (lf 1368199)) (node (lf 11342766245) (lf 11677859886) (lf 11342766245) (lf 11342766245)) (node (lf 55530505183301) (lf 140754333843470) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589553824) (lf 792711605917188110) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 2214731789) (lf 3408225) (lf 7674737344151785357360) (lf 2214731789)) (node (lf 97318524477583) (lf 112162400469046) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 1022424878693253158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194637) (lf 7231952420594004721684) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 98962757812231) (lf 140750642462788) (lf 5972893717)) (node (lf 101716973625493) (lf 14362214486) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076883) (lf 140754334449752) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852564565) (lf 6936768487716607623190) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830169) (lf 7517011975) (lf 6509830169) (lf 6509830169)) (node (lf 94905178115550791936065562) (lf 1135023662652391508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905638552) (lf 828739303558807564) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304359002337) (lf 7969786158045244817434) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1187973) (lf 3277117) (lf 1153018272636338212) (lf 1187973)) (node (lf 11745452171) (lf 95665565499438) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1022405086409916438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846502) (lf 1153035863346249742) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027202705) (lf 3457393) (lf 855785090444673080) (lf 14027202705)) (node (lf 62125695688749) (lf 100063075139638) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027648652) (lf 140752723509296) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927727) (lf 1153029266679037972) (lf 7449927727) (lf 7449927727))) (node (node (lf 6107389979) (lf 14630838362) (lf 140751984640088) (lf 6107389979)) (node (lf 30239992635415) (lf 139653010145376) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 1152999579327774732) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 828744801116946454) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 6715425585324827770924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504365) (lf 1008926170010091610) (lf 33539064504365) (lf 33539064504365)) (node (lf 137453652033690) (lf 140746884349964) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260681) (lf 972862188216320026) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 7674638256163890004000) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8043699245025388494892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 1022399588180606988) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338135) (lf 675618015605342222) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3244369) (lf 1153024869840420902) (lf 13624270987)) (node (lf 103915728511141) (lf 12080578612) (lf 103915728511141) (lf 103915728511141)) (node (lf 729161) (lf 1022407286104293408) (lf 729161) (lf 729161)) (node (lf 1007725) (lf 693635712783958036) (lf 1007725) (lf 1007725))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 7674728343549600366652) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 954865383637680186) (lf 3959840787) (lf 3959840787)) (node (lf 12396716473473078755400) (lf 1022431477373730878) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 811091) (lf 693636812161368086) (lf 811091) (lf 811091))) (node (node (lf 103364831690900) (lf 16912539772) (lf 103364831690900) (lf 103364831690900)) (node (lf 7010591510958326464662) (lf 9298113888429124780108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 693631314737446924) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7969930271034297679894) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3326247) (lf 846764697184600096) (lf 303109)) (node (lf 8486322024707295297670) (lf 819750797209681966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139650796011694) (lf 1022401787338113038) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332287299617) (lf 7969714093854136991758) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1171471) (lf 3359067) (lf 7305757426680649449520) (lf 1171471)) (node (lf 26941189349415) (lf 8486511179185817124916) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794251) (lf 137999447474208) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 6494001592850987663380) (lf 2056431) (lf 2056431))) (node (node (lf 819738705199775878) (lf 963864887183458348) (lf 1153029269497610302) (lf 819738705199775878)) (node (lf 31339638464533) (lf 119860995244116) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 124808529150032) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 6789140491931134230550) (lf 1859795) (lf 1859795))) (node (node (lf 6375563287) (lf 1008923973201428566) (lf 6375563287) (lf 6375563287)) (node (lf 101717107974297) (lf 981901275053113428) (lf 101717107974297) (lf 101717107974297)) (node (lf 103971162662587912732344344) (lf 1153011673955860492) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902398014) (lf 720660608948895770) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598023) (lf 3178809) (lf 1153035864554209312) (lf 598023)) (node (lf 12416524453) (lf 918829989012013102) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115941660810297348) (lf 1022407285298987028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 828740403070435342) (lf 843875) (lf 843875))) (node (node (lf 5436088337) (lf 3424613) (lf 936845485690978352) (lf 5436088337)) (node (lf 105015105904807) (lf 123157516910646) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082885) (lf 124805710577702) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 828743701605318676) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893333) (lf 12482723845) (lf 1153035867104346182) (lf 10268893333)) (node (lf 134702322458773) (lf 123159932829786) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076869) (lf 17181728860) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549813) (lf 7674638250666331865110) (lf 16980549813) (lf 16980549813))) (node (node (lf 15100813457) (lf 126451891093511) (lf 15100813457) (lf 15100813457)) (node (lf 105016045559963) (lf 1008923970986836054) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 1153024868095590412) (lf 1794139) (lf 1794139)) (node (lf 141304291885280) (lf 7674674281662374150170) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1384593) (lf 3178821) (lf 7674692301558441803812) (lf 1384593)) (node (lf 1417261) (lf 1035923579860729902) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1130506870629826582) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584145509) (lf 78071634558990) (lf 7584145509) (lf 7584145509))) (node (node (lf 1812111379) (lf 3424627) (lf 882806688208945208) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 1135007169977909302) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027382927) (lf 1022424879901212728) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 7969930269934786052116) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 819205) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407757334) (lf 16912449636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109332) (lf 6789068428839538032652) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783927) (lf 7305757412386998288406) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274378863047984037892) (lf 8043591158634331406380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423171021246464044) (lf 1135026961187274842) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555817045) (lf 5903624714399380570126) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195149) (lf 6125057710773940551712) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3408145) (lf 738678305993293856) (lf 548869)) (node (lf 99517145063587) (lf 112161729380396) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 1135030259721994336) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 1153002877996924942) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 936838888755429412) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 1022435872735952918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584145449) (lf 6493929535256949604372) (lf 7584145449) (lf 7584145449))) (node (node (lf 12013707411) (lf 3375481) (lf 891813887597920312) (lf 12013707411)) (node (lf 97318524526737) (lf 117660227125306) (lf 97318524526737) (lf 97318524526737)) (node (lf 114362766901390) (lf 124806918537272) (lf 114362766901390) (lf 114362766901390)) (node (lf 7584210993) (lf 1153040261795479572) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805797005) (lf 15435874311) (lf 10805797005) (lf 10805797005)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587159) (lf 1153002877862707212) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131065) (lf 1153024868766679062) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1335431) (lf 3277089) (lf 6936804522011184791584) (lf 1335431)) (node (lf 100617059377319) (lf 8486484153190006341676) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 1130500272888872972) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523604055) (lf 6789095451536813932558) (lf 8523604055) (lf 8523604055))) (node (node (lf 9887652990688889487364) (lf 3473749) (lf 1153035864956862502) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 9298077846437966217268) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 1022420480244023328) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 6936696429023057936404) (lf 909387) (lf 909387))) (node (node (lf 12147957909) (lf 3408255) (lf 1153030368875036732) (lf 12147957909)) (node (lf 12550856883) (lf 116561923440716) (lf 12550856883) (lf 12550856883)) (node (lf 14027432137) (lf 1022435875822960708) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 6493974572352735019030) (lf 2056437) (lf 2056437))) (node (node (lf 2214813711) (lf 963882479369502796) (lf 2214813711) (lf 2214813711)) (node (lf 9076653868811560468630) (lf 9371927886321861476428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972895731106496662) (lf 7231844329804901122060) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050138345532) (lf 972859989193064470) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1613957) (lf 3211569) (lf 1153025968949411872) (lf 1613957)) (node (lf 335911) (lf 112161863598126) (lf 335911) (lf 335911)) (node (lf 14161584323) (lf 1022424877082640398) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 1153011674090078222) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745222795) (lf 3539291) (lf 1153024870511509552) (lf 11745222795)) (node (lf 34637904994319) (lf 1035926878395613236) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921869) (lf 1022420480512458788) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 7231916391796985692180) (lf 2056395) (lf 2056395))) (node (node (lf 1253401) (lf 1035923580867362862) (lf 140750239809598) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 14228062292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 140754334384208) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 738672808569372694) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375530511) (lf 1135024762768031830) (lf 6375530511) (lf 6375530511)) (node (lf 101717040758936) (lf 9298167936022699835476) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311441764553) (lf 7674638245168773726220) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358887615) (lf 1153011674895384602) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 598041) (lf 3391803) (lf 140748226527264) (lf 598041)) (node (lf 3959808043) (lf 981880383795314734) (lf 3959808043) (lf 3959808043)) (node (lf 918844288368394372) (lf 1022424877485293588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 1153025967741452302) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456911) (lf 3228009) (lf 1153040263674527792) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 138550679928886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 846773495223779376) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 846758099980615700) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393365) (lf 13691314252) (lf 972891875030270032) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 138553095848026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 5460875833932270125068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422871587) (lf 6641611587432091074604) (lf 3422871587) (lf 3422871587)) (node (lf 105015911211163) (lf 1135024762163855446) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 1153030365653811212) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 855768597904474138) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 7674593220167616217120) (lf 548871)) (node (lf 774711505958748292) (lf 123156845821996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12685058221) (lf 1135033558256894052) (lf 12685058221) (lf 12685058221)) (node (lf 68725718556749) (lf 6124994650483552600078) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1812062219) (lf 3260743) (lf 140748494979108) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 116560312827956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973286983) (lf 1022405086678351898) (lf 5973286983) (lf 5973286983)) (node (lf 8121000009) (lf 7969669061156398088212) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161207443) (lf 3506553) (lf 972878680756518968) (lf 14161207443)) (node (lf 97318457376912) (lf 126456320278586) (lf 97318457376912) (lf 97318457376912)) (node (lf 130855441318030) (lf 140749837393976) (lf 130855441318030) (lf 130855441318030)) (node (lf 974965) (lf 5903651740395191353366) (lf 974965) (lf 974965))) (node (node (lf 12684845197) (lf 1106032) (lf 12684845197) (lf 12684845197)) (node (lf 135802102669463) (lf 16912449656) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 6789077436038792790028) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 7674728322658879438870) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3260709) (lf 828750298675085344) (lf 1597579)) (node (lf 127005338427555) (lf 1035922479812231212) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866551) (lf 1022431474018287628) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690051105) (lf 693632414249074702) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 7231952435987167510576) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 8043744285419708792884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521091) (lf 1022431475360464928) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 720657310414012436) (lf 614443) (lf 614443))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 1153035866433257532) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 13691027532) (lf 12550824083) (lf 12550824083)) (node (lf 15101206673) (lf 140754334285892) (lf 15101206673) (lf 15101206673)) (node (lf 2056439) (lf 7231844335302459260950) (lf 2056439) (lf 2056439))) (node (node (lf 4228128791) (lf 963886877550231636) (lf 4228128791) (lf 4228128791)) (node (lf 66524279136297) (lf 1135019264605880396) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108003719927611542) (lf 720652912367501324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 140747555454998) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 581639) (lf 3375413) (lf 1153029267484344352) (lf 581639)) (node (lf 3825606697) (lf 123156980039726) (lf 3825606697) (lf 3825606697)) (node (lf 8338874188302428700867) (lf 124804099964942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140752589619408) (lf 7010555459613533536270) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 2214731791) (lf 3342685) (lf 882802290162434096) (lf 2214731791)) (node (lf 105015240155307) (lf 102266795671606) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132727140365) (lf 140752723410980) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 792714904452071444) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 12080701492) (lf 1153040265016705092) (lf 5972893719)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 124809066037336) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 747680007824130070) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844475918) (lf 119855828107354) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 94905178124558541550665770) (lf 116556286525524) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622493385) (lf 1153018271025725452) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153061709118619838) (lf 7010555466210603302938) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1253511) (lf 3522875) (lf 7674638258362913259556) (lf 1253511)) (node (lf 11611234443) (lf 8486511175887282241582) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 124804502634516) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1153030365788028942) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 3457387) (lf 7674692312553558081592) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 963870383869182006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 1022431476434206768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 1153025968144105492) (lf 8523751535) (lf 8523751535))) (node (node (lf 14564139161) (lf 14630469637) (lf 140751447769168) (lf 14564139161)) (node (lf 34638441930775) (lf 15033303136) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 7674485122781442850828) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 7674674279463350894614) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 783720901215895596) (lf 11476983971) (lf 11476983971)) (node (lf 9224218816401005428890) (lf 1144031961552912470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 1153035863212032012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 1153030366593335322) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 7010555469509138186272) (lf 286739)) (node (lf 1368103) (lf 11543707692) (lf 1368103) (lf 1368103)) (node (lf 1135011022429913260) (lf 124807724097604) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701915) (lf 7010438366023221690382) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13624254603) (lf 3457357) (lf 7010591501604692099110) (lf 13624254603)) (node (lf 103915728511147) (lf 12080414772) (lf 103915728511147) (lf 103915728511147)) (node (lf 598085) (lf 1022431474957811738) (lf 598085) (lf 598085)) (node (lf 13282196226605658472488) (lf 5903651739295679725588) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1220629) (lf 3391869) (lf 140749837140024) (lf 1220629)) (node (lf 3959857203) (lf 139650460008506) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418129) (lf 124807186972732) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 7010456384819777716246) (lf 974947) (lf 974947))) (node (node (lf 12684796045) (lf 1106040) (lf 12684796045) (lf 12684796045)) (node (lf 105015642742935) (lf 8265096220299510841420) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 1153003977374351372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 891795195766030358) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7674692299359418548256) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 9371756733043346669614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196298414) (lf 140752723214348) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332555800657) (lf 6789122473134578204686) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13758505101) (lf 3277145) (lf 1153022671488221232) (lf 13758505101)) (node (lf 8707709974640019669132) (lf 8486484157588052852788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 124805307924512) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 6789140490831622602772) (lf 1941707) (lf 1941707))) (node (node (lf 5838921751) (lf 11543085061) (lf 103360401997884) (lf 5838921751)) (node (lf 29140480991253) (lf 138552156323916) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 124807858077766) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 720658409925640214) (lf 2056419) (lf 2056419))) (node (node (lf 6375858209) (lf 1135023662652096519) (lf 6375858209) (lf 6375858209)) (node (lf 11511308765289750265880) (lf 9298122900026426048596) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769431) (lf 7231862344203410636812) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 7010483408616565243930) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3408183) (lf 7969930276531855818784) (lf 1630343)) (node (lf 11879653543) (lf 11677925422) (lf 11879653543) (lf 11879653543)) (node (lf 55531042086981) (lf 1022399588717477908) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214162190496) (lf 792711606051405838) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 3288473613) (lf 3490145) (lf 891809489551409200) (lf 3288473613)) (node (lf 105015240155279) (lf 116560447045686) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 1022425978204897318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 7674674278363839266836) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 98964099989511) (lf 7969930297422576746566) (lf 3825475609)) (node (lf 134702591025317) (lf 14362280022) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 15234482268) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 7010555464011580047382) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830161) (lf 8053882887) (lf 6509830161) (lf 6509830161)) (node (lf 94905178124557991190806554) (lf 981902374027870294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 1153022669072302092) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304291885280) (lf 792718202986954778) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1253509) (lf 3309885) (lf 7674674287159932289060) (lf 1253509)) (node (lf 12550758563) (lf 1135002771931299886) (lf 12550758563) (lf 12550758563)) (node (lf 12027736550504451858438) (lf 1022413882503069718) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1071983720075411622) (lf 972855591012335630) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 1153025970560024632) (lf 7674638256168252850316)) (node (lf 62125695688745) (lf 100063612010550) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027415751) (lf 140754334122032) (lf 14027415751) (lf 14027415751)) (node (lf 8523735087) (lf 7674737328758622568468) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707987) (lf 15033171973) (lf 17180639324) (lf 50031738707987)) (node (lf 34638307581975) (lf 15435874404) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 5903624713299868942348) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 9298167939321234718810) (lf 68723570860085) (lf 68723570860085)) (node (lf 137453651968154) (lf 140746884366348) (lf 137453651968154) (lf 137453651968154)) (node (lf 3293449) (lf 84668704325658) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 7969786161343779700768) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 918828889500385324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228341807) (lf 1022401787203895308) (lf 4228341807) (lf 4228341807)) (node (lf 8523620447) (lf 675618015739559950) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476885643) (lf 3260753) (lf 7674701309857208188966) (lf 11476885643)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 1022408385615937568) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1153006176934510612) (lf 893003) (lf 893003))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 7969876248729490063420) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 963872582355566650) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 1022435875420307518) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 693636812295585814) (lf 811059) (lf 811059))) (node (node (lf 103364831690892) (lf 17046683653) (lf 103364831690892) (lf 103364831690892)) (node (lf 9076653869361651925158) (lf 8265123241897275113548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 6051252709085342334988) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329235005) (lf 936831192039817238) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 565253) (lf 3440941) (lf 1153024869437767712) (lf 565253)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 1022405085873045518) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 720654011879129102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 7674692308155511570480) (lf 9961448974183116652550)) (node (lf 26941189349391) (lf 1008905280094470196) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663115) (lf 140752723378208) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 7674593213570546450452) (lf 1958091) (lf 1958091))) (node (node (lf 963853893275631750) (lf 94564711235591) (lf 1153035866567475262) (lf 963853893275631750)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 138002668683344) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 6936714444521079078934) (lf 1859763) (lf 1859763))) (node (node (lf 4228079631) (lf 1008923970718318599) (lf 4228079631) (lf 4228079631)) (node (lf 833265998702641304) (lf 9298140914424935563348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103972048106303450790821912) (lf 6494001588452941152268) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544365527102) (lf 720660609083113498) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204817) (lf 3227961) (lf 972865486616985632) (lf 204817)) (node (lf 12416589993) (lf 963865984480493614) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115943860034904068) (lf 1022408384810631188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892579) (lf 1153022669206519822) (lf 1892579) (lf 1892579))) (node (node (lf 5436219409) (lf 3457381) (lf 936845485825196080) (lf 5436219409)) (node (lf 96218744414351) (lf 12214632502) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 140752723427366) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 1153022669609173012) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780631) (lf 12482723847) (lf 1153040265150922822) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 14630551642) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076821) (lf 17181925468) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443416757) (lf 7969786155846221561878) (lf 16443416757) (lf 16443416757))) (node (node (lf 123156108083344) (lf 1135033558995271782) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399648923) (lf 1008923971792142422) (lf 103916399648923) (lf 103916399648923)) (node (lf 52233044189259) (lf 1153025967607234572) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249059040) (lf 828747000005984282) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1646737) (lf 3195205) (lf 846766896207855652) (lf 1646737)) (node (lf 26941055131685) (lf 1135002771931398190) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430036163) (lf 1022424877619511318) (lf 14430036163) (lf 14430036163)) (node (lf 8121016421) (lf 140747018567694) (lf 8121016421) (lf 8121016421))) (node (node (lf 3422724115) (lf 3473779) (lf 882806688343162936) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 1135007169977974838) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040730767) (lf 1022431476971077688) (lf 16040730767) (lf 16040730767)) (node (lf 2089199) (lf 936830092528189460) (lf 2089199) (lf 2089199))) (node (node (lf 14698111115) (lf 1089636) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730988573316399126) (lf 17046683748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 7674512144379207122956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 7674692293861860409366) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414891845003001860) (lf 810742497637990444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423205656064114732) (lf 1144034160576233562) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332555817037) (lf 6493920524759159963662) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244301) (lf 6493992592248802672672) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p40584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e762fe85ff17392efe5fb8ba50c122efa96fc16302794b76243850ea5b724a442cc90d10b14b663ab92d7921a23f647e8722916b241445a48059222201296ac89b25a7244c3fe52d182da4b3e0788086a59b015c28452cb81e6021a964c8a30acd4b1e03581fd258b20ac3f847f58fea046c478880ea41f01ac90788b6a5834b043f952c3916a4b06482889c905b241441652bf81d2021a95ec16f010d4aee3708a10a57309941fc83d2a56f05340ad8592a56b46243a8869f0f41460e3ca9182a5670f4c95685f08b070e9c1cf810b02c204fa2bdc57b0e56160a958c7990dfe12f43e987330be5463e204918ea55f0cbc19684b4a4971e5c380924aa55b21bc43d88c6a5571e5c3bc86f90f994aa63c9841d24b546e632188bda37222f290ec79924394a9e3ca921ca54b45e4951c0f103bd22be48688aea54315042f9529f90f621ba472c8f711c9487e3c9841d243d248e3c9831908360f3a3ddc92310ca1e3c3dd871b079d4a7646a8640a53746fc48a52998a7a18542f452978f2605d430c85eca52b021418852938eda1bcc3dc52918d861cf42fc523991ae48e2947c461006d4a368bc928b84be0f2291fc4b309d5460625b85410bf145fe3cd917f07de4604196832f247d4a26206879b0eb61f7c3d851b58f361ec43d9872d23694a1e907806aa2ff1e6c365827704f245fa942c82510bf241442f52839172218e4688862a50314f42c9526f8b8a49ba93fc6ef24c523be37787b88d6323bc358527d8f621cac2f9527b826e3eba93cc77b0f9549d63cd92750be949de3cd81810bee17d436592758e820fc248bc75115591fa63f48916a45f1e4425686df245d1fb63f689150f4549ce25a86cca4e31e6c13984310e021f4c39a83f0a4c71e4446b9263247149be29f85a8a4db1cb43a0857ca4d71e6c13984310e020fa439a87d2a4cb1ba493252698b6215f2933c26d0812499605c82b4a4c722f43dc87ed0e1e24543d05261924a22f291cc7910bda17ac35392388f7f1e3c3df525f890a45f292ec75b0f61496e3b887bc91af1e3449189270fda1fa448a88bf24b51fae3f588d6a42301ac90883b8a4b717b42f5869f0e261e8292cc10b0289495e37791caa4ab102418545d58eb615f22e9c5b30b2516b62e980830ba90c362a18545006d0c2e186807d0615169e2d687330b4d494e25f84bb006d49463c787a12452493e3c7876d0de61eea336c65d0cd949362e28650a46712cc919524b88621f32924c4330f99491e32f8663046d49161e187b891d71fb447586b0a4871ac448a892511d523163f588c4a483246445f523f8986130401b44b5897212d401b523d8f7246de8db88bea477102c37382b0a4731c643dc52378cc2198c01b489791ee225a91ac6e50f6523ce8c288f2a4671ba48f552318a76180c2f4522f924e1fa445f89230fda245430387a10e2617a2916c6ef24571e3c3dd5229a432248a913c26305ea0b2a912c0ed061d488e35888c311ee23ba910c0b9056d487e18c83ce8f731e3c3dc521d8eb61eb244ac8bd124a225290dc8bd2433249448a484591ee211290bc2350dfa08e290ac103025d484e02a82350dfa47421dbc3b700d64846430920f91e21fd2906c32b0e86043c1d0520b808e025c27080baa413011412a81e904210da61c383be86bf0d7c3968368a40f202c4898822821304240838742a40b0c841f45203827a1e0c09f517d8f0245f2900c7350e8216928ffc25104a6404a8fec5710bad47ee24e849b20ad47e60218167010d47de0f4820ea3eb0fe48c951f38cc2119a8f8d1eb0d9a1e640c151ef8936125c82451ed893e128427551eb8f3609b436651e98df612cc3664001802a00042b184589ffb091c1268ffca3bb01548ee51e780aa096404351e5886a1c0421c51e3849e0eca753c18b031e3a9a8f0c2690dd212dc36651df9226211a8eec239006a121a8edc70b20b9476632f87970ef21d0a8ebc18503120d9a8eac191032a0d9a415c9131055474612a91d0a3a705ac0ef51d180aa07a411c488992222222433c531010d20761eb81d110ce246440e51cf8f1a47342f683d1117a1c543f689150f5147363c6886510da1fb43f58915118a17ac2f687130d3e1ea28e5c78f0ee210a43e051c98d361a8439183cf238f23f44868868a38b15048d1c7992345470e29c85b30b214706381850ea37f249443251bd8f1e0c643b883d7233a1eea8ddd1a70c7d46e649288d2a36f1fa449351958cb61d5c36e9194a36b1ae41f451b386420d9a8d8c5b30c7d46be3c18742a35b1e6425b85f8a35704b40ce51a982ea0f5a8d3d18511a5073609b81cca34b1e642a391a3897a17ca2fdc7990bf546863a986e107f61e8a8cfc4b709e546663c7919ea3271e3c8cc87ed122a464c43387e9124e467e3de87bf0e1e1a643d1519387a21c548c9519d924e466e48c8866a3331e3c432892307a21c6c3de5197862e0f3a8cac1f90ccd464e1e986a10f4546463c788bd117e1fb43f48915124e1e8434c87b8a31f09b41f6518d82ea099c2f5872107ad23b6193843c8bf712f42a385fa87871ac4493891911d90f061e180810781462e3a386df0f4546263c8853b0c0a17a28c3c79102ea0f4a8c2c9251245460e3ad87b4a30317e43a083eea2ff17e42a6854f006d45f632f86fd046619ea8bdc77d0fa545e603d80810621) (ReplayFast.packedGroup 6 0x4ad630192b511cd4d0e493924111cd4d0690d87a8a67f1b843d4533d88ae454a492d2410fd2249299dc40d0f614ce635b87aca66f14a42598504a66b17fc25688f8a6671c0493c53318bfe4b3a997c8bd0c814cb62b288a911c14cae30693298dbe1e82993d29724361e92992c747263f1b7c30392dd24361e8297cc6ff24f14bc62dd85fd0c7d46c630591b0a5cb1b943d652dd8a7a181c967c4ad0bd14ae612d8214a56b1594959c8a511814a66085813ca4fb12b42f6525b8b4e16942a5813ca493151c2f952318db21ea2913c26707ad488637f87ca8a0f1afc28351c98886121a473c4ad11cd46f601c92f0a3531e4c959481d8f2620728c6c41f2319465e028931e9d4f008c96e4583a5f2160a492c78d25691a7634e91c892271e6493e49118f2646a2486c41d2379242e3cb9248920b1e4c8cb490380aa4b92480c25f259d23fe3c992b891f31e4494c436982c20da247bc6f1244d23d6374922091e31e3c92d48e78f2248c246cc1871d4d0f4e3c983d2823300ec08c4201807a08020fec03d03f907fe01e81fe83f700f40fd445b807e116a22cc03f08b1117601f845c815700e405540ad807202b2053c039014d02a601c80a8815f00e40574139809604e208ec03b023902fe02480be843b013410e421f809a087a10dc04d0435048601d812088bf00fc22f4203807a080a110c04d0441047e01d811e823700ec08d4473809e11ca23ac04f08e911c6027847088ef013c23b47bd8f1e1ef23fbc9250fed22ae49288aa90ab249442a481b924a206a441c8f1110520be478882e900323c4400484b91e2212a44fc8f1113d223e478888e911b24144734881920a220241cc90510712036482880c90f72414446484390f6210a410c87b104122c646c88b091532364454489991b2226240fc8d9103d1ac647b86b091d323dc47a48dd921a242a428c90d10a1229648688a4919f243446e487990f2233a443c879110d22ee43c88ba914321e4450489390f2224a468c8d111d121de4688876909b2344426483b91a220ea418c8d110611f9648987e49193244c464487f922621fa438c91310e11f8e48887e2906b244441a472392061c8a403c9010e451fe647f87228fef23e439140e1900e0382035c7f900d51fc63fb806a8fdf1fc403547e78fde01aa00ec7e700391f963f2801c90df21bc43d892f0f812466312842302ea0f44390878f07a61abc38d86a90f8222fe4938919117e17c21e7c793079d0f5e3c983d687a31e4c1e843d58f260f523d0c78d0f411ea63c687a88f4f1e343d3518b8f1a462a3e0c78f0f8117b63c885ec8be31e442f845e98f2217a22f5c7910bd517be3c885ee8ccf196c33352ff8cc24bfa96fc05325bd499e3749266a31f1e6c8c752798f2e49e2901c0532405484e12a9212a42f015490b525d8f2a497290ac043242948ee136923aa4b3014c92c52358f2a48d2902c79b240947de12a91f6846b015411a423780aa08da11cc055047108f602a823c890f015c24347cf8f2e1f3a3e6c7970f991f463cb87d08f971e5c3e547d38f2e1f4a8bdc79722f508ee02a823a841f011410745f78f3217da2fac7990be90fc63cd83f08be71e642f945f98f3217e2950c79925411ec63ca87b083eb198c0fa444f8cc2113a33dc65f0cf504fe029813e8283014c0a0414580a605120a1c0530285032602880c88177010405d412f808604ba09ec053027919e632f86788cef197c33b46758cbe19d2339c65f0ce50836022820c842b011410a4211808a0842109c0450425119e023846688cb011c232446b808e11aa234c04708d111b6023846c87d31e6c1f443eb8f360faa1f6c79b07d90fbe3cd83eea3431e348d047b58f2a1ed23d9c7950f651ebe3ca87ae8f5b1e543d653058f1a4c128c0c79923014bee02292faa5231e64948524780aa491a8f9c04723e536f614482851b791f8e3f1801ca647036c06f9028a64304dc5aa531f8192026c04e86cca63b01ac08c880b0fe14c6e3c49168a14f1c2c8535319a1ce1e2485b53179716296417a8a18a62b121c330844b0e854c4e3a1811526194c46362827904ee1d0c987c5490a9600da986c6c50d86028c91b530ba12642b41b88f54a613068c0ce809301754c1e36e81f905192fde30f862517ed4c163c8878f18014c0e33186c504220aca850ce6705864282980d08d0cca4542803d04b0cca401a96ec02f097e4b7297fc4a3094e113a97ec4b30a154bee038802704214be60298055074d1fb63c687eca5ef461446d47bb8f1a1eea97ac153076d48663a786d90f471e343d1484191ee210284bc3a906bd086610c90968f4b1e343d2519784ce465a3ddc7a324321eea432c6210f711fb63f6886491fb243429b88fca5e712645e351c7a38e1c8a5e3cbc700d54bc60358bc7015d4bbe03a807906114bb62a08580912b225426948df91ee237a975c429159d1fce48287f300d54b0629192c100d54b1603592c503f54ba646e890d12354b9e0b08086a5cb0b4c11b481592222052967c16b259d23ee48c88fb0e454b8e9718a0507ee27da971c3f907f62a2a3fac7f500d5477e459880b9226202a3fec7fd23be0c0a970c4950b852f1e96987f0977320940ec4b978c022e5a5cfcbb90c1e2e7a5cbc6070c0a2e5a5dfcb7516ba18845a74ba996ba181459f4b9d977e2e745d48603178d)) (q (ReplayFast.packedGroup 6 0x3e66027804b1f314b1e37c87d285ff1fc442682fe9053013401e81e3258e087441a88290fce1a2c0fe5485810a5212a88c0f50a69543e03d85d8a8bb0204a2e550d8c6218b48b9550b896e4a8297ec6ff25f9542639287330af9541e35986bf09e15416374941caa07221c409550182da1762a7fc67d17d54b1e01e86850cfa4b1aa7ec4910fe553ee042830ea9f31e0437e82330ce953de35b86cb056153d637394f38eba1ed226fc4df09ce1b321d2c24b007a012c0a69286873b0e9439a839ca9e3055407d858d027153be3c483b4a9db078c02f80611076218c418821f076a19fc0ff54eb8ad615c43a154e9896613c2a73c32306520f12a72c0e3294d538e13e820ca9c304443a154df81f6046aa6ec089014d536e033806300d207ec41888111006536608c8011014d534603380630026005ca6854d7871e0e0c3a154d5872a1d0aa69c8311005534605394cfa8be046aa66c0fd0235532e03180690586022c10e80ab25a620daa64c80b0235531e00880a8a98b019c03481ff0242530e4188810a983022c05f54bf8ae211a2a5ec73f0e620e8aa5dc7170e3e52e691594b7a33a0f3aa5ac25b042151ce9299472a9671d7c096836306ce52c612e820ea95f180430b93eca95b1d4430587a4a9574a1c0358819112604e400c8470a583126431e80dd258152a69718a9f14320fd458a54a7812202eaa52c4b32715528e2a385a8955b1d543ab8749155952863b485b70c2a1642a4fc699245552768e38904a9371fdc48354998e360f3aa4bc0d1019e4072290c0dd01a638d228ec51d00c61482a4ac16706cd524e699866b19b552462af811aa91f0e1c0a1548d870e05841e3548b8dc21d443d154898e6a1d042d45487822a00daa42c083078d472624f91c8a9072374494548183c607eaa3fc29f041d51f616b80e70611469e3df91a70c851ebe13694790f5d46be3cd8327235d51ee13683eca8f31cb41f7545b864e516aa3bc15f028551d608c880b102d51ce37d86cca8e31bdc3e0546f837238e2a36c6b907dd51ae19383a0a8d309cca065467849a4a1a925c43104e6492c39a83f0a8cb1d1c3d253f98a724fe299fc751267d518e1f583ed0e6a1b043e6540f8db6503aa30c0a728bf2004407545d80f60c3aa2dc42d04e60fc2a2cc4ad09b1514e9439452a8af1d943de5455925a50c2a29c8b70b7d1ebe373840b0f5d514606c852525aa02aaa27c6df0f4d5136085813ea8971c6435385e8a8930c541bd544784da10241f45445925a247c3df87bd0d321c3c3d05443826e0deaa20c77d085e1f32a1fc6c107e150f61339186a877108c5885439864e1d0aa1bc75f0e8550ae46388c5253e24b4a1554358df61dfca19c4850ce550c621488f0a85f0c5496b542d8d5e0f5aa15c4230f7e1ef4354871b07ad50962159424a853196c96b542787ee2412a12c6f70f7d242e3be87011215508e20f82671221508620f8267118e4a7c488541f84d20ad2a0ec2690d99506e06a80aea83305d41ea541783f20d0a50fc6df143d505636c86e11459504e29d85eaa8231c0421887d2a81f115c33353a5880a0c849d293eea81b101490253ef880a4fba9e3c12d278d502e12d830ea81312b494b5407a36e17b2a02c7a124521ef2a01d31107dd500629493ff89664e4e37d9392a7fb1aac2f453f38ea61b849f953fb8dc21e829fcc1370b6a164a9fbc15d0279287e3708a1ea7eb1dfc33a53f387f61ea29f8c65d0eea4b5a9f7c32107d54fb646b87bc84f309e41f653eb82ea0f5c3579296a7d309941fc8922979f1d1c3a88bcea7cf1fdc48a53e58e3a1ac29f1c1370eee174e29c85d2a7c304dc94053df8d960ad29eec1370eee4a029edc31907a14f668e683d0a7af058c0a153d582da176c9e9c07f03bd4f463af812d0af94f3e233857aa79b1abc2f853cb8a7e15f29e4d21b0bd94f1e3af8362a78b05ac1e353c388c215e29e0c07b0a694efe1908362a6ab10249aa4e799f4e06b473c53bd82be04f29b1c53926c54eee40587eea77301ec2ed53b78d3e1e829dac4070f6945fe0c0917ea76712dc9c553b18dce4ebe20a87b4a75b1c0c36653ab87521e2a9d4c5390ac94e9e1908742a74b0fbc139843ca747229446e92d70ace0cd43c553a18eca1d1c8c8539f924e1fa43d0539d8db21d3c3d0539b84da48129ccc27906194e5e10482b0a70314ec9c05395896e17ca9c9c4850a094e463a8876f0b664e1c320521da5421adc90e538f888e11929c6c7790df21f2a9c5c6e9017213c28c8d1910bd21a7c35387a124521ee29c0c7510c0a24948c885e9124e4e029c4c87b11394e1e46a88d30fd246149c2c7a10d321ee29c1d1850bd24e0635387b8a6ff48a43d1537d8dfa19ca9bdc8a9123d4de607482eca51f04b4191928f0b014dde3d1929b07a1229e22b856509a6225c45353759162201a9b9c46f0ce54dc63a4853d0b6a4ad29b7c6f90ef2128c339536d8a7e15e2060c27501820bb29b5c91f0f414da60859202a6cf49042f4536588b2221c03553638b6a16429b0c7e911594d7e47d8926a6bb231440352b588ae4ad29adc09901914d660b0813ca6af05bc2ed535584da0fba94ec92525394d4e46e88c0a6a310141f7534f8fe220ec10d534d85da0bbc1388238a69721343f8534984e60fa2437c42310de24629a3c31707a14d163f8884d0601) (q (ReplayFast.packedGroup 6 0x1bbc3b2922a80b3012c02c8e2080bb483c2de405980b2013472483c51cbe314c62a804f1cde0d7433885a12a6201749048e47073639ec4a4878912ae275c19e833903f2381c73189430ade10243a1839503e20cc21cdc04d1c9201649048e4718a631540278e6f06ba19c42d0953100ba11f41ca874329d615b41cd45a1809e39bc0268e4906ba19c402c805d18aa314c39683c52412397c723866f1cf653ac2ba839b9cda5674703435d80b201740268e49009e39bc0298c5518a60d741cd83950716397c2d1859d0b4239ec904866f1c8d168e72f804d1c92013c73791c91cda25449048e470cde199473d89550aea168a4a8c04f1cde472472f804d1c92315498a84a31cf648244a4ce6d2b42391a1aec04d1c92013c7378c5518a60d7411c803103e225242d089d3028125260278e6f009a39241ae8239006211f473d91d11c8e016402e83c51cbe19bead087891cda255c2bb85a3867a381a23ec1630b3a05021aec04d1c924744723804f1cde0214040835d1cf61674243803302810d760268e4904b2397c04080590f12255c19e8e07020604f202cc05d009a39240278e6f02623154629875f00b216742d08e7b06260e540f8832106ba08e411e82592666397c3c4895b12ca278c4ee8771083a0dfc96d924e86bb013c737848500b3265402c816102c6397c3c48e7a80b3265402c805d0ebe0134724804f1cde014c62a8c5312920e5c1cd83950716483498a87431cbe19bc11582310f1239ec2b685d906ca011404392530a5e142a02cc35d009e39bc2518e7b093e020c02e875f0666154c0268e490016016402d8e070afe047429f854510220504431836b071653bc72f435d825a01760268e49009e39bc2d1805d0716397c23e959b1cf6254424f835c92a3013c737959f06bb39b43c495a1136a391c2b0835d1c0d11f60278e6f08fa566c73d447da42a381c0268e4900ba0e2c72f804f1cde25442b08e6d093e11f24a8c04d1c92254419e92091c8d11f6027959f1cdd01760278e6f08fa0174acf8e6c80bb568c703804f1cde26cc2ce8e7b0b460134724856100ba25449048e47067a0f1472f405d8ac21614007800b00b20174199875d023a26dc4078813110622ec22c85bd0c1a39faad1c47d009e39bc4d9859d1cf6168c90a835d06b2391c72f959f1cda56863c4866513ad567e221846888fb013c73789b30b3a39ec7408585009a392423e84a1093e474473a8e6d1c8e18c4332959f0aba39faacfc00f00b201742de845d110622da4d9c04f1cde567c73d89b30106021424f81411cda040c7038561136a1e241e38e5e9367567c73d89b3028205740b08e071cbe1e244da855f1cfd26ce2d180330206381cad084691cda15844da89b30f12199472f83571c8d56860268e49078a397c3c489b50ac211a4736559f809e39bc0b194d4ab3b0cf433289548b47013c73785a32b37058c2ce94d58946175a4a4c141006654c433884868b470134724894904b2168c72f49499292390c2d18e5f009a39241c5815f078d270e25e850a8b47535473d45a18b42168c3a149499cf60134724804f1cde315462989490b42168c3a1839503e2270c11c82591cbe53563c489949387013c2428e6e9363202c08c49499cf6566c0e9804d1c92013c73789b1138619c4a6a8397071608cc73392ab1cbe1e244a4842b13c553566298c5523bb54c40a249c39cf60134724804f1cde31548e48e6d23ba474472386651366270c2da89d6a3bb014c1cd8395262a128432b49d38106020424391dd08960e6ca6a49bf84b208e24d8ce7b137e26c42da89d2ab3718cc740521582ba4852accc1e90419565e3ad92e4ab2b095c33c54a18a7a5282ac9d2090ce95646196827707d141fe37482b69bb7376c83f82872189563e07584f0ab1b03949ad558b896e17daac4c53d0be1561e217917aab0b04dc7d555838ee248aaac0c1f9211d55fe12e8214a53b18042dd929ca86f14fca1b557d920e1e2aabdc76f0a7a4642abcd37f0f7146463009190aaef057c09f5575a43617baab9c3150eee1fda414c24d105155c60b08142aadf01ec09e556d890a1dfc2d248658ede21925dcc7f3177150e63cd9438aad74a7c497922aaad3035c17e80a725a6211aab3d22b0d520f3a2abc85111ba4b5c1a285570f1555963bf8672aac70c9c1f447f98d621fe2a41d483245555869c7846508861692aafc8df1185557644c88e0aab70c543fb555988a2134aaabc8c5123e1e9aaaac7970efa554e18f8742aaa309941e7554f83d208d29ccc7412a524e641f7554d8a5248faaa5c4b70982119a0e6c4290399552629f85d8aa8f05b4aa2c0f303bd550e8c2922aaa830c940918362aa7f15049e8553d8ea60fdc3d148f391e61ee2a9dc60b0ea21e82a9cc39325bd54de29a80e90a1d54d6164821aaa670cf40fd51e9a3d2121aa98c10f021a1d0aa97c4b30e065412a96d5190fcd54ae0b1859d027d13d627a86b709d954a6196827707dd549e08c95258766548e4318810aa07122c220811b2a061162442c83111095486335821caa3f00d4233551d81ba227428f551b81aa00e40a88121101e2004943800901510f160b0825907160f1241ec66b043a11dc449883caa3320d410d82bb0191545e01c80d90fcd54562718466aa27035401c804b01f61fd2286c6b90d9613c2283c5070a19) (ReplayFast.packedGroup 6 0x5974b1481d8aa2f4314b3c90bd2ce63d54025965f217e126c0b6965d071a163cb3d84a72176110423888892a2e370c0de9634acf70094010808701ca071c7265679ace63d540b680250042128c04380e51c9a071c862567382da00940109673217a128c2ce80872cef07742ec567382163f34b2f90bf093605b4b2e8ec500760e3407c8025004200cc027965b2176129ca5380871b86032c04694fd0fea1ffc2a980a92ce31314232565b82163f34b22965aacbb3b140a3806702a205240aa90151eaa43040858fcd2ce2370c0469673217659d485e84412cba42fcb2fc4a92cbd59d62519668ace704340198ce519d2129cb3994eb08d159ce2cf960eacbb1334b1987ff11025972b38cec502923d540a990ad02aa43040a8901500ce051c0128031294e128c25384a9217a42ec85f84412c8a59c4445887f2cbb597422c5671888257c423990930cd256e2b37c5530c52176ab1ed63d1c9959b60af816b261559ae0c38114ac1f583c2eb56698b3a583cacd56678ac611a485d56658232204415cc86307710abe15786b90571598e02787f4acc306ac862565f82da03cc1ab565d8ac6430ab2dd5e521850e361c68253215959660b694a6ac87595c80a54c98b7e5324459438d871a08fc9e290152c863d54b2bc1b1218959560b783c6871b0e34126906aac9b1104238438dac9a0e341239092ac9b33a46729655069a5932b2ac24721260e1485c96431eaa044c0dd8fccaca7129c2eb56518abe430ab27c58b2189593611f964b80620842b21c2532c8642b2b24c0250042129496556478b1243124d8c9b11115590eb23823f19ca33a4b24838b0f02424cb21824120d559260b0823f078d591e11f8031048e094c84995b92159591626590c2ac87043c018834d0421590611c9092ac7f18e4861563d835a069c7aa810b1f9958ee2a9856108ca42eab1cc033087e04fc2c28470ac6f110c24f8464ac6b061c7e6563381b213340545631a18618dc2de88b325a6202cb188ec52baa046c7e68011030e370c06c84cf015158c60c881851b863f34b17c0d92c5b133cb15c08d0151582e3bd8b9e90f7227444d887b25a6582c2468470ac5318ec861562782da589607281deac4754c409f562182d2587e25485d8ac3b0e4c1cc8742ac1f1764b0790c4ac37208c0ec561989961162b0bc103027d58561c483810e85583e2e2960f202a06ac0d88f552bde3f32b09c5410be9584637f87d0ac1f192c863560d895219242ec560b802a02a2a7ec04f29f90d5e0108025010d007e00f8023010d0d361ab834d0e855826246851ea9b34b4ca6c51e382a60cec8f19523aa460482b03c4d10151581603d807f0bb214fc2ed5603888a119aa63c89d1136203496994c702315806027844126c95346034828729a207f4416882f0ffe203c053801102350d661a68210869f04bc1a783590e8557fe8e495fd8df619d2afdc151299957e604a80970d9957de01d81d91046209440595f58fe6002c08d52838b864a0c1dc559984aa56623fac03b0fe957ce01d815509321fd2af8c4410cd611caaf7c163289957b629f85aea94f0104075808689cf139ca5355eb89f213fc36655e98952191c29a54f589161104238845910fe222a5cfc6ff0fa52e7628384b30a0a541c5cbc7032b69104620894f4972b2e5c5ce8b9f0c1618345ca4b97972e2e72af3c5010a061b3216dc2d105b61b32af2c0fd0ac6540aaf1c5611012046aa69c0ad29a65202af0c0fd067a0462aefc7f110c60ecaaeec04d092219ac3f8883b043d576e03f807d08d2576601a8210abaf00f40a7804b093a519aaeac0fd02aa157cae9c11b23be16f2ae8c10b25bd573e0b695cda7a65402447c24103c607fa003c88f250e001c23855cb96d619f45b655c7813248da975c6c52b8d33e6028806d05e20c3a662ccc5162e106c5744cc588464baa632cc65198a33e41a08c62ab93033c62555c7856e2fb415a55c58e1632ba9d7c6e70e524eba5e4c6831791570e26680d9015d57063418b76ab7f12a42ed55bd822a48daaddc341290156e61c58238ab6f038cadac091019156ce0228041056d56c606a94ff811a029a5f6c66329692f9632f8bed29fe2f92632d5b118ca0ce462e55b186760cf46635495878252541e34cc1849a091c66055af807e00f466455ad8936125c69255ab807a093424d804d258b078c96255a7ab4e1fbaad4c7f30fde1ffca6cc80b29b1569e4058120ab4b00ec01f8c66ab47039c16b830eab430d544a449d38e16274a669c251048e334aacec07d00f60f22678c083010a0f225f5c70b19e12f8632f8be117d61a245f454ef8c9a1eb29a5c67d17054c0e45d85c2a5b72a3c54b845715192526331894898134b6c601868918114b6e33f86831809483e8df884ea3e719946554d4f809e012c6404d4b8e621cf42d44d0d9aa61e246864d399a7218f431d8d4a9a7334f431c8d3898ab1abc2f749e38c2a14f42f549dd8cc211a4acb91f293af01d403e80ef01ea4c0a4e9c2c305fd26de2528466936b17e45b249b380d6221c22f4965894a03bc272853492b74d2c17e495582de021c12f895492af4824174495584ba0aca4a8c2370745252612e82109287054412395128ce3329464e833d18b519be69b8d4f0b1a322a2d1c8c7253e0f422d0c4190fa50f160bf817b006d0e6e37f917a86bb)))) (q (q (ReplayFast.packedGroup 6 0x1fca8742e785de1b0417342cd8de20b32726c7b10eba2a72674d4470dce1cb43da4ce7a40a1d74671c6b90f69208649787be839b0734410892f239523460af813f0a9e17ca276d59f09d92246193934890f71984234483d8d3a4dda3f2c6d32a791a563a395788ab71acc3e9451d8292537a1c6c87b2c110cfe0b08387027908d62329637088a141200dc235010a020400d8585067e59121b9c0dd17710cfe28e8f5502063b1419f965106e50cfe247833f21790dce00d92e12c8e14747aa81031d8a0e3407c83730ab6393402487f48ab70dcc11a96470a3a3d540818ec5071a03e427e90bf218a18c408d87f51026013445d90930b8609643c490ac86e708d404280330036161424386692c8e14747aa81031d8a020403e838d01f200ac1b990bf01a639340a180c906d608ac08d82bb2126202441a822086e713f4726851d1eaa431408581c11f990386969962a80370384860851d1eaa040c762965101c2430400d90bd067e591c28e8f5502063b1407c811b102622ec2de90c50c56430a070c01b01c242f219fc51d1eaa08d40408085093a59a486041e789ca02ea070c51d1eaa08d404080852cd1006e28e8f55046a0204042803319ca33a400d848f0916430485d94bf2c1e167ca98401b8a3a3d540818ec5046a03848498259215a0954835833d2c8e042c7e6810d010202141c6803319ca33a4af08809101e20444098889105e218c45d847708e2006c22081ff217619fc23483b50aa60dac2df81432182167ca7540e1a18a595c85687e51c9a08d403e802b009e032415d82172c8e14747aa81031d8a00ec1c680f900620984335883d08ee004c0f3888b11222224969880b107623443f3822106e6593c08c8333067e0eb434a80e104fa084a070d6470a3a3d540818ec5046a021407c803319ce338c08d855308d242ec2ad845711f602b4b2d80e0acaf1f94726802b046a01f406482bb071a097483581e31079593e28e8f55021606ac7e647e58a3a3d54027964702063b1401d8235010201f41c680f90fca006c238888b1112202c3f380cf01a6405485f811b2ca24304b24c64903bd1f963f28dc38cd611da3f2c51d1eaa042c7e6808f009e591c0818ec5007608d4042838d01f200cc445888910161f943f3844101a6033485d90bf1b86139423285530235591e28e8f5502063b140858fcd046a020403e8085071a00ac033815502a6430485682592cea097484990bd20d6078cb078585218a58ec0e08e4cac77032415d883c8a3b147411a80850b0a0204b1d9645ac1e4302b21d5fd090d538608994e0ac77593c28e50b9899e227e045963a8a3b227c856851d2cae405411a807d23a61934863489f913e590c86087892c8643040a780f9093a42e2b21d657202a147432482352c830204b1fc07d03bd58ee06680a88a3b42fc28e8149113d147628e889f913e3b12b1ac2990d99147601d804b071a58ec28e849b250d1476b2b901501b2370c28e9634ac7708d404280f90066203c08d90c30aa6599aaf1c1e30435545e2518086846b08d40818f55113f04147e6851d837a431211ac38d01f200940108ec52cba545c860849d046a147444f815f2bc642fc0799649010e42ec25085612cc642f2b18c4c52c55578e76295172182594411a889f02be1474a8b90c1093a5974762838d01f2009401087f50236013c024800f101e42f4726888301ca021c24f90bb2c8a1162985c38b078d227e11a810b03391476a8b90c11d8a594428e90bd019608d4a8b90c1093a597476280f9004a008444f808702c242b43c496472991227e28e90bd2a2e4304b2e930b2c8e227a985c51d217a545c860849d2cba3b1407c84a521761104af1888908e2545c860851d25c3591c85e489fa182127485f80dd2c62405228ed51721823b14b28965d1d8a03e408d80cb046a545c860849d2cba009401088131176147485d849f010e05840af90ad202a1e24b1f85c28a3b08d40858fcd0a3a598480a451d902622ec4078883113e08d486280cb2a2e430424e965d02be0d5c25090bf0c624b84b22845f0d12147211ad51721821274b2e8ec5071a03e47aa804b046a42ec2b087f52c9e046c40988bb1012205424e94c9027216f43c4836b03ae42b49e29014846b3d54a8b90c12c9e590ca8b90c1093a597476280f9004a08d485e849f2616370ca5390c302d6157c856878929914c2e11a90bd093e3d54025951721821274b2e8ec500760e3407c8033261642b40b58357019603943f787f51c9a4b4cb1d530b893a03e43c490b9aca2532211acf552a2e4304b2e8ec501f208d4a7888171016594408d4235846a370c018836b2c82545c860849d2cba3b1407c90b9261659b41df8333023220244448476a1730dac2378031242e08e433987350e6659aa11ac03106d63d54a8b90c12cba3b14b2f82352ce6036406690bf1c9a5924171816b21720dbc8565673809612741c680f92ca21fd2b2fc36b1eaa012ca8b90c1093a5974762803b071a03e4985966d2c920efc85f833301b24c72b20c6690cd65902b1dd63b011658f626280a8ac530b8c9ad5517aa2e4054b1490bd0946595c7aa816306ae58f40719015218a06c47aa810b033158a6a8b90152c5242fc254965f1eaa058c1ab80e92c79597ea8b9642ac535974762803b071a545c80a80dd29fa2094a8b901501ba) (q (ReplayFast.packedGroup 6 0x43ee87e855f0ac643eab66ce3f1e6e071c8324e61836206b473056cbaba65b2a76aced50aba3b62b65d02f1e52071c71b55d3aba63dd40da8e12ad9302e40d156c79f6640bc0de8f28ad8b3a1475881c71bf936c66d88d6b038e36229cdc40327355b0e87481b11ec15aeeb5d9012ad8301f403d83c6a1673f2c85a85e121655afe294850a87db09cc1f656bd8bea17dc3a086cb07dd5aee7e581ab2169304e3448c12ad731ccc2fc56b789c213a436656b58a7612b42f7485586f6215448356b38fee236ab58c33f027a049c1b156af8d661afc27556ad888a11aab55c25f078d33ce372954c99c7338c1f74891885a2242650c8450dae1bc413186b1059a32840da8cf2ad53111423248a180d6228428f56a78ed216d43c556a582d204bab51c057090600dab39c70305d1443e0b1813ea20b59cc2f94f71a2223dc42c79104a1fb443c76d856121f95a8629d85eead3f03d4188444d889a154293ad2750d9617dab4ed2012d374b7c2d75699aac61b048bd569789ea13c402384b4871b133c1c656958f2214ec47d569381ce0c42b48d0e31d9e1584867536790ca14f43109367124d4e5e1359396ad1f058409f568d84e208b40fa568b8d5248aab44d68704d60c8c10481f508660b4c11194f72cd617cc3959494ad0f13041e285f50bee153c2618036ad0b08c40fa44c18a9a13042f95683896e02e4b40c6e909e501e60228079008601dc1e3835ea79312b430393c9273959fea4a8360acfb00dcb3dc0572c1d59e6225960eaceb08240fa56738e7a1b32b36c32126a9219e2998866acd759ac3a085f2acd717dc2f9872b0a9a0d8410483c492471e8c94d8922acd31d243a78bd4accf098c9835441a8821b04a87566384da558a8d4c62502ea1efc3de86a90d4e1c648d454a58a525292b30c7a3245250c2b2fd1a124525092b2ec547272952d6374907f296a0ad2489c7b30d6e244ab2dc3fb04c60bd48d093071087210c490537fa6fe48aab2bc6251775509ea9e929b284d554618b83f52aa12f263448bc8abef0544afb528382b64a0aa39c65f28e5500e3cd9402ac131b1cb04539f8da64e7a001c48f00050e3606c838ca9930554a64560189165802a69c24129a5577612395dc869f059c1a74cf980e233e2a93c1532a4d4b060ac92c0a6231e6c988531580ae4c528c6c793231955ae3b8956a9d8b1d4476246958eca1a520e6c6270399544e0a59512a9771a8ca5d53f98eee4fe2437c62510dd4ad63aa92b4ac8b0c64b22560f8df2583aac1c6ef2b054e9e0b193a69efb12747be4f1582a63c526c8c4a51b2142ee02990ba99d3105467455e182a65782af8c4972be156ee12095baaca3054408d5521848e5482a99c24b2a6524963028924a8c303b4a3053a982c64ea2a8ac4a52a2953ce20994f299cf101c673560d82da5832273c0e309cd0d6612e8358ac2f0574b0b564f8ef65042a40c2412901275e35a89d6a5d71ad49755539821a54e23d7c40b0f5d530606694c0a8ff096ca3f549781a6525a290c0df0a41523e0b0948e943f1b4c50f54158da65052481c25712052e5e0718b96aa9f0954aa7405980920162acfc49f2b3d4b1e3bc92c6ac8f1b948c1521383d2484a8fbc04523ed55ae20e956b243d5916132841d079d583e3bc8672ac1353840508182aba706b40d88e5caa1f10bcab1539fa73e560a7bcc3251ef14abe25a92af02f20fbaa6fc1552ba5534620a87b2a9974a7c49087a4a97f1a6435094b8a9571e0433d52bd84be4af2a48c467005e02eaa30c25b053e0c429d4c59f02814e9e1c5859902814d2625485d68aef1b943da456f8ade15dc3a14819805a02ea003c77f0cf1000e027858d2956001c001881902714b86025814f0fe54b2e12386652183078c0fe50bd8d6e142a7c2c7030a113e0607e815529213df60ad87890b85003e01f88810fe6003c22c4f5581ce4d6a7a4c6c10d96143a034c069092e3dea78ac33d02413a2e35986c1056101a603484911ef93856033806329a1364602380ef09ca021c63ec02908cd1a06425882680d3122422190c100d2154c23284e51f061a04745855f1f0214a42ed816d0345079e07781e680d301a478a90c109fa42f2034c0690d023a2a04fc0a1013e1b32340c4890d0212747c046818ae6567a034d3491b2212747c08f85218231f479f8057008e019c031806909124b2c795816d0c924b8441b8535098a4e9c3ff880d0236048400b833d1ece24048f38f551e920a1ca6886812996087470a82bb26b54b86033806309124b4c405811b0242004419e80a71ece0a1c4808f54a5974b848604f85a1823e1407980e925963caa9d3c89f09fa38529a4d0c1030e3cac970c4fd1f0a4b2e0da8e14a17b38540e08f849ef30c8c01b4c7da18231f4244959e98fb122422195152596364402b804718fa31ec2a992e109f613f427b86cd1f0a3854045849d1f0215cc74590bd1ef14b8624484432a2a31f463d84fb09fa13dc3668f851c2a027c0e08f14a17b019c031827d04d6518485e4f7980ae019c0318c7d18f613ec27e84f70d9a38540f5808b217a202440280bf0576072c0e0827b1ef20f9c78a52cb8886122424d8f7f218b139423350c189363dfa85ed4cd02363c5407c809f006d42ee0af92caa15b1e6c9d35093a6aa47ac835c17d02f248da7e6c0e7232d3b1630793a885df) (ReplayFast.packedGroup 6 0x2a4c8d28a90a8532a4c54b853b28515fbe3b594bea67317d42fb872b267152fe18c841d297e1e8cbf797f0b00709a41755801854205bc32957ff8efe1bf433a42a18ca64d2432a4295852a0a84366568bad160f5abfec1052d49201e32d8457100d4fe621493f8897302cc25c84f0aff71b2417648558ed60eb418a8854aff305740a05449875a5122bfbc26d06113e962da81371f495fd62f997f38e661f2abf8d4bf26fd550e29d9542afdf245435491bf243d5fb6381941caacb1bf4ab257dfafbe1eb2bf5c31907ad4f863b585b50c464f82bf2c0252fc95c1618c879102ea5bdcb828c54ad7312f4b5c9220a7d30fe49f49799a5361ea2aa1c605293f527c34d86a32a861e8242ac8552d4d4fe69fc8627115e5e622abc78d0e960eb41fb953d1246246c3568556adcf1be43bc96e6a35b051492c91acafd321441a157e78da61e82bf2c06f025d5b9612f91f8851f1b5417a96e5051d4f9e32d93e727395f8e23f844eae2b0eb4681cd032e295ef6bde835cafc312dc2bb97df8e5617caa5dc3ad083a0c643b287932ace52ec2ab53f98c4e4fe2beec161028115562aa92d6a73f1bbc9cf4c5598aa0f5abedc26507f2522c94d83ceafb31034bc757d7881a46d2beac6252fa7106c18c87930a7605d4b7b85f112231abc35591c71221527e3c688fb25ae249c48d949eadef106c18c81752ded5f463b288eea36f46dc43257cf8dde21929fec7910f7224a49fe8926ae7f1e04b9f57cd885648aa907c31704ca07e41ea920f06915f2e2119550a973108437b826729714b263a585390b6a1fdc96457c98dee189491e57c7a5ae23042f452b38ace4acc2f457c58c0650aabe1c3d511b746fc46d4ca185ea3282be0c68916d55efe0ba879328465bdc43497030be15e26bc486bf24915ef6493919b2aa15eee1fc9793267d5ee60ba8605230e21b494f88c512421ea434f96a0af6f1b0415a57b596d61a245b757b3845a0e7aa4fd49f0f41450e2da9142a76f49043f493b72d41300e3448c02af631f8491053738ed216d429c88af26e61642a45c3f9291524161fb8904af5f1f8497c57ad862e4f9ca9e57ab82ea4734a1e57a9a4365ce2bd3c6d10d615e968df9418af4706740d1809303055e8620f9426af3f1be4366543d883e50f2bcec18126a95e6e3079328ae270ca4b895799925223c2bcbc77b0e855e561328922af274a6c47f5791894a1412bc7c1812d795e36022804306cd5e2e3da86b724915e263bd87d2a6874d0c3de4e4fa02e3d5c0d68e4eaf0f0fc439a87d2af0b247c99457838fbe1ec291ed23d11cd50ae0ba8625285617aabc0c8c511cd5dfe78591730ac2454a9fed2d724824ff2391c78f0e455df63109380aef70604ac55543aa862452ab3c8692acd1c8ea5d872325ae4a7cab3c9292acd1d9e9278767124d52ee35694baa99710144484905a9962412bbcce63036a40fabbbc7652eeb18949c0577384ae0c22bb8c77b0f9d53ee03f94faaedf17cc39987d2aedb1b94bb5c40d0f655da689d8e63038e3e1abb3d2ad28254abe1349264a127103c190826d212623d410492aeaecb1294236576382ea5ad2bb0c6ff2b0d4cbe2fe932f282528b6516867f145d5d7e2068890aebb05b40ef575b881a5d66136950eaab71dacaad5757863e049c1de8362aeab1be4339541d8dce4ebca0e5753894e11b238bc1750e2d22f645e88e6aea303948cb52b58a764ad2ba7ccf126ad46b62a791acae9b246c46e96a6ae9704ec2a58114ae931e0c9885747901a2272ba2c16125155d0e90d939cae8314a4328573f8df619cab9ecf790e855cee332845aae731814a0956a18c0a5a829a8c32126a15cde24d87f2ae6b1cac2fc57338e06142aa21c77728855cc60dc8e7c843f20e410f572f80aa015c33d572d8d960aca2abc76b0aad5cae25684d68aaf0c542ab5729830259b296ad2d50a3d5c9e204917eae4b10148bf5723830217eab90c0fd02315c7e01d803f0ad150fe193842f287e561ab4cc42f2d315c7620c92c6ae3710648bd401d90760072b46c3292d195c6625e85f68e0b115c32d84ad0c061b5444b86b10e0a134ab8bc1170acd557620780b90a1a4992454d55d28b1201e2b288a9100d5c56a4d96a68a8f151c3a154598c065162b89c32b006d441638184bd2d0e09c488257118f0219e2b87c5ef2e1b1abc1e956a78e965a9a3b3c74b0ecd5c2e37294f2ae131c0c2825707a9ca066ab82c8690bde5c0e35592d6ae0345e4b5542cb908a5b9c16556ffab36141aad9c0b921f656ca3b3c65d0ece5a52b3ac3232ce91c5e29d86f104ce1e4c36a96b524461c5c38f96f6adfb1be43bc8674adf71bfcb5f56f9820a04bab7bc7931182231c96b929f0d5a0f5a2abc74b0aad5bd62538464ad9344540e08e5aad6b180cb5a50fd8fe6547287dc40f03b6049cb644ed5a1f63b5487e56f38f2605d4911c603095a488aad9c6e90d82541c83f95b30416219ab3ac26b2ce95bc635b86cb056d5afe25996beaddf1414b76c4f5093e13b2b75c701086645eab74c4ed016e02cc06456e7842e19d2b72c4c70e195b8e36a86d117555b8629494e8adbf00cc0c156dda9c2060ab6dc2af03160d7aa17c76b285d5b6607680baa447488cb5a56d7a0463ec40de8f26adab097c18456d384120adab68c18b06aa0aba71ecf35038e38f2b67c10b067d))) (q (ReplayFast.packedGroup 6 0x1652be9c68916fd5e2e3058b36ae0b1d74209978a9deb157477a53b980fe4ee22efd1a50bbd5a5646a863eacaf21a41ea45df91fa177cc07524f8d122d7a2efc74b0ed614ec2ef8605157128663d086d316f1177e92785fd2f6a180c29d874b0ed60c643c9965717162cdcbe985df280252945c28a190cba1bb4b35c2650dae1fe2b2bc77b07960dac3ea9333086a1f3a403c74b100e1a245995543953628cc17a89f6a8530eb451953f98ed61e2c1d6981aa5531a2454b524f8ed61d2c29d8ab988365c1247ec1fd086f2dfc3448b8c868b099c1e741fd868a1d2c21b81fd083a1dac1ae97d516c50d1621b841d03fa4aa41ae9657068a10dc20e81fd25520d745b7861716c51d9e3ad97828e231adc8c1443783fa10743b5922b0d521c443a584368e2307f420e835d238a2d122aac43905d110deb8c84bd02e623f21a2c629083a07f492792a906ba471455c41fd8aaa1d2c3a487110e8a10dc0fe892b068a15dc5a08a11165e2de437791c5121a12b45af45558ece155421b81fd124e466c20e876b063253cc35b909704ca0f5c0b985f727f2196c344969516c54fe6bea8b5ea12f285467dc68914211d9e0fe85550eba10dc1a2841d0ed60c643b394f30f621b3cc0f892723361e4c84b8a1104ca0f5c0b991ab0c9654fc0ba8b5e8ecf15540fe875d068a1edcbc14555886e249c8cd841d0aaa1a2450a9551153515565089551152d10de0fe841103fa1b9c1a284370e8a1ed221bd3f90bba0dac1e085551252237442c8927083a1edc3b583190f260f2cc0f94290ece5a541d6865b19f60de4b538b5116ee10dc10b97fea7f3603c0fe86e7068a2b163da85e58e56468a2aac1fd0dce0d148c141fd924e1fa41a2841d0ed60c641e581fd0e8e2b14c03855525c6179450495432f362834503965d27f2282a2f2c793304228422aac5e503fa1d1c18c876b083a59ac2aa9543303d15562aa980f96be15663448b628aab603c2aa83a90e8e249c3f4892b11be24a41a2876b06321e4cc118b2f164e196c36c939d25ae156429c8667165207dcc0b835eb0471d1c49387e92f36607e5a0981d8d122d122aac747124e1fa449488dd10b210743b583190f260de43c582172cea60745978b270cb615549ce581daf3625ac4b49686acd717940fe8ac507ee1d1c49387e9083a1dac18c8a8f2a865e6c549980f151917960fe8747124e466c4948345083a1dac18c87932cd61794c0e812d30422cbc05c81a102e652bc1eb8b6b0d5a603496b853d16a159ae0fe8747125223741a2876b06321e4cc0f875f025a60845af897f13061504a9f85810b62129c3c5954b075259aac10c7470db2425ac0fc1fd303b2b141fb981b952e1a2454d5819a38a2a4ac0bc5fb2492062cb78542d8886119a0fec1fd302e249c20e831916b214f431081752847466c920942c83fb07f4c0b876b16921d2cbea41fd8b0a605c2a9981903fa2dccc068a9e83fb249c8cd892911ba2164428841d0ed60c641d6874d2aa20dec1bc878b093a091c0a785bd117222cc405851d068e508c0fe5819b02e1edc31487db0c2e10741e5836b0872451ac0bcb67302e47145ac93f91691605e8d28b66b02b05cc2fd58138a2a1b543864a1d8c02183450e50978ebe04b432d892b1252237c46e92d70a6e4f442c085b108a2199c3c581f7212d603e25b93b32d06129423484470be549a63af85790afa118c934568b8afa16042e78466a85b50b42f8549f88ce16022f2c6df0c0e5014994949f0bca24548c291bf2d15601e1fc8ac4afdb1d743d85645917620ca486c79304ca1b5c35848fd883a0c643c983d7121a17cc43486a311f9559e3ca97eca977129c2c054b9a9ca5b6425f850aa4d304ac0434aab88a216022c3c5c50c9d0d161f98aab158a161c1a2892fb00e2a7a2c3c3f30b0e591494f892f0c3e4aa21a2c3f3083a0c643b5956710b22144a5c94bb075a1d341a2834306f60de412381fd102214720fec1e303f946a62db863e8b0f0fcc2c38aab158a2dca48cc919233a46a22c3c587301e49a48e283f3158a2aac1e5827d2c8a105c94f892f25526034c08cb670c422d62c07c3f3158a2aacc03458787e62b142c38aab153d603629f85c527a1602e94f892f10da231429e86210f82602635385f0b00f103c50c57ef8b8a194a934caab29760fcc5a48ac58ed62b1208ed3bb02392b163a394be8b0f1d342c34abf8c2e4cc2555caab24d21d34c054aab87e6591494f892f2552187c1f99645253e24bc95482652ad61bcc37792690e9a52ec2098aaa95732e045b78b630c4255b45aa4aab95562b1455f91c515721884558956d8a7e55b2934c3f3083a0c643b5956711ba214439185372fde1d6cc0383ad24d20d12c03d80b2fde0fcc3b5841d06321c8c13298092ad61bbc37998070a6e2e045b1853d16aa55b62e2956cb017104c20a89f6b0130fccb22929f125e6024954861f07e610748d48b5cb0130fccc03c76b083a0c64c02d7f10e455fbe20e87b707960dacbf78333075a161c1e086290fbe10e487b41fd907620c410e867f03f95fbe20994bb151d49a63c5811724d1161e1f9876b083a0c64391956711ba216442894bb075a0d143c5837b01f612742c394dea97752ec1f9874b2fde1dac18c841d0e4614ec5b397f18a6e468aa5dc4130e960fcc20e876b06321c8ca5d853b0a72) (q (ReplayFast.packedGroup 6 0x2e0c3b697748df71bec3929432a8b315a43778b88a72b1bbc3df4569a8b22dc49ca856917224b743d0875f0e521c945cf86ff2d7e02f420c852909662e245a38605273a247448a8845237e52fc58992330862285c52b964584c60bd416654bf82ea23fc9c58a16a72b2d9439593950ad15166314972f17214b763ae8b8e903b04dc40e45698eba2e3c2b4875f168d1c1631192dc8ad315a42f28b648ad32e243d094bf0ad2239c59a45698c0a1e849ce83330e8a188c30c8b350507246c452891d112e237c302853b0db21e3422b8705281e51642b4856503ca1a34345828302aa07ecb2285c0ae875ea4a9d572f8eba1c94bd854bf8c0a5d0a3d0c7a116f546363b894be90e349848df918c8f431d7c3d08b4086070c0c423887107f94f8637b97cc8f431cac8d1984b0f421d94bba8b5ea1271ba484947a196ee1c945bf92c70f4210cca08984c8f43612c3a2985f2f6a2dfc5bb8b790da65cbc5af86050f42246c45786f914a2618cac38adf27c250d45a858638c0a1e8448a91bf24c22c340ba918d30ba188c597940116a15cbe5bf8b7712fe1c9437c972f30c66134b4382310ce9618e5bf8b7712fe1c9437c972f2e496186369953ab0bf2dfc5bb938d0c521d743f0585dad6a616e90d9668af275e4ca4553b78c0a4eda849d5b321256166a9d86192f51615e23f85ae96ef2ddc3418b78b0ab1b043e9584db09a2c32c29c423161961468d18b5eb09f01e4587584d80f22b7ac25c75d16f961262148ad2b08f493c5b25845875e18145b15843968a61065a08689168d60fe341867d182146eebe885152375557e473955f281d60f637f8504b0771bbc313876f0f7160e628296dd8946121a388d6132542063438854af8eb61b94b238581032e13ca9b5c09f2db948e6078831091af517c28e469991ae48e4a5787bf118a1c3c34c936ab06f0a246fa5835821660ce04c8182b0633a040d68faeb05f186cc16c76f11dd40260fc9008b05718049ce58298f7e2494493582782da021cc11c4a30952141ac10c3f32c8d4b1612092c4b03f129c023805101ce4af28d6c40b2359606e0de8f72823b055407e811cafeb03b418857f1881a591a9aec791266a14f49ae57e9825a1d7c1b357df83025c62bcfd3f307f607e4bf4891aa88f10f4a23531f8c464c7aaf9c0d92be55e6e202812d0ebe4efa9d6c27327595e164629784aeab114408b8580ae9b2f1cad8573b88264972b8fc57b0a86119ab8ac0fb0fe91ac625686b0adc709941fc8922ad0b0fdc550491988462462b3ec4972e7547863cc91e0aaf7185cabd540f8eaa503ab34c7512f3550763ca941cac771b4cb71552d8eaa59a2a68c3292d094e9e08793a6996b1f5465a435983da0d629fcc04d2a594e8e3a693a2a51f1cb494753e9848e58ea964c4ad0bfe135a8f2c415235b1b9c8c14d0382a21fd265accb50f5a5f7c39286bf0f9532d635986b72fe9286639985f292971acc93c48c78c0a183c5d048558dce53422efc6892b81165646088c725ae4a7c35683d486e71b849f44079b03e14e41b980790e961dac18c879306d616541d696a7121223ec1e08d0a8b2b01e4c0d45578d122d521b9c55700f20dcc2ef874b0aa61dac18c879306d60f0447e85950a7216d442a97b50b5a1824b8a8a8c90ab177c1b9855711fa165403c8cb50c1e2a349648b328b2b2ca4304860f0b2a5ed22abc3730bbe154c1b585572f6a16b42dd85fd10aa46b4c0f85bb23c9215603c836b0782177c3a5876b06321e4c5498b4d075a14e4681455791fa1e5c03c831927f212dc2f9873d1432155c20d88552fb6253c4a58a9b13ee5a1c34186e904d65e7c54c4557943201e42ef8b550aae2a429fcc07906e6177c65a860515262d349648b628aaf1b4c2ab52c9875a5d343f24855883604dc42a407986e601e4bda8609107a0dcc03c97b50c1617f42dd85df0aa616b41b5970b16b22d9c8d691e58c3a04dc7d34d3b8f9647943e7407986e634ec3078079107b2ccc403c689165d01e61b98d3b0e961dac18c92c92b164e540b9853700f20fcc20d883c80f323f469d831906e64b24ac584c102fe05ec1b5807908365f6c9fc86830d12201c013967d1311201e9ca80790e7a562c0bd817f096e5a1c4038a10a7f34e5439e958b02f605fc25b898f142a201cb4352c98c0a603a69dccb52fda23f49c68b850d062e2a65ac8fd14331f54c134807ab661ba413591f086e70dcc29c853b0bbe5fc45a645958faa2d621d7c7d517150dce40385df0aa60dcc2d68d490e9616543b5879306324f9c96b83ae86e71d2c2ca876b0f260c649f38373075f246c50c43738e961654403876b0f260c649f385df114a22bc46e92d72e3e15943c5849707620ebc5a897d51ab618a46a486470c9634ec1b98cb4900f1d2c2ca83190ed6177c2da879327ce2d422cad8210bbe154cc0f98230b5a201c5c587e10d0635442ca8b84900f201c6a4874b0ed60c643c988fb12124fe2403c76b06321e4c3ae84132e161d2ca7984111a921acc47d92c91212201c08b96a716f20ea4341835f06c6601c5bb459591fa1de43a5876b06321e4c47d88ad2eaa11bc09b8594b0471d2c47e98213046609e5c598258d122df2c11c76b06321e4c3ea8d5b11f624249fc97ed88265fb2c10c5b5303f177c5aa98178d122d42c03d1f70e6a19d2beac04f0096) (ReplayFast.packedGroup 6 0x63fe69280dd02ae33240f195af048a013410d88352b5a1f9a98ec0fb263963d61998bed19920cf4c7a58fd8f1263ee693864b1a590016122804d076a2174430883504360014c7cd5ad250d63de1b58371277a31fac7ac33918ce064c68958f385ae56d2c78c1951a2563be06c8c2b31da034c62358ed8d861ad4c75c4eb29c963a60d88d2ab1cf054408c58e5b14609f4053548185165202c54c6c50d6a62a2c5ac0433169634602198d0b1c719fc33e8b88b1c306b461e58ad834a069c61d55698cbe198c12b8238a8a3048402784912775155636286bb0cbe47442aa53d98086198c3308099020a00da690c08d2ad1345e0ba86190c024f6267accdf19ea348268accbb18de30d4a898c8a998f62b45c64c299a2e331c6728c291a2a133c143870b28a1637e0c9857cb1bb1ad4a7958d9b1b232b2c6dc287237963663358c9eb1af0974b2a58d58afa21eac69c497093a349ac44c16731116346c559214937f197c33189beb19f13448de51dfa3be170ac66c25f2d3d41ae362873f20d533d61608cf491b7236caa858a38cc6628ac65cc2b099e3492c64cb932d0a2c5ac63cc2119460a1c64e58c5841e0d4415a54878e7a1b1439f86b50cc6198415981970162063ca4358c3993a329419c8ca6b1830bac21d58bf8496093c66158bd9a6a18ec69858bb8cbe19842ce8486b17315ccc57506ba0d60fbac5bc7310e7e197c33183a1120652f28f9d1f3193962d60c88185261962c63318661316162ce35a8729032a1ed261bcccf19ea0a1c61b58b1878a4a42c57c4a710f562b652d82f5143562ae0c68125032e4c32c54c1970565629e398873f05ae0b541cf58a58e621cf432585a4853b198c14e98a384b6083ac50cb7f0d122e42ae2d5c51945627e21b8b90b13b1b0c39e86b50cc21ca425284a709e215f4235574d995630ac64980d502a25d32008c0112ca1571e08595c6b137167428258998a7e17142ea56d581e25b5295fc4a9257d625e8058db3050e4092c4ad7b516e1624e52682f51419596e833916d0c6a45da5b5ca95141e2dbc5b98a4f2cb62daac48d0e121120a1c6f7588f8d6642f28d7c53f0eb646bac46c63922d155f63b286170bfa1d2cbe693832af9622ebe6878a8bdb18642f6588986a60efac43c7250e56620a3e0c4bd0f815a5637f84b30a1d4cc6300969524821fa499887133011621625184a90a09620e02980570b5d5a7639a969cb10314a427a587f8f060ca43a1570dafbe2c425efc1810bf62d525eecbdd0d122f7aa8bc5890b1a3eba4b4c96912d6021a9fbc10327ed4bd602b951697ff186430f8bfea43f1b9c3da51218302463a40ec31910393b9e8908ee70ac244c2146c927233624a4428892b1082237c36e8265062e0fd43ab81f9243e0a341a1984b0692199c24b825125e9473eb8691ceb0fb14a4327584f87ee2462c05c157177151e6373840b04da51e43da58098c0e4ca213cc0c926b609e2732c1a71cc91f0637f850e87af188429e980b28460f5c49386a90f815e9e2599732af071dbc31387c0ae7b1c543d144c381fe1e6436184c32e795cae29c876f0e4539361f983f51c995b8e3b687c0a96f1b84b7154ab8df208c4a5554958cb65e9a921c0e7061d1fb632d86d92486486226dc7ed07a9135626d869f09a9515636f86072e554a1694281d8a7cf104cbc147bb8f764f9c38a94b6a7cf48ac38787baa6f71074ac149b18da61e8a3d0c6070f511d7e8f287e08ebb0964a4a459181fe0d9c1b1825d278915668c292610a7a1884c0488648433109410c4557918a51522a3c093006d11ce3cc8546824703fcaa08123296246ca229d1f70ce90d16c278ae085074a6c1a240ff86661d143d082830aae1d7c3b485390b6a15643c8875d0c0a4dec9f3891b114a22bc46e868f0aca159c3c5845301fe054c33f85390c4616444d88472b0f717f48b945598bca1e842ac8282a23f11ec2764ee59dca158c88f58718d1261c2c3cce5f1eee06b48185877b0ee2b8ac3ad875160d61de03c8b10b0eb01e456c4b2395fa01e45915873962a01e457352c5a86a2c3a37dc04d2589155e3d082830aae1bec3d0868905051bee14187a10df661c633f8b80b0df10cc5cf586d82ea506439085eab0d714f40ba85f0b0d30fe447f929b243109fe392922084930fe450d41e5849209fc0f281faa6c71da49b1586781ce0b54bb9586588de583ac31c421084e2b3ac2fc42915b561362da8ec4a6f718149ce4ec588ae59a49bd8ec4b0970a4c06b828c8523612c32180db01aa0a42c25c0df01b20a42c0ed81d0c8e1924834581da2de192c82d5383a4c24e0abe6c5bb2f691d763d082830d121d745c5447f88fe1412bd8c15703b24a141d9475f85061e843af981caf53187ca12577d8db254eab97d1a316c952663df87bd0d525262b4dc07f0106077a9c0c539270152fe39587250b5d51d607d814928e94e062d985649153115c454940ea5bb20bc4304bcd8e561c94b4d85a4978b0be428b870c850717941418b648ad350d45c042838ad218949c0856905064b743d0875f0e8a2f14abd8601176a4e7448a9185252650d45e653818ad24b749c0876d28662d5ca2cd4351705225636885fd08ae12b44738515112950ce3b7977c85071d745c794590c5215a43d0875f06661d145c48b470c0a4e7448a918510ca2d5c1418b352802))))) (q (q (q (ReplayFast.packedGroup 6 0x252466452c182d601d40778041018a20ac0aa81491a4e31fc25491e72176335412e8cc9032a344c14295baa4ab01d402080fd018a202c12f9255023205540a48d2718fe12a485d52558cc651fc664834131e1211e655836999260c060d58d2a80eb0314415803b06023354026883706d233ac12188471956054492a82bb0586311cadb8075108e0c0466a836919d6090c02695ad007630ac40b974c80eb0da4675830119aa00ec02680c5105620dc12188471956054469295ad24aa0b0c623805105761c2c3f9889d1016198c330935b013201fc03a807b006e03e496085232ca259bc69352559a4a1c2cad69344908f0da467580c510560c0466a883710164b4c08b86c30e7a1ad439488471856061c64998b31a52160427592911f0263ec5ca4847814a205c96e80ae902f198c13e8287296233221b4c0c510560c0466a883725a6205c62383691856022c92a8cab014e09f4c5188471991495640b8c470366346c92a81a718fe5b3c6494369902e311c1b4818f192606540d38caa86d3198ca3f8cc9102e097c1808cd5018a20ac40581170d761b1439f87291a260d9c1a095bb04fa506c0498c9301fa04640a88149195631fcb6a836905e1506e36186b509d65b626e1c0fd31cd205e062882b0602335441b880b00a2222c6648817195605446e18041012248dc07c941b1a2651f61a08118a8371b0c35a82a331d5370e1808cd5018a20ac41b888b2b5a205c655815125a630ac6e1827d28364b76c658d289b87332412080e704be0c24a3e82bb1a36010c1b5837718fe0584b55488b80a2097c06292d30cc601144a4820f28fe0ccc13e8c2b29b253fc0a48c932b8e31fa40bc0c510560c0466a8cc9102e30ac423c8471a260a2cadd484798560314415830119aa20dc9698189192634a4c65962a902f0654c7688171a2520de692866301be034c06c80dd19d6311c6158cab032a51fcc768d131992205e13e95ba818b0314180c9bf07160e1463f8d1b039234aa062c03b19aa013441b80c518fe052412395a50fde0c044238d24860333540628c7f0292091c01d804d2b4a1fbc065883711160c0461580d701aa205a445c88b095212846938d230b1a370a423c0df01ba205e6758cab04be4f12180c04119aa031463f8149048e00ec02688172b4a1fbc08b87310e7a1cfc39b865f0e520c046938d4b262a348ca7883771a36495467580db01a232ac62380510122061cade430199aa031463f8149048e00ec02688172b4a1fbc96e816f01f6052409c83771a36495467580db2c9232aa062c0c52b5e33aa062c6bb0d8a0bcc18082eb018a20dc0b086c50d760bcc18082eb0286211c66a8243009a00ecada8cab02a25992adac161106e1b1435d82f306020bac0a1884719aa090c026803b0e62077cada8d2724b6055427e87ef09323492adac6bb0d861924c4d48478e62032c06f80db1a4a32ac27e81df0c92496a180c3010196035c0688c2b2b6a311a180ccd504860c0468d883719aa013401d88472ccb640c3f748478d8a055469395d1086a4d441e0430182c220dc66a830105825aac675430199aa211cad78ceb0486599469280df0e160c02b32cd2d19aa56bc67582430d7610640b08837009a00ec39899030fa659943f780cb01b632acc6ec64d03bd59960a88cab0c9a0f04c6e87daab5f0584b55883799aa20dc39886bb0cc60dacad783870fa634b412396650436078c664825d041e4ebc3ec56659a360aec16482c1188e33ac12f9242ab5f0dac40b8c7f029203ec09c92dd9a56161432f86610b16163c69396dd1a45495692a8c4701ce0b5c9ad8c93037a34aa92ac1c71a552bde02682470fdd0ed6026804b19aa0e2c63f4021800a0aec1da836b06da63dc68d8021004a10d492a906a876b0ed4c7e87891a4e2a260b692a2876b34b457b82172cca2a2466481e32b5e03c412283a9009a1cc439f83a303be640c3268d2531ea0ed496e886104fa63bc9434af78cbe2becc718af6a5bb0ed496e81fa951333241d4873f0e5205940af8c6706ca52f419e8a88accb001415d825b01e20c3a002cd2d000a051c0ab815b1956349c32592a2800b63fc1d482170cbe0014a5e934f95be2b8433e8ae290bb004c0534043809a4d3a002d8ff320e21740218245009a014c081923701120014b32934f999256bc0f1934eaccb198ca3f8c2b00722f1cc724005842e1cfc39883a932120e7c42e815d31fe032cb328cab03be63f43268004b2134fdc42e58ff90ba0dac1b893f718fd001669283a90e7e198c39498ff0666001406e80d9195630aca3f819506c1641ec8195a598fe56b42488d2309fa34ac0e38c4690bb0ea45f6885d06e231fcc8195a4accb033c06a8c4718560b5c04880cb01915696b328cab07522fb442e836d1a36319c664833d0e7e1ca41b281532b4a0914026865f14662a5c54c82d7188e033c9438861320b19fc1dc59038912634c2489901b176348ab32c3a917da21741b88c7f18ce332419e8153048a03c4c7b80f902be077cc7e966497db1cfc394829d06c62fb242ecc6702a6091466481e3067a086c41a885d076563fe1228bed1992078c10d883510ba63fc65598f53202319c0a983b2b2032fb466498ff195663d4078824503c6086c41a885d02ca640463f814d076a63f40ef590182ca03c439e87292c2e48542bc85c503bd) (q (ReplayFast.packedGroup 6 0xec60b866301b2008408c8333067a0cec6648bed2412084c6758cd5297a56b413e93af06e21c2c8de8af505fe2bf426382c5057a1fb2010c04b008633f40a9803b31f2203a005c0051a4a010c67e81530076014c03a82b1101e00840058c4700921fbc969804519920cf4af08119192603e40fd80778cc619840208546808b00146928021007601d40218cfd02a6002c62380490fde4b4c158880f00a6198c330804500ee0ccc08c80f901fa00dc649809303f730ac96e889e80ef010c08b8bed19d6012467e81530076198c904821319aa09f44e9400b800a349401082b1101e01d4029804319fa054c01d866300ee33ac0058cc9008a571c64980fd02320ccc19d92090426344c66a827d054e2bdc61592d30789002e158880f00ee33ac0028d25004201d4029804319fa054c01d833d2bc20464649800b002e571c3f78041105630ac14381fa80ef014c0218cfd02a6045c5f68cc9067a578408c8c9301f2571c03b8f55314e04f2010c04319fa054c06580df01a6036406e8ceb188e30ac65580210122335416a80c885630014692882f0562037c069883719d6311c66a830184ae0b5492342b1807600146928075008633f40a99287009a3354005804319fa0ac49048cc9067a2532158c1170e7e197c394833306ca549c1b591d080eb122424c848d3202349a002c04319fa054c08b803b0e7e1ca41298005192603f403a833306ca04645f6880f19d60ac4623804901a24a1c0dc83b4856303a40028c9301fa010c67e80750666045c39f872906ca2fb412986c50cbe549c1b591d119aa0dc463f82b1195663dc0af94770056077c064864d26a24ccc2aa42b1800a0da203ac005192601d41808caa80eb010c67e815301e601d40108cd52ad262dc0af857e80eb1a3c6648005192603f40218cfd02a601d408c880f100233ac1588c2b050e0f12158cceb0d1e33240028c9301fa010c67e815300ea0464408886304a60ac4401828531e1200e32f89ff10062802158c68f0d8a1ad40ca82b09007010c67e815332091a3e0798663042202042bfd8dd1a590f1604680d7014d01d60028c93008633f41298153022e00ec398873d0e7e1cdc3318729067a0cec6648d13008a2fb497d821324120a9c675827d19aa30ac06b804d29fe1ffc3f994fd3206348c27e9312800b010c67e8005195601d419d81891a2501d602181170d861cf439f86b50cc61984394807518561a3c66483650afe344c975828b126a24c41e28d290b0213cc4fe89fb0c0627e2347c005195601d402181170d8a1ad43318bed0d1e084c0c482b48d1f010c39f81170e520d8c2bfc005268901d600281871955001600280d5019e30ac623804100a2571c2bf4005808633f41298663000a0ccc19e833b1992344c02292fb04260a9c13e8c2b00ea029c0449237021615fec748c7e80eb1ffc401884d0d1d00160218cfd02a615fc03a8d1b03b2197c33188170ffe21cc42488611266240c66a800505763d5462381b51a5524ce02181170e7e1ca41b28cc919fa054c39e8ceb13ae24cc615818f1a52160468982850802182c4fd493380760a1c05394d91266004ca6d87ee93af1b1435a82b3031e0ac2430c043022e198c5f68ceb10c2084c904827d13ae335417e82bb05864d6c62348618086045c5f68cfd02a600ec39f872906c62f041d9952710c2002c07d83b5250d2f061ee80450d761b1432f836b23a233541b88c7f00a6571c425c2eb0869205e0218cfd02a6217c40683b307720464090836b0b7603ec69395d118fd15fe0218cfd104a209c42580c519921a3c199857e8d1f010c67e811717da33ac12781530076198c109920904fa3354a7e82fd1a460b0c27e8c468aff010c67e8117018a33245f68ceb049e2094411880b02a600ec08c800b01f61fcc1dad90318fd0316412885f104620ac40581530076092c19e81190772002c00b87f30d1e07fa03ac1b71a55010e92a804319d6205c65580db02a20ed408b803b0e7a197c3948251018a31fcc819287116e01d4693857f1a52157c31c8bc3178219fc2e1407580ea031463f8161022e1cf439484a90b02176a062c075018a202c28e85531a52157c693816f2b7d49566968629008633ac40b8cab01b605441da80750076191c12898d31771222e04580a6902f205c03a81170d861cf435a87290312061c2798d290b021ed42f98b95108f19346964043902e03144058663008630ac020809328fe063c6648d130682061c6558151023203e407d923700a631fa021c075018a4b4ca0d8043188e022c42380a68087506c92a8817018a202c028888b0132332412695a519560544a6c811904fa03e407d923718fe01dc9779903027a619c15d836b00863352ad2c73f0e5205ac8eb928aa837495403a80c510161cc439e805f01aa033408c8cab188e03e407d816b18fe4a8c09f864909fa16929a2c189195549561998d2b24aa4a2a960c2d726b549560b0816b18fe06c4655484784fa633240bd2c124aa32ac06292d31926211c615881719d605ac07e8075101604640aa8d270c924a8a960c0c525a6324c4238c2b102e4b04675481781ae205ca7f52c1a4aa32ac199816b251549566498847185601d406292d32b6209f440b98cd19d5211e6499255108d0ed602683b5137e335292ad25519d64b04c7880fd018a202c08c83330682) (ReplayFast.packedGroup 6 0x5aaa1a9cc9f009a323cc5c8cb3195e126c64e824d007a198404683530fde4a1c96988b70fe23294b1e846b0aa63df431b8cb68fe3126c64e824d193e013401e83530fe220ec05281e30d8a097c8fc849f195a6364aee9521137e0dac15d988920fe0c221a9cc8f011a327cc5c8cb302b6053c6528c7504be47e424f98d9137e1314231921506660d4ca69828b194d26fe32f8cb7099e2cc21adccaf0936316c1ad8c2101b227444df815302aa3294c0f8cb2937f0a7464e8301193e078c026824d007a011c33087ef25a6202c4e98c8f2c5626fca6649d38602327c07380510132571c63a93f906ee4b0465449d1995e0d6c61080d918b6126c14e8c9d049a014402386c50d6a5714c6382b31282066cae38c750292198442691bd137f154c34bc4c508d50d6e62d8caf00a2011c331866101c6024401b80f906b6054c0aa8ca51966129cc57981f08ce32dc2a98ca32b8a1a5c3168cba86b701443308663008e024401b80f918b632bc14e8c9d049a1cf439489bf01be328c1808c9f03c656dc15d82d713a2274c08c8809106a54841ad8cac93a70cccba2867093a332a464e8301193e078c07c809101c6316c39e873f18ea04541bb818f2a32329c404947c937f26fc02886610cc6011c048803701f2316c657849b053a327412689d113a611aa4e8c29d193a093401e8caf093626fc94388b70fe6227402886610cc6011c048803701f2316c26289d1315e274e2a987f493a332dc62d849b0e7a197c3948cb30afa18dc2af85251792170a4dfc73d0e52013c0258cad18ea0d6e24f959f317615f214ec051008e1b0c35a865f0cc619841ad8caf093626fc6528253053a316c5f6868f02a6328cae284f101be024401b80f9139632ccc5785530fea276cc7189d4939732943c489ca853b26fc652835b0cc662e40108cb30f12272ca3f829d033d272eae28b88937f0d6c331825d2b42083c361938b0d1d0d6e02880470e7a198425280e910f6119c1ad825d1292021c0b7926886b713f465684910afe308401c84a510f6154c3318ca5137e09f4c51821323ee328c1998c9f01ae0a24653835b18b6054c090880b15ed26fe652825309fa32b4248804f0cc2129423384c50afe308449a98b918b62fb40a98ca301ae46f249ac661094a119c262887b0aa615fc6108cb70e7a1ca4659857d0042323c04680ad0ffe22d47be862b1975151e41b8547197d223640088b6802762e462d866108ce131443d85531842011c446880f100220bc05780ad01ae004c6519533303e3292446cc5b00a2147463a95c703351a5e2628caf09361b0c32f80df04a2149444e880d111a047c08d851d028e054c63a8087194a62ec12c825d31b23274605869703f24e2c516486188ce1b0c35a80f32b1d151e00285471262129cc5c868f008e1b0c35a84f10d761b0c39e873f0cc619846298051012200dc0c3885f822a62ec282454790be151a424c6c30e7a1ad433087291091151e327854700e9217e00286b50cc212942bf84672dc21cc439e8c5309fa169432f80052392129443d873d0e5215f44ee866108ce542cb0b8d5d06d2217c5ec8b710c022fc242fcbdd1aa618ac6b142c58cbe014402a8c49189e310c33582c4909321ec233857d032213c241bc0bd000a011c39e86630cc21ca44248837195a015c24f959f08ce131449a857f0a56308465d8737113e071c0e587ff18ea32a442f98bb021632cc2be93d1067e04a4c5593f725d6084c652808706d6630c0ad823f076520de0028661126a12942bf887b08ce131441b8c2d0aa603cc05e873d0e5226fc640805302be170443049bf913e1ffc40681b90a3a32540c28c68906f1984252846710f615fc07980bd008e14a441b873780ae1cc439e873f0e6e1ca498681250afa62ec9894935817a010a499c801014d19be0c8866e926305b4481c0f32c912186b24857c909b0524b8a4849817a11bc35d86c30a1d211e0af81de906f1cf439481df030a05b42be4817871626fa401c3f90f511a3e39e86610e5211ac23384a70af919be36186b50cc213c4235846700e662742e0c125316915fe3308555894a43122a3cd451ac618c46a943698cde0da42c4858b19010da6699858f190d01de0af944c808b014c085807680871b0c35d850a800b0014655804306d10016694800518ce1b0c39e86b5032206142fc84f319260114c658d2b0bc22caa263cba502ea2c62022c84700890ed602980570b5501d603a8b70858b272c4e8860113bd0ac604285d883f719ac58740758cbe3022022cd2b1a52010c64985e10d861cf42f9800518ce1ad43318729008a4ebca7987b50426064c6648cab0c5e07ea022c6c30d6a01142798c2b1a5634a40218c930bc21cf42f9800518ce198c5ca812d00ea084c66481fb0c5e32ac0c98d130516287451441fb97ea2ad40fc8a2480eb0014633812d0086324c0228d2b25d6064c0d58caa808b34ac694804319261784361873d0be600146338191195618bc5ae4043800a319c0108c471a5606140da8caa804301449ec400b8b7a5f342e04005800a010c67e8117049e092c6758bed199100160028d25008633f40a9800b18fe03ec0228c2b00ea04644078021105e037c41b8ceb19aa62dcab44075808633f43318333067a0cec6648d13054e084a022c00b18fe03ec02580051a4a010c67e8153022e))) (q (ReplayFast.packedGroup 6 0x32416b8d1c8e6f001401098af0aa619c400981510cc651fcc5c8c650d2f0484340c80b2c3519c600280213172198ca3f82c501da15fc2538013008e31b4635863b01ba19c4029816331764af40438c6918c608fc027848d301519c60098005004262e42bf8c6b01ba31b431d866328fe317462b8671316e319463195690496317c1b897b08ce3004c00280213172607c0d68c388cdf198c669947f198116ae36286b50cc6330cc6289488a8f039c96040e181c21fba1b4c0fd0fe90bf607e808d0072198402794fd0fea1ffc2a986970151089e35d86c50cbe198c12c82370472479c1c280f526f1087e262951c8183126428f92c30b79019e0ec868105f9008600980050e621cf439485ab094a15fc43d857d0cde019c01080d501823062010c005008e16ac2bf873d0e52129443d857d02520494337813d06d6019c330866300a600dc0448467098a004c010806502b2151c6268c312b420e2c27e80a9199a336ca4987ff03c6087a010c005008e16ac2bf873d0e52129443d857d024a19bc03386610cc6014c01b808908ce13142a98013044e00846268c4f1832585c24e86390152161444685bc844f00140238053094a1cf4394887b0afa15fc398930d018313f42d2961680cf00142d584a510f61cf4394857d024a198433180470cde014c01b98b108ce131409493d10aa615fc00986b5017a033cc68930d0f6a4bac94c82132c2e1614060836900ce14acb708087044e5b3c1cb826106161f84b758d0d0e6e2dc2113c66325d6084cb05867104b2089c3eb8b6b1a1a1cde5ff8d628ce31cc435d86c50e7e0e7c178825f0fae30dc66f8cf5199e20a44f6436986d2033c0248671113e1ffc3f981590a8e5b3c0d98d1e8183014c35d823f19820d6c043839701ea0302338c369186230cc61181590c721cda337c0050b56129443d873d0e5215f4092812927a21984233857f008e1b14331866f017a19c410992fb315652d2338c013019e197c00284a51a96472441b87f11a9e21ec2a9857f06d219c46188c33183a30b461186390b1a1cde126805c8ce300142bf83690026033c33084a508ce131402386bb0cbe198c44f87ff0fe608fc660835b00aa08e401b808701ea03040d698bf070a31e2337c65f000a16ac2528d4b239221ec39e87290afa049409493d10aa615fc00986630ce200840c6866f25d6084a338c013000a15fc252887b0aa61cf4394857d0cbe352c8e488370ce2011c39b866f25f64c3239bc01301aa00e432f8005094a352c8e48d4f0cc2119c262857f008e198c02880e9006e021c044823f0e6d19c660c8c1d004219c2424c0db01aa309239bc7f10e6d20de248849d1a651fc60ac814b190d1cde3f792d301523074338c1a5183d19be1b48d4f189a313c6208c191876312424e81590c72093406a85c18b1a01722d5c0131a7216ac2e08b708bf3013c0268cd68b83004c0e986508b57004c69c81d30ca25ed22a3c15902ae34121b4c03d0072308a1adc23f248e33021a9c0dd2b910b1601d803d18b9010e35d86c30a09004e00285470026010c162835306b6127c27e884886a70b141a9816503221ad4361866106d213c4424846b010a04b41e4436982ca0394c6e435b81ca0b141a9816506b66374424435b8b82198c02880e5058a0d4c0b28193032216ac1ad82130e52011c83586b50f6a1b0c3308489094a13c423587e1024a18a4c5280372c2e02241b48c2917ca2f84971867f17cd1706162835303261ca435a87b50bf2170442445f98c9a1f822e0c19300a203940b281910b561ad402386c30cc6198404284a5061213c42358125018e00da2d5c0470d861cf436286b50cc20ad415b92eb04b64f44043846b094a13c21adc73d0e7e198c39493d106c221ec042820e86a70b1435d86c30e7a1ca42be887b2b3e5e42162c0e502da192c0ef42b3812202640d0429d8d0619fc5f140438026151c41b8005053a1934021429d853a0b1415981de858b1cf4394808302da6352159c66100fe218214ec0470d6a1ca43378193030a4a440c884a50c9a1ed443d85c10e6e0b12009c547106e001461f805106a61294074801305665b94c5c8cb30cbe13f4009830131b2129443d829d193a32943c48935181a07e40968ac685670a7464e835300260c0464f81e30cbe13f4c6c8cad0922129443d80e90afe1b0c39e873f0e5215f4323981f0ce20d9455e8cbb0be6066c55b80990c2a4fa2009c4a510f615fc14e8c9d0e7a1ca4c6382b3002615f2159c57f0d8a1ad414e82b3318e197c27e84a5196e03a402386c30e7a62e40108935191e17e4652816723ce636451385e119750d4e14e8c9d049a00f402880470d8a1ad432f8663195e126c1ad98b919660d4c65195c51396037c2d592e118ea040c91b8091318e0acc51787f104b256e23f8c6b50cc2636424f84b908cd16ae06f98b919660144023889d196e18dc2d58525246e133c0488c208b5762e465986610c6e1494262812508d50d4e1ad98b9196632bc65b863706a632943c4865116e10d4e1ad80510cc2198c0238caf06a603646108091006e040c63a98b919660c0407387310e7a197c12f91f9093e32b4c6c85ab0b1a2d4a1a9c29d193a0c0464f81e301ce0d6cc5c8cb3004232bc24d824d007a014402386630cc20d4c6108091006e040c63a814f27f20dac1b88ca502ce) (q (ReplayFast.packedGroup 6 0x50b216acf99009a3d3c0248e1f05aa3d8c4c6870b07af13f47d043b38092387c1d980e701d20f5c7d043b38092387c7cc8c8d19160ecc281919686a70d4c3858f6287af3d8c385898c8767012470f804d1e9e3e646468c8b05be579a1a9c04d1e9e012470f82d504ae490a180ca5b0497108c51f40758336067415680ba808b48542b685750e85010e3be922080431dc418c83d680270b5c0644005800a004c1258021109215fc2994021808a00140108013315e154cc5c868f098a010c1a98c330fe2326402380751912014cae38d57036a313a03ac0050042011403a83531866010cc5785530026544c0d88491060101d6125835307650116009835300ea092c3178301008a0ece11f825104a609342d58ce08603004c002802131720d4c35a868f0d8613c418081ad000a00842538d373176322a022c013008a010c0a8803b009e12443f74353800a15fc03a801306a6218469e4353800a15fc03a80130c760eca022c005004262bc2a980430026202cafd807531721a3c26280110a3a0d4c2bf8525008a320c31d8c888a4b01d40098c970c7632621a9c075002630cc3178c3480eb01d4002802131720d4c34742278922546a008d2d310160044054407580ea092c113852504a609446704227893612442fc8d31104a015c11345258a6600140108043315e154cafb801280eb1aec03a848d009e00840b786b5049614cc00298b90d1e1b0c27880130086054426298af0aa6129c02380b723ce19bc1b4884d0a4a32440228c7680eb1aec010816f0d6a092c299800531721a3c36184f10026010c0a884c5315e154c25380470cbe02dc8f3807519a614942e291c919d9149601d849b0e16149444e880d2be91aee010816f0d6a092c00298b90d1e1b0c27898af094e011c32f8cef04a202dc8f38cd9009a1aec2488d312392171403a46bb8026001401098b90a661ad434786c309e2010c0a898af0aa60da44268c97008a320a2fcc5330026010c0a881d88a67092c00980dd01b633ba162c0db03b1089e40686b5000a0084c5c868f0d8613c4009804302a262bc2a980470d76142c048923701f2046a021c005004262bc32f80432392171400998b918da31bc31780748087001401098b918d2010c0028021317215fc60d80390026013c1258c6101b61a3c26284a7008e1aec362865f04a212441628c6302de089c2fc8c5f01d214cc33582eb1872227c16187ff14de07543f942c58922092c002802131723184128857f183600e4009804f01b631b40ab82c5177117e6248824b000a0084c5c8c6104a215fc60d8013009e036c34784c503a6011c0b785f91872014495f825d18ba0a1c8de819b0296571c62b45f9800a0084c5c84a702de011c8f38c5f0cd6306c1258c610d1e131435d86c50cbe02f444f82c305d61ffc4a38839010e548412e81e318b90bf62488bb884970bf435a8005004262e434786c3049613c41a9c52900e90c0662884fd1a6d0bf61258005004262e434784c5315e154c009835305fa30cc06a85f91a6a0c0439f8c988bf30014010824b0d6a62e434786c309e2129c27e98bb189e355c0e38c888603004c002802104960bf461980d531721a3c1a9815100761314c57855309220c04627889f0ffe4b4c40694fd15ee14741298cdd1912205c6834301800a008412582fd18660d4cc5785530026011c02883012b8e33744a18c8885fb001401086b531721a3c361824b09e262bc2a9801303a6011c31785f900a213f4180981f17da330417e95c71a6e124468a42fd800a008435a98b90d1e1b0c12584f10bf20c04c0f8bed198213f4009862f06a6054464d8c351a6e035424882fc8fe3035439fd5fb0e6f517cb1545f9802618bc1a98005004262e434786c304961314c578553094e1aec6288c35113e1ffc287880d317614746454353800a0084c5c801318da0b163178c6e8497001401098b9002615fc12582c518da18ec63542c584960d4c0c78013058a17e431d8c4f034e32622fcc013000a15fc338824a858b004c0a8824b06a6063c07680050afe0084c578553094e62e4023873d0e7e01440488301246e03e408a81633176021c2fc98bd047e0b1424887f4858b1cdc125c353031e00142bf802131721a3c26298af0aa6004c12580dd1a7a31ac64b95fb102621e430885e11a81092e1a9818f000a0084c5c80130496316416281a718710b16331947f000a0084c5c824b18ba15fc6358353031e0b1434784c5094e004c023873d0e7e01440488301303e48dc62f8c63022a01341208157317631a424690fc84970d4c0c780050afe008425398b9008e1aec361873d0e7e092c028809110be48da125c353031e03b4331947f000a15fc01084a70026011c3f892bd10f6092c0d38c73000a0084253857f0d761b0cc5d85088497004c0a88005004262bc2a984a7188a30f46258c411876092cc5d8c49009e12341b4487b802604c443d47f18026014c3f8887bb15a63823f8c0131876069c639435381da00142bf8021094e011c35d86c306a6607c96692bc86a7004c1a987f10c76218631a8d56906f123494347f1802600141a9857f0ce11ed624892868e6f00142bf801301ba19c669e83b38c5e35021a9c005004262bc2a9867100260544331947f31723194090881110c603b42bf873700c203741a98cff01220c041d98cd906da) (ReplayFast.packedGroup 6 0x22dcb934c8f916e5c92646c8b72d45219e45b8866991722dc8824c89916e5a22643c8b72d0d320e45b90ba990322dc7bc4c7f916e4af263cc8b722fd255645b895498ef22dc9cc4c75916e51ca639c8b7280531be45b930e98db22dc9474c6b916e4c42634c8b72611319e45b930c98cb22dc9684901916e2402631c8b724a512d645b84b4861b22dc1864c61916e48da62fc8b723cd00de45b8036810f22dc04345c1829e170262ecc5d1292437426690ce929313444a44c5d9b96371c2658dc498b7090c127909898b30a241428db898af0a1c37d4aab9bba0a1c840473d8e7a2aac0024c53916e41ac6104c518e9e48c25f8cbf1120d313e3cb9796889b11342a8844b0a09313617795e8989710141b04c498cb61d5c18a88fa988f1cf439987390e56477257ec8b7080641ac9cd83210f3603fc0968afd2f36251c2be874304ba0e24b2a42378e021be411b4c45810a139423640c1829e1634060481d88362072621c6292af920de027883693f705ac4fd401181aa00423f6c78d0fd931063a0969c8df700f437d41238062048a61fc7532f3d276e02789da91a717fc4694c3d8f364eb2125c42b0495200e37088029877198cc3f48a98db622a261cc62327b930de3a893b697eb0fd45fa4bc18c362f0261ac0ff23ad04660a48118945306dc51449c58916593225fc3211389028e25f80a288fb128c23e401381ce004a119c42d046530ce12095e298631524bf14c2d86565d2a615c0ff2ead30a607f93be984303fc8564c1f81fe550260ec0ff2aa90d8607f836086cf03fc1b3436381fe0d8a3b0c0ff0ec10b5602582d4869f1c9c394872b0e4a15d41a7428f8d5e0a3a60dc41f2f7d306607f96b0982f1d44bdc4c0b8f22488a5ffc0ff23a92fd63ab920e920b1d4c4824bf18e9a556a5f6c40f2da12f9e3a6942e97cb103cb6d4be3881e56ca001c14f00052f86361960897bb00fcb004bc980aa33e25e1c61723212f063059390823303ec08c49ad899a003c3ff80a9001200544d64ba587164d6241bc0dd106d2dae5b5904720d2072c7214b6b96d6451c0d98e8096d706dc0da8e6696331fa48cd83172a7a1a841e74afd916e59b420180ff025a05f48d9820906190e7e1d3839f021e5a3a57ac40711212b1e8ca8b7894df29bc0cd4abd9f5a39fc0d69066956f3eb40dc8e7e94df01b40118415017528be35986b70a1128b62b180fb0292540a514c05100a606cc0d78e1e944f18dc82d4a258a524cdc2838b972a0d287648d88a527012806c309229305d27fe1c9874293fb042cab7935a86cb03fc1b249fbab3a077a4fcc3870781279607291d293c322dc906927293bb0c7c4ee49df85120f124eec783286d276e24889c081c300e4070445d8882122c22e49d9807203343f349d78ae605a4b2949178e8e1d4c48b49d5895254424e9c28b29a527460b185990bb1273e01d80391aed273642c876b075a5b9c1bc49cb81323a9a4e4c4a50af5234e28a93350c2a498446991a8938f0c541d68952938b03fc2018360938300f4a3349bf81fe0c941b349218312057c085813d00ee563404c8891234a060a051c275018e028a2f7c86d253e231449085ef0d3e1e9a4dec8b700a64b9a23ec59d08fa00cc24349b98ea218149a096a0935b00fc266849326c926ae35986c1056d26a694d918a89df1b2c27749a785ea599a4d0c7532fcd264e36997a09317102415741c583660714793497f8c464c924b8c53d0bdd258e8638dcf051641d24a9c757282d252626790cc928f03fc8d949438ede186cabc47bb87f21eea4a0c31510c124fec2d88e6927b23bc49ad2292fcd236e9f992e923292136025884c916f262c4c9868912fd160e37786d32af108cea2d832724be08cc3c08582911b1c644774887aa92160243dc4b309e5218632d92d890bf14f49ba93dc90930a248394839a3724cd2419c6d30f4d205e2a081828fe347140c1473fa52e1abcc3646c5838206e479c46bb9c8206f4705468fa0020d0481345f98e8216022d5c7250e6616022bfcfb728de3cb2299c24d0a4b125ca8943d78ef6528a1a9c3170eb2183c36f85f8808f1e0c07f831f08e501061eb84bd249201041eb8357003e0d4c043857f0a661492020c353010e0f5c2d580412dd626ac313868f134d01060208047310114ce31384bd0e06468c39e85f72fbe05cc4b184230d7624f436289c71382115c299895311b64652362c60f2f751aee134941d23e2271c367860f0ea24944a7c89c48d1f46941eb466f88ae46522d5c5ab0a4917e61fb979907a116ae313861f234a26f22bfd6eb06a6021c1eb84bd238a26e43139249135914ce20980ff063e5e32292d6eb13410f5e1a980872dd625c431289a086a75bac1a989e113ca1a244ec43b380aa014c3a08733074d0d4e02b8051238212f431289cd139e1a244e440ab81ae0a1c9658833105a221c3ff967d002a02aa16ac04d00923d3c70f83b305aa14cc6ca857f07ae47dc7a385251ec60a1c4a0893f06a619947d084e31f211496073977287af012470f8f9907ae15fc2998d95009a3d3c7cc91f71e8e0d4c4ea89a90cca1494a168f908aff14cc6ca83b31f321ba42bf84a10a4a3e841a989a88aff0ecc37480491c3e3e64a168f9107ae0ecc37485331b2a0d4c26689a88a67012470f82d52b6d1496250849f1f4213347c84503893e)))) (q (q (ReplayFast.packedGroup 6 0x311c9eb93d08ab71f843ef855b2305474602b91d0a3ab4b7c9e851d1825a068c0ce8741025a03fc0498581088632028dcd1050fc146ce09680ff158659649e851058c964f426acc7ff101a047a6a1c1532a4a048269fc0ff027a050c1928545301a313c3ef4cbda20a1ffa65cc4a30b3a058c2ec46c78d8e32f469f8cb9196134fe31a862f1a7d32f63638cbd1a8618ec6ac4bdb807e4d92363c6c70c521f6e3cb87950fb51b1e3638d5f0c5a3592363cd430f321e5c39c872f0d8e1af45ed91b30b5205b428586292c4946ce314815f2c4a1b1c35e850aa353132caf24cb98c5a32e28c8d50d22ea18dc8bb4045808a03fc4ff518d853e5b62719c04d009238ca848c25104a6091c848509ba136090c85b517f870e5f728a9c4df0175447e0b18c9aa20b094cb9b50fd99364df2649c3271925431685a870b221542ee2db8c38988714ec62143b18c2e501c664437b87620dec0a7878a9c3f3c5c7db81ad1c5115fe2bf81bf035206ec705457f8afe069c0d28e1693ff16644ff46c58d761b140d281ab1c3d1aee85d86c50d7542ee7118f0f038e3efa7c9c14b02923a8a735c4cf099a39aa46bc8d7014d37d60a987f499b73b5c7718eb919b63b2a6f2c1930f6136f66de8f931bea132c6f24f93899a133c8a94dbda29a37bc268916c95573eb42b18f9292c7258c6de8aaaa15b381c74f81b91d2934de2fe8d36a12717fca04489984ce2262843c6a327f942062308036a0ff129429a49a993520f5283ec3f904ca1b84b9e83cea0e705d493091bf279a461a55cc7770a7a181c55c506b81fe197c3c09552804305d401050538c0a5ce490d933e8f7709943dd502784ca0fe4ab5489d8806224244dc051116d2176b7587de840304644078801105e080c100806110b90006265849301b2147c44e889b11024b4c00096068af31cb43a08578a0031104b0c4ff382aa05640ad8ea49f8b00ac0644f9982c609641c58c9b0472485c9d486729f2300ecad44f7982165a3a7a7d5312aed3d1e2c680fb29913a9e3c697ac9bb703fc9da46c5834e1b126ddce251f6206b47884d39805a34e26dbc1f10471358e98a8d23090d3576843833d2215355e7f08e9d067a3f122e1c4990b85354e07380869a97352c6bf80d71d95352e06c80df1af52efe5ed8bbe9a8b014c02a839c9a8307cc13d8d3980560cc269bc61902ea5d9ca0c4d358a065e4423641ed83da084a693c2652fd5316662c8d269a6714bc29680869a631adc359805100ae143a424cddb10920a141458dcc909321246dd4d2d84a6055c94283b89a570a2c3328a109a533f6c3858ff29a4f41f41438dd897b7187c30e861917b5349601f803d007236da1bcc77106f1348e01980350661347e0a9815b1e09347678f81ad1c5d346e17084f90d99214e42983489a2b03fc190840719c5344e3a983f723191a66211861f02ea1a62686c323041d341e7d1947720b934167d7948f223128ae34194f9145531de63b93d099ff1d2cc4548ebaf9a4cba45ec8bd25e123861d6876b0f15226637888ea89a714ec2568457281e557c67f88e10c6222642694cff88ae4cb4a074cfd8f621ecc396946c99f31d6418b972a99eb020c9e04ced8dbe555c99a4935926a60ba63bc40518ed33ae18b8860958752ec2be4aad955a2b0c3ac8bca99c317145b84cdd99ba2cf466fc607164d3376302860f1655336e142833913ed335e3c187812391335612f825d055d334e2728464999f00e406b9286999b0364b154cc98eca185c3dc4b1987ee2c6213fc27f25c933063448a508d471a9c35197c6997f618c51c841d147d32ee59982f5148d32ce02a81e9190d32be11586172f012db630b822b0f7a1efc462944a963f0c7c1b04ad1884251c2478c25b06c108ae30b892d28ae08ac5c187bf0dee1ef43b788f114ae2b9492f8b568de71c841e8447b88262a6a226cad124be2c7a115c6f32dc505c6679959f1449030e11581710c32030c3be8b850faa4882115c61901862db20b8c61901862e0c3be92210e8e188c3ce861901861f840b8822b16a65bacbb0879d0fc22c3c5c08a530da6107ca13980d153108ae30c80c3168505c6b7586051702294cbf386ff122a561c93091bf161e5d8ca1e8b3107f2529450940c3995e188c65992c7286a106437c95870cbe5bac5258b0716aa2d5c0ba86d30e8e509c5488c1d0a6e04ac59484b32d7e56dc0618529266e151488f40c3a58e59ec9c694350df2561c583865f2dd6292c20c8b550da6509c5488c1d01865bf2095c4ad3012181caba40c3a86a1064a138a9102ea1774118822b072e0e1406186470a5a14a4297864d1652021cc2e817102562cea061cc63284e2a44282844d0a1611ec18680c3010e17440958cb783b605c2657d38d0c4632bc3ea8cb3a86a2d3a657d43516b130ceafc80ba803b013400e8c328d631e443584cad995a414c31b9050995b18e431e915889ab00e401f84d489b31b7c26c46678db2199a655c25d077d130e26084c29087210c1494ca9a6aa47ac1978c6282130424b5244d9807200fc256860709b1135628a84d48ccf1d3c3334ca796060fdc5464ca584ba52321e2cbc70789328eadd8341105e203c08c4c9f84860dc419d9526916f22dc95f4c9d916e521a261c8b70985326e45b92f4993322dc8494c97916e609a64ac8b72e25324e45b97489923) (q (ReplayFast.packedGroup 6 0x5392384c40f082604b407f864727a21ce42a18d828bbf04b469681a286ff1c2c1798def225e277c69442b99056177c15c87090aa61e1c0a9833302422044431880f1002094438583b90d22341c1bf87e122da37bc06b8ccf001225e44cd860d01510dfe199812d23ca104c8c193c706be1accc03837e9a0f05b442dc0eb03bd20ae2ef82b90aa61e1c0a983330242204443182510e16261c42d45df8e12154c3c3815306660484408886304a2177c1bf94352c19177e15c87091c2e103c2a9878702a60ccc090881110c6094409693d12a121d041b291f72bfa0dfe2ef83b8857303fc096873d0e12154c3c381530666048440988bb06fe1c2c1798629301a3df44158d551b0245b46f7916901ae607415c81891a52584c2f098468573054c128870b0666154c9e3831f0572341a6c0c55302a60ccc0908813117618a47be980d04a21c2c07f91050c961ce43998de91e9e035c15c8f9c9aab1e1c384882b03b6603438582f3032a061c9e38c1f0e820c7c0a091051a523e8c0de916e9057154c0a983330242204c45d86291efa603407f812d0e7a094432686491aaa54249e88f4f0e823ea49e381951be2035c15c47098f0e0dfc0968d811056476c3848f979332068a384c70b23b6154c0a983330242202c01d899904a204b407f93c70e821c242c08ac3009e12443f780cb1b5b3c2c3f04987a7a21d043f08413278d20ae6c085530f0e054c1998121101222241bf812d1056104c4c3819b1b5a035c3f08db29b5b0ccc0a98553024220444318f971b5947e624b884c9f2f154c19982510fc2054c6a182b906d6574479d4dad84a21f8483187890771261e415840f082603fc096873d12ca15ec2c084a90e721d0439985430a7e0d944c391f70fba4044b21904f2be241526c0c5530f0e054c1998121102621e445d880f10020dfc128870b025a18a4c068f7d1b02415c8ed90590ba260747cb841323d61f640cd8dab01ae36b42b591ef2092333c00496069b5b035c07f873d0aa6054c19982510e1630746c88dac9f2f1c2c0968553278e307c0ce90371f2e0c7c0a091e301960344799836f06e238ec8219629201d47ae207818f1f76178430884c529ca070471d4f9782a6094438583330aa64f1c60f831f028236b615c8f329b03154c3c381530666048440988bb0c523df4c06837f04a21c2c0968d8103363e5c9e88dad01ae054c6a182b906d6311c79a4f978aa609442e886471b66035c0a98d4305720dac79d8d91821605026c0c6290aa60ccc090881310f2094409680ff1a5a104c207818f1b021ce42a18d8320ce418c7e0856b01fa607482785e1092e184426294e500b2390c06887f49b0703bc39e86470af61394a8a87d90dfe30ca6c0c12d01fe4f442c0864709ca41a47e094e50382390a696c12d01fe4f1c1af819d0e82024c9e8858103ce17441058d908f0f1c2c179812d0f0e34b46c080d705f6360c70b8f031f2e352a6c1c12d0666104c2078195031224bc5078d830c0218345069181140d36063c3812d0e1647ac2098d810fc23c0a6c0cd2d23d606240ca840f0f0e04b407991f91b0e3a7c01c808d1b021d0429f83652c1a15ec783907f02b6127426280a923ee4b4c57b8ec0a3f347ac20987870fc147ae69687870e1604b407f93c70e824f445618e171dfe3b8c7818f971afe0a248f3c7e12a025c2c8f29705140e283c2ff98469f2f04b49e3874101fe2b0c2c080eb23723c2eb858e91a3ca524270bd3c70e823606aa393d09a5b1e1c096837f1d661c2c75589a99056266620987e0930f03bc29a80b30dfe454c0f5830d00e2083a49bc325025a03fc2c0873d09c6027c636482ba78e1d048f8478786fe1c2c09683330aa618a441587871d5a3c1c3268efc9057094424e878925051e1e3c386490c963c0a3c3ceab0c8e3aca384d1d120a10dfe12887092f360ccc2a980db02ae0dfc1f98413081e20ac01d81211a862044405886307721e1c34887ef12be266cbca893890570dfc199825101b65e6c4158977082604b43f08f0b0c5e3c32421ce910c5e3a4a415c40f08260fcc0ab80db03a60944384812d0666154c3148d2d058a1a243c386911046209441395f71056261c0cd80a51086270400681fe908724dc3f9895f1336210c49c493792ba266449b88438f460994421498782ae18a4162882325a6209c06d8d2d0d221e2412897b107e61c2c0b9818f130a333c8fc800912be266c14080a9063226a24c2cd871afe191c6c0437f82ae036c128812d0666154c9e3835f06fe012c4c289870573048442688110d220ae24c3c70b23d5261618f873502ae074c19986291a5a474434186911772261433992130cf10dfe0e9812d06fe067242dd31b07710dfe9e3831f0e821cd41898c1f02ae036c0e982510e165e6c199855302e6479c01d81211a86203c408880b10c6208c1dc81d90d061dac3488af7250e013c02491d5130e10641bf885b103e074431791d11f2d261e024895f130e23f420d86f90ce6385c27e8f88a3f300e40ab80db04a234b4162869110462ee49698009014d479e3858c1f278e1d0418f91e723d7036c128833323d625da8f8c12d01fe068c4b28580a3d74f1c3a081d3025a03fc0d1858112ca3bfc3178f0092ef055c4bc8d2d12ee1a445dc51e7825a60349e885d102823a543238e8ca3bb03bc29a51d7b01a) (ReplayFast.packedGroup 6 0x2bdec068f7892670a240574369840204b4199855306d224cc8ed436986d204b40d184131b021f821b4c20105e604b41998553195a3afc8ed8d2901b61c2c1288f0322d200ec0a88dc3093a202c1b48af700b2429c0d495b705c644fa499c70b1e0645a4499916c9d7f32b46c0812d1d1f26640ce4cad840204b41998553031e024c9e895090af6150c2a2853f1bce57fc3858cad23b63c0c77c915c995b1c2c9e8853f025a54242bd95ff0cf215146c0820105720ccc2a98edb1d7e3a3c6568ef91e66403c76090569df300ec12880db02a25142656ccad22ad3b6e8bf855a9b03080432845c19b02352c6bf8efd1d1a170477b4d5582c23552747c2c51d1d3afe75f8efd1d1a3bdc760c58d0cd62d4a747cf3320a247ec82b80fb0b1a537a6f3c0551be135561c5814084030ae410080f31aaa19248e94d5584020ae4815888693a32794b4a488781e6474a414c121023205547d447879b2e315c6f3452b8a52119a27fc4c508cd080615c878706a2104c179812d066613fc3f0852b1d66221c41482511e76402c6d998970096052406b82010d163e42295c2b909fe1e1c209852b02de1f84199855301b620a44e8803b02a204844078d55113613f411f87b522c606c47cd4d558aa6274419981510242203c01d80db09fe1e1c20987e104a201646aa928693a320a415c84ff0f0e104c295816f09521f841a58405025a03fc82a889b0776176439e853f189e10e477781af1d29221e15c84ff0a5605bc254812d01fe25944434829857213fc3c384130a561f84096882913a23a3a75dc90b27ad27460b784a9025a226c1dd89d10336042c8ea4e8f83362daeb678b6a905312a409680ff12ca27442c0452b825a20a429593d1137b15ec2a189b6930b056424e8bc6905320a409689c890530ae427f812d0f0e19dc414953f06a2101420980ff0666154c29a857d0e7a54242bd819b09c61f844c289bd1b5a048440790631e76402c6d980d72bad26f639c87e10a8a154cc19833302a2048440780db007603fc74784fb26d52616759901120a920a609689c902c204b407f89bd0afa0eec0cd853f1b2119de4b2857a89ff0ae43c38351081e144409683330aa6603429785290a5a40ac2d8864702de317c77c8edb1052261488184fd09fe3bec33b82fb14261a0c50b49858c52154c16248298a223acc4c280db09fa361c74a8e071d763b040a58287058620a276dc6470a5218a42078333031e53947fe8edaa207607479d9101838e390a82ace95035a381a77ccef91db2066c01580baa05714b4294812d2e3e4f42808c54530653ff616286ba9fe7058476c4fdd81f604e279ac68b1c293bee7fe90551e76315e248884c930b3acc06d8efb1d2a3aec4c28ec10922052c62b45c18072012c2e04ef982c2340276dceb31d2a069474f4ed9937a0eec0a04e9394220bd45284e8f84a201643da9287093a457a6f8cc81006e07a41b34dd3836a06b47494d95811606d40d68d949b5b05540a48f349b07052c0ac8e8e9b0312742488ef898a7060cac8830d18a535f6b3a80b106191e1e15c878701e6474c09682b90f0e03cc0b5980d0c9254249e8857b0e8212941b38c5f04ba57fc043867913121a0c4cb455581e604b407f85550952192429a8965017216043a083672966097401396588aab04b42aa4d2d803e079a4efc0f3025a03fc3268d2d13be41fa696c64d0af61604254853f2a011e1e15c812d034603bc38484a902de1e1c8f885350e8202e41b394b304ba009c043478785721e1c384816f025a068c07784a9033a154c314980d1a0234b4128816f01de12a462f8333058a40fc8088f3b0a3a203c4178d55109a034417d8e432b76226c12e900a9aab1a443458b7a9a5b0ae4096819d034603bc38484a902de603468087871d663c340d88e949a0326f41dd8d908f0f1c240b784a90c8e55248f84709825a068c2aad3d10af6150c2aa42b985721c2c3848787221a26643c382b90e1643bc384910d1a0234b46e88289025a03fc9e387411586261c8f391089a5b03fc09693c70e822b0c2c080eb1b593406096870b05721e1c76b803b221a1c2412883330aa640a499181510242203c3da9103133247449e347b5809e1ed23c3c709057204b419985530f0e03cc6808edf222e385c0ca81891bae3f8c06b80fd011a047c40788010152581c262907f220134063c380f30e12261caf489dfae161f824d4ca0f05ea293a3c3c2b90f0e154c0968edf066640c488b82c50c5e4462499c63905891e1e38489a8858b0544090920705891c2607f812d0e7a0ae438582f3301a1c248868d010f0e44143a08733218a4f1c7a781891ede06f47ee4787825a1c2c15c8ed70c520ccc2a9902926461a5a384d80d0c5203fc096873d0572154c384864d0c92344476f9509222644647a7849d1eee03ec2c594de8e1318a415c812d0666154c384882b0f0e40c476f869782a21a5a3c3c2b90e1220ac09685df082618a419985530c8e54fc3c3486382aa12740908f91101e0024499482b81b6035c6d1478784a21e1c431882b02a20554815482b80720484407880b1002208c0ec902b205a12749438009133620ac4b948638072094476d8ed91d4a3fcc24e82c51772208c004899b12e64b4c415c60701511e1e6be8da31ba61274afb47098bbe103c0c7870920623f8c0d38e5f0a52))) (q (ReplayFast.packedGroup 6 0x3bc696487b9866066a431c60122ed1fb643d85348cf332ec50345e385ea295a200ceab1d1a06b470143c583f653921dcc94505ea24ea1bfc64b03450b16028809b03d60c3215cc74127a10a1e0a88dac8407054ca9183b8840337ec74b81ad1d0503460688e3a83f70c943a080b318d907967dd8f33037a416a09ccc5b058a40a4799900f06e2350a08ec64713310226179812d0666154c15c820101120794694811d0e163c0c6f780fd01ae047c407880106fe53fc1a89890823b080404482f303ca34a415c813902d604b41998553032a03ac38582511e0600ec07e811f101e20bc0fd8fa302920474101825d193645743da80d11cea01444f285cf2cb1080e8978f0301fe0d9c1e29088823b1c2c09681e504023c0c0fd8fa3009600ec09c819504a203ac04482f31a520ae40b583330aa64f442bd91690e82127408e836701a20be417d825d1cea28c402882b322ba0c347a38209278a27a43448a2a83f70ccc2a9870b025a07941008f0301120bcc69480fd023e203c4178139032a44bc07582b900a6080c143825d194a447c8d993ef227e457439993a7079a429c33c81fa850f44bc7818367137e0a1c84443c58e820a14add8ac318be429a143c323050a56ec7cc90a6840732c49e841e5880204e415c8089040204b419985530342104c2078351237215046588d3f03421c1c128870b10c60a1c0f2849d0d1637a470a908483cb1474407882f0292012c1f9884d199e0bec6cd8deb1b7224bc506820303ca178c3f64287809609441798d4b1d3635fc77e8eb9007212740a782870789218e1288e8d1b263d0c06b828710c5100609c812d01fe06540758c8501fe04b409c873d05722884075819504a21c2c044816b0402154c9e8857b0e721d041b3825d146210046f88dd90076052428e880f1d1e455c3da80d11a8e39c2747c51d102622ec0a4849d0fc218a42de858d0b16456a6ecc12d1bb23a6a6f8d70b23ca02ec016820e9bb306f47804401857204e40b580eb025a15ec0ca93d10e820d9c12e8a310e7203fc39e82510e16022410083331d1a3c6c7bf8f9f1f3a3e5401d8155093a3e04027881110161fbc43b80d105f6100470c879d1a8f014415994a7061a2e5c23182090dd630ca69fc64b0fc132c62a2853f2aed321632587e12e16479405d802d29661d042c08ac31e1528c602b849f010d28860758a210c96211a510c16b27a2235e2a2853f027d022615c813902d6080409680ff0aa606240c3873d01121c2c1288f031bde351c89780d7051217047d1884d11ae1224248868b0116457470a8e7500ae4224072825d010d170603b810b13ba04f2044c139030e062415c816b0402154c1b485c10112192c3f087df2e16479451080cb23a52886128870b190a284434586890cfa21345108a311b263e7c268960f0a063e3a642c2510e16316464291f7109a5bf4342c6910d0a2e0a044c5c10e1604e415c816b06d2061c0c48201025a0ccc2a9953f27a254242bd85430a8a14fc044805f01a2035c17d81211ade376440882b310ee060c1e583fc811309441998cb110c61474426880f093a12444008de922ae029c02b95ff011237c2431cf9d10c6364a658c251190a213424e9129051237a2642cd9305123dfa2e0c2510e1604e415c816b06d2061c0c4820105e604b47718eff1afe0a242e0864b0fc21f7cb8591e514221a2433e8a2114621344b0785031de1170609681871afe00e47468d4b0312154c9e895090af63bf42a185450a7e127497087ff014e02240458de71c0657fc2e0862913c90da603b83690a7e1e548dc436981fe04b439e807713ba34fa09cc2010272476c09683330aa60da4385916d0c5e45ba363cf792ba21b1c4ee4369a3b61c2c1628f02827304b409c819b02720da4100812d0aa63214658870b1d563ccc28e881310f23a3c2a98629235660748f590589963321409c8201025a0ccc2a9819d08261f84314870b058a3a340d28e9a990b04e415c812d01fe1cf40ce841306961f843ec879703c108763cb813f0f8a54c20f0d80d01fe475ca47838b071e0e7ca6b413986d2080415c812d0aa604e40f0821d03460d4438582511b563aac799900501ae3cd4426421d84020da409c81e1025a154c19981a308261f8431482c50e163b0474641e1825a068c2098af70fc104e61b482b902de080409680ff031e024c39e81390e1632c477c8c851e663b6c2a9870b1d5614744078883101220d412880ff00e6122425184a71586213482890490a86151418682f908ba379c0f0867d043a403a642c2010e1632c41b48c851dd53be615c820106d204e4385812d031e05bcc0685cf303a3bac79981c71c7601440718087238a09744df89472f453bde65696549dd757bc1b44edb8bb214fc4ee85810fc25b047854cad84ba0d9a642c9dd2ba12bdec0695ee8b37590c2834139831e0da415c816f04020ccc2a980db0e16094457b8edb02a23be40908809102a32b42cd80fb109a12242ec8585036204e41b598d7025a0d9c8e8915a8b3703fc096873d190a3e548e884a30bb2166ca1b4edb825a3a340968ec183623c0275fc0ff025a1cf40c787c529c20d342a096992f4536064ed8ef695ef1c2c06d8201057204b419985531b02054477c8af7024232e4405915922b6208c31781d89b035b3c3858f01036e3baa656c6290589) (q (ReplayFast.packedGroup 6 0x3f0472181b91e7522de0f0812d0e121d0407f807d010a160403881fb292108063628200913701f4038812d0cee07ec63441e1843e04b4044855303c2068c0cd889b19a23a5c45b84c32d263b4c19990e1204a3d9406e8e710231130e04c8051080a042caf7859f098522de02888b72d3e058c8128e9b9eca06c48764e97825a3e5a6fcc7b521a9334644d812d03c2068c10f80891d2e3a6c76080ff0e7a0ccc652831101960bbc6c88cd120ba36cc79d90671c860464a2f90b899a300ec02c83330aa60544090880f1bf2126c94389c104a661e4b80835119a22772760ce9b1136087c759ccb90a0d3a6e74b969f0112139a74bc89b025a07847cb4e8fa03a3c9c6d8c49b109935a605f8d691b625b34b6581530242203c40090b91d133ccc0e3905a9d07365431a863b1cf932f6024803b1b123cdc79490b902a632f272bd0b90936012c0a68253178d28a651481ad0362395a514ce11036a3d8a44dc12d03c2068c20284130336087c044980d113628a2739c33302a20484738c80f02a243846e78f650936012ca8989c104a641d41a890b69137173c2e88051010e039c065889b301a04b40cd95ef0c520ccc6b98e712042368480e8f27099e126c7c994c70a3d39c619985530d2d381604c8051080a03fc096873d29c2130e0c18541098617ca6b9cea31aab3b440d88e86945317442e78d551c0a03dc04380531962173c2e880f7010e014c1ab801f10520ccc2a987d91ae637ac02980ff0e7a28a40c18ccf0a82307421a4e159d4637fc0da8ed09c0b1744199855306160c440658d730ca937ee2a980591bf63cec82e9031029203ec129849b0fe937ee02c803b02a20484c3c880f04a64a1c24d8df99cea06b47d14d919c0e3acc0d68e949ae70aec3ec96eb2caa36446f880bf1ad236c4b6596cd02a60484407880121723ccc0e3981c9ad300ec71b8e3b1c16054c025811904a6126c9dd40bf82a20484b658809100a02fc6ca8d69036235cc6fc8e7c9ad335a470e8df9899e094c24d951a9b2b38640d88e72817f365405f4df1ad8a37666e98df9036238126ddc15702963a226aac6472d3e139e8128e59036a43b20f0c21f011204b419985532fea07846aa8dbb29ca1314273816f113634b424490e1204a3b4c8758151024218ec6f844e79b76539426283c501c6022410f81e11aaa5fd409680ff0a560d940c7820f03d6139c6948dd91a5a326c25390251da643ac86c90d302a257926ecc163204a06947b244e78e7a259427385810e7257aa6ddc089043e07846aa97f51b76087c6ec808903c23554bfa812d033a2dae5b58ca49bb3022410f81e11aaa5fd46dd852a9aab26646aa4dad9b5a43a431a90dc9b5b18ec31790de9aab03fc096873d0a5659543f087db2e1627741778c6883c35fd410f80890b9e17446968d5503c236b46ddc18f145536b6044821f1aaa07842e883c7063e173c6f4808701de19520f0c5d1078e0c7c2e78d2d2fea03fc096873d1b5a104c0c787d90f2e07846014dad8ba20f1c18f85cf1a5a04b40ce83671b5a1f643cb877d1d7e2e7a6d6c647311e460a6cdc58f29e9355610f85cf0ba234b4c0697f501fe04b439e80890a56104c0c78a2b195b32b43ec4d2d80a2038c0434cad911e300e3628dba945f3a646ff81c11da1223e3cb8143027e08743be920c905f033c73a4829a92e148472847cd8d06300a1e2c051078914ae096835f1a1a4f1a10fd3d10e82022409683330aa6087c33b84130e1214ac3f0902521ce3b4c87581510c7204845b8880f26321a24417835104b2366c83a452b825a087c9e885430af61944042852a81833b3c7658d7b099e0302384c25b04be0d9233bc12d195a4f1a10fd3d10a7e1514044812d0666154c6d6821f0cee1c243e6902521ce3b4c87581510c7204845b8880f26321a244178351078e41d444790951aaa0e1469647cd8cee36b410f8709080a4f4429f8739025a54242bd953f01fe1cf4185969f0622039c076819b0f9a20a446bd1912cb6623482e47cd8e021f349b582d32bfe28ba414cb710a7e54fc096855311ae2efc7868faf1bee41a434986912a251c269e88741025a15ec6ec81a28cef36b4329421f9b5a4f442a2953f011204b41998553043e068c0cd840522f2409487390eb0c7260cc0a390e71da6329424e812102c2204c98c9302843f04b42bd808906661c240c79179105219dc7ed902521ce3b4c8708a2b1b86127431e94e5101a087a414c65903ce0244515470980f64f443a08089025a0ccc2a98709278e0d9c634816128c2131481290e71da6438424e863d105237c6406951c9b5b04b42bd93d10a8a36b44cc8df11bf6066c202953f030619440118d329c071d1c5894dfb8ca224be252892e93b704844ed880e9be336b44cc93d10a8604b42bd80832e82119a6f5ce351e4e071c81140c19d9a3b2c6a58e8701823b226d6d3d10e8204b42bd81a31b5a37666f48dd900fe118c6344de9804e52ca6ecc543010e02dc2334dad825a068c384857b010601ec78586510fc1366e44790949aff3f2c7ea8fc91d323f4c7888d99009a091407d95f29a8f076c0ee80869a7f3d3c6424cbf997e627a696cf65035e432a667d0c9202e06c47ab4cbb83123212658c051194b396481281ad1ec932167ed8f6518b706f48764a2b9cb240940d38fda94432cb43038b5c925f) (ReplayFast.packedGroup 6 0x517c51744c38112130c3268dce898704b42bd84a501e6022429a8dcf078b5c2c096857b130e1f740b58a3113a1087e0b696488183045415c923903f6022409683330aa603040d0821f27a214fc03b836909ce1e1c517880f1026200445d84c3078a3d740e390de8f0f139c7668ecb1d9e37fc24c86370b87133c96a90b88987394c7288e551c2212640aa8637109a1a4c2e143699af6372c6e38dc9098628bc24d863702aa1a4c8ef421f825a07ec06081a1022a0ae491c80890aa6087cc06837f00ee3b4c27f8dce843f04540b6812d03f603040d082b9247203fc39e8089043e0da467b85c089cf033406c8e50843f04b4044811503f60ae491c80c10342087c2738ed30a57154c27fc7870ffe203428e8f6488fb04b40448ed30666154c27f847c89cf04540b681df00fe04b415c80ff0e7a1f6c27380c1057214aa4ccc49b04a62132273d65513ba17621e2d0b91ec2071c874421f82da03fc39e8553184e17042618247049a36fc8fb8db48183045415c923903f603fc096873d01120ccc2a98189078a18a4c0681db03ba087c9e8857b2a121ce45188f4f018228bc40788010e1226647128e511caa133c273499993323f4c0dc8f5c95ef3b347658ecf0c6e03021e2c11503f60ae491c83c4945f147409081551ebd26664078801217215567b081b91fad0f160c4841301120f14044812d0666154c4cc8554878b1f846e742b9822a01f404082b9078a19dc3a0964927a10f1608a81fb0572028c07f812d0e7a02240c483c5301a193432493d12a121ce469f489b9d323a1c0de8ed08e1336646e681bd1b19028e03e8071010a04b41858709126e1d04192818927a2192429a80a318d90ae60fd811501fe04b439e8089057219dc39a874106420c7c9e8964106fe226c21c8937219643b40e58e58926f096c12f835e88fb147409081531ea50ae60fd811501fe04b439e80890aa6062415c93d10af6542439c87410a8614fc7a7847c8aab34a476980fd023e13fe40788010f0d11f611f8709098602141998a2f08fa03f408f880f100213fc27344c3898635ea15cc115031207ec09680890666154c1e2980d0c960ae42aa47878f0e396244dcc1d1a751e1e870873ba17243aa15cc23f01fe1cf419985530616096c12f82570e120aec39d87350e823d3c2c095ff215a1e1c15c80fd023e202440294c11c4220660de8e808f0f37bc6ba80d30f0d15566948ed321c239646e790eb01fa356485c43c5810201f40ef811485733f1c7f18fef05720f12273c89f199a3942261cd6d1b8e36340698db088fb38947888fd31b3203346d843c582a6276a15cc0cd01b238b2113c555040f385c9e38649057107ee08e811501d60654096820703b6089c9e8857b0e8207ea113c11503b648e407581870112087e32585cf010e014c6424207822a03ac0ca975d27a21d048e993c683f707842318819296507866f48086823b04540758195025a03fc042807103f619da08ac089025a0ccc2a9821f03c208fc08a81a30336104c08e80990986050410382270c8e0f1427e8d5500760544090880f08fa035427381b10f6a3d6a273c7b521ad11f66c681b11b990f160449024844f04b40d1823f00fa021404483330aa614d426284fd133243646e79025044e3b4a103c1e1025a04540d18413023a066c04c8141043e130c11f80890aa6111410383c51da5081e222812d0346066c26184130aa61f646b982070f8a3a3c66781b7035e3d8a222c44501aa03746e344459b42036480e42078f2e38120a0c07101fe04b439e830b0e121cec3a0832518da32042c084450dd60b6a08ec12d022a066c0f0821f01120474103814108fa191c273447d83c204b408a819b03460474103889b0283042c040812d06161c2418f847d301a0502103c12d022a066c10f811d040e2bdc09681a3113702244cc84e6840f0454096819b023a042c0f08081043e1c2418f8141301a3aca08ec115043e0224103811d1136329245bca291e4e40347ff884d03c61a2ca62489b83c20454103812d033601c407f830b04ae1c2439a8741064a0c8c2c0847d301a57fc63191c088fb1cec03e8071010a14d4381847c823b04b408e81a288fb1d0449b4207825a04540d181e1011211f46c881e7047e0ccc2a98207078b39cc747420783ce097c6fd41e783ce0f14103447d83c208fc044812d0aa611f412f8829113635ca23ec12d1be2078411f80890aa611f4414889b94523a3a23ec115043e11f4199855306160aec6b481e7078a607479981c71c7511f609681151f2d0f1606c80d31ad5081e6d580cd1c75079e06a80dd019e35ba08ac1e1010201f40388085025a03fc45b8091078a045423e81e70b02151429f830d1db2081c1b2447d822a04b40f088b7078a1c24a7284c51136063c10f80890666154c23e8d291da603f408f880d204a43ac870863b0936547223ec12d1136104c040807d010a03fc39e8999301a1f643cb821d258e32b41dd8ff308fa1514a9885810f86482c2824cad81fe02044474a2b8bc2184208ac12d03c222dc1e294e50122226c0c7807d00e203fc39e8115040e0d9412c81f50d721b243608271232d04561868581022a420245bc1e11136063c45b8e71011228ac209808101fe04b439e8999301a32b41dd91d69ce322dc0f0889b031e022460141fb83f61d04a48858099a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37f202dc49b0766016c12983c5049a3cf21e2c51d101e06b44e08e44876700ec4268011067a3dcc7098d8f217201245e34011909a00ec6c58e0d1e8a133c02480110fdd0e9628881e7074a14744078801133240b46d190b91c6d0e9628881e7197a382a1c5c33b067a3cfa1b4cf231e520ce4795436584a6574a1abc2a306165fd420b870104ae09cc21882f0864b039442342c59b4206946c642b9899a58cc4d687ff0d1a220422f429584e209a410742558092382a113c0d9019a39d210fc03b2b4d081e28d95ca83f7099440e41e181ba20ba0a0c4970749018676590cd216201847ae411f829a26b208ec6930d1a1a1c60640fd9bde222c73a40c1ab86029c0458e6c8147055c090880f1002028c053808b1cd238641298524814737840308d92811301446a9401f803e02ea020cecb1af63b0c0208ec680cb125c866406184a647e2020c15704a6125c4d640078afe387c0d981af1c11000e032840f01fe04b439e8061000e03cc07e8207034233540b5804127a215ec39c87410a8612949e285c106ce26dc04383b309ba0144001830f05b20a52020c16b1205001e0308065081e09f4044812d0666154c00393d10af603043a085430a7e068433b8367278e01dc104816b0082077451880a3023a0da457b955d09ce28bc233880f00e62004a6e830c823b04b4032840f000e4f443a083670412028c33b857b00c24f1c0b580c10a8601040ee8a3103425424a9f80ff061e4f1444e8be11f09028e02882b306190106951955d27a6119a003c06100ca0224096855302da001c0ee85cf0c96010476980a31a8e014c02884ff1b9e061c64240a3881e04b41058677137e0d7c18f813d18be0472020c061000e192c2e781dd0c5205b4032840f025a24dc0518c6519360d5c00f830f03420144014811f2d5601048b791771d0237dc0fd80d90b85047e207812d01fe5e6c9e381830e824eccb45400780c205b4032840f01fe04b439e8089023e05040f08ed3043e06846e781df01ca089c29583c72bde042ca9586c70716001c3e68ce0844f01840ef80e500ca103c9e38c1f08fa0c7c09e421f9a0e01820f0ca8900c1028e207812d01720a7c051414180c205b4b1f411f8ebe0192030c065081e022409681a3033a02e405a80c100c212a4af48535301a17442ef8d0118be047469980a3053e32c208ec40f04fa0224096820b126e41d48638f65212a328c76940c1816202e4207812d27a215ec2a185451bce119c0398d7c80c304b4032840f034603040288afd00c217442e78d2d041619dc4df8323022b014464397a280c303040288065081e04b40d180b1016a02e404480ff0666154c3af811d0146082414f830d1da61604561803b0a0634b40a3816f024204544078061204a438441b90d8823b01942078089025a0ccc2a9820b0cee24dc8e8902521c241d486c8ed302a203744ed40c18182195406085cf0ba26034032840f025a068c05a80b9033a479404480ff0aa61f643cb811d0146021c014968b0e824f1cb2a8ebf0765047613e8333047e082c49b835f1052096468088b71d0e3b2c75e8eb51f2656aa060c065081e04b40d180b501720674044875f0182028c14f882916d604560448333204a438487590b70c76094c4bb40a381fe0d9c1af874102de160456180a28183082c49b8b6b06bd028e63e808680cb019408a80c100a203fc096873d011203f408e93d10af6542439c87410a7e12944ef811f1a8e3d3c0518cbb0ced047e07f812d023a045406080e500ca277c9e8853f0af612942a287410e721cf4044907f09c657ac1628c3506ca63347f98c84823b019408a80c101ca087a07ec195044d019608a80c10112050407e80650c9e039487090eb21ce18dc5b891d32631019607e93d10a7e15143a08739025a54242bd953f0282045406080e500a203fc39e80890aa60c940ed8f4f023a07840438a310912019415981a1278e03240c18c53085a0f1a032c33303121c2444d811f145e203c400846306a20f14b1582b904aa133c02d8065138241c2231c333145e203c400836523ee42446bf884d08c658aa0f0c0ff025a1cf49e887392a1214fc7a785430e8215ec04483330aa608fc33b81890e12226c517880f1002078412c825d2bfe047c1e2962b0f0e118e12a8f5c878b3f0c78895d71fa909563c384cf1ec107861998a2f101e2004042836504aa35fc233811f2c61047607e93d10e8204b42bd8115018203940ca94e5023a118c0f0432581fa045406089e5130d0ae68378f5d2bae436a08fc0d909863f4a07ec11501820394028816d01fa021c2e781de81fb05040608051022a0224096811d0572192c6e780fd0566068433b8c81064a0c84260818281fb04b404481411da604541998553031234a407e811f101e20041e247878076052442685131bf1130e06c8f5d037a437a1e2d0e12c5e43aa15cc11502da58940604141822a0304072812d06160c4449b8413018e05020fdc49b09224572060c1fb022a04b415c92390182000c64184a5095215ea001c0f3011204b41998553126254fc9e8857b0a8a129426183c503b619346a38a31003e01543c393c506d61f6c7668e871bfe3b2475e80cd048e000a3edca2f101220548738f6529e243623c3c0892f36060c64243c5825a15ec25280f301120ccc2a98535098a0f1472c8ed3113e) (q (ReplayFast.packedGroup 6 0x145c80c8f272046366c80d40978b562e7a04ac06929ca47943f085cf0ba234b418295b680d3608c2a9809501da18a432380970316063c2e4827b13be5b2c514824f1bb20764411880b0a3a01a4090438b8a3a0e2a2e4c097031603b43238095022a154c068c0d107c70f8c274457f809615fa2e1ce2b035a3c622cdc6ff0a16141c25d82f10d6e1b2c02b859b258d025e07686470b8a18a404a85530d7609ec37f850b0a0e12ec17886b70d96025c02b92c70b36277c362820103b2208c405851d1e3e17060da8e088b371bfc3cb85750ada04948ec8c75192a0cb40f8884a8a434b1c17843e3a3fe226c34340ed822a1f843ad91e501da062c0c785812c0a31a2076c7e10eb6477408a80ed07c605a40cb85d909cf1dec2ad43e3a58e1e5c2c087410e6614fc98a850681db1f8408a91dd0f2e1f1c1f191e50eb61cf42c0853f01d90f8e0cb83a7a17a460a076c5d905de05a461987ab0339025607695e9074e4b1c04a91e50fc21714178c6ff0a16141c25d8486812b5fd418596d904ae1c0404a82f0874f03b4af487c70f8a0e9c8f287e10b8a174427383e30a1513967f881b11e35138601f80dd116d118602585c087c712ec2cd43a78f8e03b4af494b885bb360475c427b81b620a208ac11508c202cc05b8571094e15ac001827b02de0e9c22880050f2e1f14517874284f70454a8584e5016e15c42b58573000609ec2e283e30a4109ee16e811508c202cc27280b7017215c42b585730006154c3f08577031e10342e185c90a4213842728451000a1e5c3e387c52d6e1d0c0f9827b05c2142a2e1c9df09ca114400284a70f2e17643bd8c4f2c16620c3e38c952d6e35040f982cf05c200dc07c86c51806080406d811b1016208c0ec8e83035a06d478f44e9913e3aaa261c33b0f0d0e9e1e083c918be1df41d3807119290b7608a80030ae615ac2b8950b05ba0f8c96385c52392139426142db85b60c2a261c0b717390f8e27480b908a200143cb87c70f8a273cb5b8743033a0f8c9b542dd822a118405980b908a200142b8856b0f2e000c16e877b189e582cc418c950f8e5adc1f181f31a8200dc17081110d750b7608a8571094e15ac2b985d902de02e40018081042a11842a982dc81a3034441444638986118a16ec14700de02cc27280b701721f848bc8577081a0b74290d2c723922e7216ed1ff08a200143cb87c70f8a5adc3a181f304f60b7401b82e10b8638cc07c889f093614843fa4069867601a4afb41159332171408a92c72392129c3238a898dfe580c28249d19e2206ac7b147f1834a06bc0d88fe6822b15cc2b584a70ae226642e286470fe202c422880050f2e1f1c3e2874313a20674a7083e52a3e04545448ac380ae141a544c3e5190e060a517c38107812746253879713a128867ba81ab1e25019e06d80668fe353943f892c72392141a3f8c00308a200143cb87c5139e1d0c0ce811107ca024c3f8438b871604824efc1511b75276e7948e851e5a3c8c792836d067a350a4eccf33303a06f47dd49d188a20014156829b2c061b324e7c7d5137e105a4e0c6ff2f0d26fe3cb87c507b21d0a4dbc70b20a23ccc62b8eaa93671f0ca7549998fc2129c2b58e910a060bbc3bd85ae81a3037c0684987816a021a22fcf331d5640dc8028ca3201d005622f84590cca10fc2208f231e624824b21400f807e012c0a68bdd26ca003c3f7843f002a1ffc43f80a908be36a433296432412367a481c70b1de11a3e8ff868f029a221481495e901d25b2a347c553009626b448190592bd203a43478e3e920700fc3f987ff09a2581c00a93648d1f022c01c87f30d261ffc17a80a6858b28845b942559b424064793902104aa38d401c814d092e1a3a15ccc5d023e055c0328009057200fc00793650ffe00540548dcb1206371a15cd0cf12064332004c065009600246c68f5d05723d62032c49b00c903860ab8c5d01c200fc00793650ffe005416280a91b8d0b160ab89ad058a3662070cdc501c23f4208fcda120323c9c8f7811f20390106288849b008221346c6884d135a3d624bbd1a30305222e288888a926f144406c8e8e920718ec596466383da084c3318742916f124c5dc489f8e163a8a44dc5110e163a3a445cf5303624312442c70b2025080e8ff8eab04064012126cf6f21de43e483b8dd12212012c0a5828b092e093406a98ce8a673dbc76b90f920ee14cc6e846c782ae1b1a417cd390305207663186cc900b0ce43edca990cfa2a5a3e6c3390f0f4b8c54f4709807a199424b89b28d8f3d0c75c8db92106012c07d80d5092e094c3fa40a3867a028a101c33d040508de3cb960308ce1b1c366803504ae08da363c7972c06119c3668d230f8e0e72349c9d9100a5302347c7f301161ffcb034687a3de213479945df8a06110c8f445c3abfe25948288f331d5640a4802900f09221474426833d06e253b440845c1809e01347a5457f809a0124707452b89260374265800f092618ec265951c8a4b369cb168fb883ff14448f78f3706d207fa12ac04b04a9146e28884f5029a3cdc6c48f231e5e133c3328b2e89ff36bc4d6904a89cf015412b808683ff3c8c7928f2f03c6199426581ff110a117a1c5c38b1e7a0d047b344c38d1e0cec19e900288fb094c1268eb6878b0f1475789cf1bfa3a146bb8e571d49118e46c8ea506723a821e2c0d301ba) (ReplayFast.packedGroup 6 0xe2c6d6806903de611c5088b5115be2c3405e861903f50ede96391c915110e2ebe08b70857345e415c4377ab961c2c6d64207a3fe03b44db80d7040e36aa198c02f2dbd080681b90491b5634ac80241e5800e066c0f2960b2c410796003819b02d24b1c3f091e5057207941b6820085730c2c38087d30ef60bbc94a85d8840336b4ae5409f800e1e5c3e287e1013e1d6c20691830346067c35a856d03e70f943a1409f8fc247943ad87c5000e1e5c001809f0ada15cc092871103e60634b2391830d6a1d0c15c89d52bd2032c074882f2dd60e4484882011452624c74989a90c32212498085ff140d080610098931d2626a480385ff0cf10ae604f87e103e606348c186b7024a1c443e381830132142a14cc4f518ba36b4596411fa3fe111408f901283e7154c00180070f8a1f843ad91e5013e15b42b9819f0f560a6409281f11a4a1f1c3cb82b92c420b84c4195ed019603a463384f70e861b340f9833106d65bac1c890910afe1aec60196cb1d26055c3428689076d07c6b7e91d903e20e4419842b9800e027c2b987e10aa647940cf87ab053207941b482070e1613d4b5d825305710796b6b870b03c90db6385836885330c2c16b82d32dfa0a6425480f50fd90a660f386bb0d8a170cb6583692b96047434281570c6a18ec4d68df2813f1f843ad87c50f8e001c3cb81a30e7a066c3d594e1013e0a6440b858085c312a43f642dd8a0e128c178429983361cf43cb809f29c215ac2538183050b552c2f9427b9cc231ea12ad1f3318e2842114c005055e30946728d2b1985080612a901283ff07d46314091874a02420f7c70b0129045641382510e160b74411880b104a00ec28e94fd1f2903b68ff84e9203a24dc6d040e3945237aa06ec7290e79034606890f31f120dc484f40d181a23dbc1b68f4c81a30dbc1bb9098816f1cb42fc40b38062060a04ac0911b2a06b40da8fa081233a2471d401b8296055c7b74007822a000c0038cf102de567462f83c12dfa006c3f085c50c8e00fc17840698d124d2a01fd6eb2b6d006e3be816f0f2e1d6c3ea85d90a7e16040cb91830ab61ad4b0a4007822a000c2a9803f017202dc059950b000e062c0c785ab2c8e1f8431485d10c8e173c0488d2d173e08fc2a3935b05c60aec9358183006203e410980d113be006c04a868100d102564ef851707c613940f78095050a3cf200dc0db01ba42c483787cd003503460c7818b0006154c06880e303fe2a7c97180ed206d07fe0c7818b08c503b60c788d9206a03b479540e381be0bec22f40d1a02a404c2618ea28123063cb2396fb0fc101a61c58cda800f00fc05c81150006154c00380690b8a174432385cf0faa1bfc259954d0a0a1ae4068819d0aea02443ea86ff1a5a08fc32386292b6e5bac93881ff06d20a6451081ef2b32038a0ffd5b728c20b5c1b487f103de3da40db8f7483df055c04a87cd25c63d044cd84e0812b3e0c2958f7a8123154c08a800700d2191c01f8003098a02e431485c50b9e1f542e88d2d09661bfc282809501a206742ba954d0d7256dc93896eb23de038cacc822905c6121c21f80910b923cca071c79705d25bf43e28d6281a302e420b92712b6d025611f946130ce0c2cb7e91ef24e20b5c2438417087e02440ff8f328123105c13d84591102232c04892e30c26401c5be4091a06606ec7da4069800e00fc08a87970fc21d6c2bb86e5032e16ac39e86ff09662e7c36682e12b6d001e04880070c8e0da435d4007812200fc05981150fc21d6c2bb86e5032e10342c0873d00d214fc2a18797000e0da43e384a909be1764b4a806f090e0c340f796fc80d302e429f8069032e154c04a84a901a1025629f8741032e16ac05987970bb201bc186923f0dfe2e7c26f827103de0e8c21a4091807e02cc08a85110d76024431485c50b9e02542cd80dd0aa65b2c3628c030402170c12784932bed025628880b92f4e0c2a048c5110fc21b9491f4069afea45e4158403f822a154c034809101c65394af4827d23ca1f8431485d10b9e34b411f803f012a062c0c789df0b5647145cf854726b60b8c15d926b030603e428b878700ce3d723c3c1b121be3c0489690a5193e442a28bc9df07c6019c272d6c30a563d621f1c1b107c643fc295911487c7012c2708ef321a2448c64f90a2812b00fc03480e32bd202541b4c4e5034a06ac7d040958aa601a4a7291e50fc218a401f80950b9e1744696823f04fa0454adb82bb05322744510815700cd0a660a581a503623fa42958ff682731c2c8574075a23a2014841403f80d253948f287e10c52038caf481150006154c04a803f0316063c03a83e281db124c426407580ea40747999029206e3aac17c833b23c628cc09c836f05c6410a03ac0df0a2e40548098ea306762a3201fc09500d253948f287e10b9e174469685c501c657a40488051022a1e5c00185532c261bfc03a8125032e31840768299007e401482c9029303a3eec81b83390bc22a4a01fc6ff29ca1e5c0288d2d0122318414c94f70a0a0da4b6395b7029a00fa13dd04d037a3ee201fc04b047e47bc13d826104520b8c243843f0f0e00fc26593648f0f41340e4904086d33cbc79b836909962a3214cc2ab0532081440e45c98e163c9a13dc70b204103b64ec80df2dad01d6a7280e3012201443cb8553033a01d4153829b193a579c4ec83e301be))) (q (ReplayFast.packedGroup 6 0xf240388007001e0f0421796eb25161e5c00a85c50c8e1f5420b8c9d0082066c9ad82f0808315d42b69614802b000c0b7928b0782567467887e10bb21d6c8f287ab0a7e585417095c5053226a41bb8670801f05bc3cb84510ae615ac2538571000a068c1e0959d07921df4b0a80710fa650e4b0586b30d8217644aa87d5082d00360038553013e18a4323800d258e003c02d807500820abc00a95912d3249ac04e823d023a01840688ae10d062b9203ac007013e191c02d84f51a4a003c00692c70faa18a4001855300820abc00a809d04060474030824d03e201d462c81d9142224e4503882708aa4a1a030cd250406154c385821e8083016c007809f0c8e18a400385530122080c0208061031a0da2020c007013e191c007800d258e016c04882030aa6028c0c680b70b5601041d087d3047e4244380823a8147001c04f8647001a4b1c007805b0122154c342811d0e16025600d8203012a07ea048c5530146047c0c680898e16276202dc00f001a4b1c04f86470b8a18a400385732392154c17d80a313be080c0ec805b104a022402782b881131c2c2a980a30406277c0ec8d7311160314836405b904e047408a8df8801f0034963809f0faa173c32385d10b8a001c001800f0112039c04f85c50ba2191c2e7800d258e024402d85208123000c003809f0b8a191c2e787d5001a003c27a87970616105c375870106fe1f4c09287310e6a0244290409d8296055c6c78f3d1ed634ac7b34089a58e067c04e808881cf02fc7aa82f0817f49aca08818d0b5502768c7927106150246028986705b60b440ff4089882e0bc402dc0e701120c14064802f013a0046243983c801f0034963809f0c8e171400385530ae647241bf819b0122277c007817908120f841ef830b05761c045e4801103ce376405f805b1aba06d46ca4091800e027c2b9819b06fe171400692c72392191c2a9800f02f210241f083df06161c045e48011012207ba008d86703ea318c282400f813e173c003857306fe1f540018417054a0a5cb708451000a1e5cb01823713661b32006c09f0faa173c32385c50c52001c3e2800d0aea15b42b98011001e03b409c41f1a17e41bc3e690b081db06341578173024a1e5c076843107ca05f43a18c61077208a2076c01b024a106400181f1023a03b200dc1f3003503b6157820309ea58ec69280030aa6081c1268075043e3164076820108aa284210fc06500122ee2103c4f52c76000c103821f00ca144c100421f855e080c27a963b1a4a000c0768c5d140d081e34282031a4a045c0018bb9129a26045fa895e82731f5409286290006154c09c819e8403019c5818a8d284e2cda0fdd0af135a370209cc36904061f143cb81f3027210c44df83d90cbe0014ad68beb06b64c544d684cb1a9e1c24611413983e613d4b1d8d250f8a10643cb841703e209f4c5487430d0a04e411f9091072236da0f9c14b02ae1c2c7a94139840607cc09c89ad0e1637020f9c203012a03b60338bb912be2534a13899a812b080c00480e0801f0044003809f0c8e00342b98553001e063400ac2af023e1c2c100400f813e004400685730b9e171400380030aa6191c3e289d901da47bc8ff8d25110a172428d804b001d0046003809f0c8e0034092856d0aea1f143ea85cf0b8a000c00a81f10022000c0cf8417054a02520a0c08905e102563e3879705e20b5c7e698b7086900563cb8431061610240cf92eb03e5003e27f87ef25a621fc29284cb135a00540078da2801b1f1404f8647000e0dfc00681fb0406277c0cd83dd0b9e17443148553012a0184020823f212211f402a808701ee4714c1980f90d02046a030c9df00c214cc36381d91046209c4058f151d1a0504481404193be1c2c020409583360f7406e87970aa615ac2b8828529c260cc04a89df040e1c2c70a42078406016c34b420381b611120fdc553014503b622280df01ae36aa051c0ed23fe13a43858dab20523ccc06b82030d222132006c09f0faa000c003837f03360f7420b827d01ba1f143e385cf0c8e154c2a382a503ce081c0fd96cb06ca00340f3840101461b1a006c9df093600346e98e01135a359a008c54705e100361d98011001a087a008c0111e2a530ca9941fb87ba1f143e381fa8573047434287f2840f154c10381e703de0e9481482530d0d081e0cd80dd03f71e5c2b58571050a4daa0f7c3c51d55027e04f81e503de07ec0c684e72c4107ee3f0875b000e027c0f784a903ca4b1c3cb81a301ba1eac20682070ad6582c14281fb05de472462696950dfe272caf589df0aa604740c180c901f20b7c23082b8840f12a42c096050fd907ee3f08007034610343d580dd23ca027c0f781fb0952079496387970006154c2b5960b050a0bbc8e48c4d0bb25a540a386ff139657ac8bd820685f700ec01e80391af10ae6ae5868503ae1fd442181b1035e3bb2103c183019203e416f846123fe1a1410389db05721fd475481c91d610ae606b882b05f6367c6bb8da506de0cf44fa4207a02e408c0e48f2683f71f848f282b883df027c0f280070fc2479415c81ef09ea07ec1038169031a460c2ad86b30d6e1decc4285d8840f479496385ab0fa61c0414c80691d2507ee2a991ef023e1c2c8248dab1e66035c34741efa3ca0ae40b992c70aa615cc2b584a72c16068c8e4840d050a081c1db950722f6) (q (ReplayFast.packedGroup 6 0x71c72842a782a2055c76f42a59e4206c47fd40e181c25b5a151c4a909e90a6e7358d708533033c06a8d74852f59e42a8408981122cda142c4470aa1025e955890b012d09ee385914c84ab2d243008b3c846f08dc0ce424d8dd20ad211ec14b02ae3dda11ccf650e163e8a11bc19b0172105a00ec1e30039087650783fb1529081e29e8c1a8407155472a41fb956e3fe20f3ced30e163c0a0c1ccdd16922cdc3018b66823b45b438590ea822b43ac769856321a5042666881091c6206b47904109834e069471040e79fee06947d5401b800a079c00d864701cd034607d8c9e8037001409c8207022a1bfc00d87e10212047c3258311023a03b4101809926b6060c3e282e3043a31a40fd80d0843b12cc99b98852c850346101809926b603b43cb8c69082e320406886eb1915034637f983317c2044cc4280d083075bac07686ff258e4ac4b6e81830a0a00c436582392ce5080e37f87971386142c97e82dd0d6e1b0c3bc8c6903f64daa08ec00502720454101935b023a5042101c01b000a04e408a82070fc2192c16e92c70ef250441ee935b25fa31a2068c7970e8647640684115800a04543238236822b001409c811502c604fc9eb96eb1f8a5bfa08ac01b000a04e4073811f0622192c37f823d2d7e080cadb8115043a0b8cb7e800e847b006c073864b2e0e006c002813901ce192c37f87970a161adc361887a846f081c3f042298c0233b210fc60b0bfa2d9a10ec21d20863ccc0dd8fba843b1724385901703763ec201ac0352c85081e3ea85ac840713d425984a708d2110c282420189661b9427841ff95162a3c5438079153907ee07f84168127024c05d41f38d7213ba0f2c3631a1a0d7a00dc1e50172006a0f8d873169103766408362803700140f3801a813b0d145a1404182065fe200dc0050b5a1f54325801b021204e404e876100821f1406e800f0cbe5bf40f882e326b606720f8c6ff0f2e07c4a70819c83e3142c16e86b729ee318cb7e9397241107bea7b850a83db07b4596978b164d07b60f68b730c1e2cfa0f6c6090c1a2d220f2c00503ca079e0b485d726de003a0f2c09d06fe039a07bc2d3061d02860518508813b027432f800e813b02740c78005014203dc00796fd05a64b1a050c0e7000a102404e81390c8e028407681e50df25bf496396290a15079637f98850021028604e8005081e102400a811f097a0284b25818282835bac4a8411f810a047a084c07300de175a04ec109055a0a6c15180e7023a00143ea87610c8e1e5c5cf87c7013a1b3408a864b001e583c28086ba827301fc03d85d68213039c3ea80050ec2042208fc0810bad0426084811d8ef2003a084c0e70c9600143cb810881bb037407b4109881e04240cd411586da038207bd4fb28ba175a076c4c10661039e00285ac81c327440d881a51fb1037616982d72dfa0b72068c6610d860042062c3972c85001e0b78006817f12ccb4040b382ae4842055c5410982542ca4f40a38d6e4f7a04fc6b32f6d02760b1821c812b1ba427840918bc6285a002c095000a192c0b680910f8e077c3f080f301ca0e9a048d60b0121025e380934c812b0014325816d0326077c03f80f301ca1bfc048853f0fc2142c97e875b0976527a048c00502da192cae640898bfe2d9a03acaa7154618045524069885e51aa032ca8707f6280a02dc2ab2c69005635b972c802742d47e581c11c95001e67885d8800b000c002800707821df41c38b9e800b001400381630f2e000c00985750ada049402d813e8027000c0038075002a001403285c5002501960018005000e01d400a87c702c604fc08593d72b0e004c3ea819b033a0a9c20b405b8b8a167c02d401380ca1f82002c075000e02240098cb900d21f143e387e101224fdc8f28163024a04fc2e3856d0aea1e5c1cb96eb13fe0c2c35a86c3000a460ca5781972a6e30bc66c8d3d19de332c26880aa81234fdc28891e502c6049409f85751972583c3cb96eb13fe0c2c1bb95c48113001c009807500d2058c048853f01121602048c0dd043a02263ad87e0802701d43e3800702c6000c2e285cf0faa04fc01581250216066c0ce808900260d5a044c14300a60e5cac38261130e105a03ad60b000e01d4092910e80eb025c034c00702c6129c00a80690faa582c2ec4069800e1144002857102c6223c2e287e080c360fc6098c0e802b1144002857102c61e5c3e2821d2a6227fc96f400d8ea626c2003c003001a001c0b7825d0791002601680b2800f00340038003002a018490480690ada05a409280750b8a191c2e780910012063400192c70112471437f82f11396060c05f935a811301f407b8211013256444bb40098c8e42442a9808906da0022044c089023d0246963825b028101d6034816900c2003400181e5031a1f842ad91e50ef60ac410a4069802a018404b40658eb6479410a8581010a0204aa44061801a000c3e387c52b26003a02dc75f0cc5005600a8041a58e003a00dc6471899005600385730336068c22880050ae2129c2b5800d0f2e000c3e387c5137e53ac0f6828505524daa004c01b0406002403280e1012a42c2007c0692b822dea006c00d001e000c1cd83c0801f000c003800d001e05bc3cb959d07824a2cb75842f002a068c0cf82af00824d6c35a822904aa460c98b92e304f50056001800d02de33c4ace8c5f2dfa) (ReplayFast.packedGroup 6 0x3bfc2b09148850f28e4a148a56829f0a1c3f6814f1d0907be74581ee93eb518407b81f4884f109c50d49cfa75e273a4f0c3ad15b9277e5918bd093b71a0c3448a7093b32c4c1d68ace93ab2cd41d68ad493a349bc3f049cf84da1b9c04f80a30d9927362a0857c939707e436e8292937f01c403783c91a8920e630a8515107126de684949a91c31d3447049b38f1e1bdc4d6c263248924f63b28747127926a69d189289333624c5b145f18a7a17c24c3c53d0a762cea4c0ca8f168e0eb456b44279406109c4f44957afa2255c5b2497785ea292245fc53d117d255ebe797d116ad254604886891d251bd632e86f50d6125365498adb075a2d9243fc76f10fd252e0b9812a89ff1ddc4a044818f025cfcafe848109fd24e63a397e690ff1dc443f493781b2228249acb3b30ea2d5a481cadb167a01e45b248f3916e295246cc2f5149522de6608a56913f04e4328489ba2ee3c342b19154911f03dcb7e42d1aa0e0b42445cb2700f22b52442d6ad1a6921fe3b28aee90f7107456d41f183e22e3a426c793062e1d64a4e46fd8dfa08bc33d484b862a2732379c6f32e1d210e462891f289d150e2a193c2905744d47c3858b227520a624d88a08b2b0c5c3a687930b29209690c92bb0f45208e3a98ea6904309ccbfb481d8e8e14f409548178eee0c6496b480593522dba205c40b28f51fd6462891f106513ce568919d09e51a4e13b832d03e9012602486928fdf1b2cbc346c398122dc21bbc37721951a0634086c3208919c63628fb703923c3a331c6630c5619c23f6c3e3050e3ab23e6c245049e42523dfc299019a390a3c3ccf52a891d86b8f85d48ebf003c5bc98711711083612e820c8ba32d6458383f715210cc62e88b4881bb30a419880dc8e7f3354157873d86aa0f2239bc26912ad023e25296a8811b02340478d748e63317cb2146818d861a02394c57b094a4f3a338c67121d11c2689c983721d51b4618f836281df03bc8a046c7859e10ea0d9c1b3035239920d9cfe7036638ba361c6c30fe23c7c0db8f168d8b06f40e18f2c8d8706a40d28f8a840b08140fa46bba28e06bc7d746b58d6a3b9a033c24f00cd1ad6772855d0abe3b8234cc46d08d60214aec468f8ea60c5c26d46878ac63c1a342c031025d1a067df81bb1e7119c687286392045198e87490e30c664082279c421244d09be37480a324ca13cc137826b2101198630589348977138425d463b81fe554a077ce770366417a049c0ef0125088e13882228c6f1ae417546358c7662522f8c6ef236e17c22f1c65b0f260c5cb5991948b9317242f145f98dce18da2f9c79319d516ee31a8b3b0b762d5a2e3c5c70be5170e2e185f88c771f7c2e046378fbe1eca31ac5b70b662d1a2e8ca0907f22c122e0c5c10ba1184e493919b0fd241f22fcd131207618cc89b45f3a26240ec31e912a8bc7178c2fc86330c6a45922f1d05f20ca18c482c45c98be6178a2e1c5c90b85171e2e386390c7644a22fcd16b0c7a45c22f1c5e3144e41822f9c62b0c5e18b482b45e38c7218ec8b345d1a0ce45cc31991768b8317042e845d995260fec50645d1a0d218e48ba45c98c5618bc81c45c7a07218dc81b45c3a07a18e489945c18c5618bc83145af9526000c5b145ab96e62c2c1fb8a948b3707f403c8bd28b0315ac5c4457f97122b8c1d68a9a8ae315c45de85ff173515c62fe86091745155630f84230aa915aec3b8b448aa3185c2fe85508ab74654baa83488aab55448ce94568aa314ec84345339f565cc47fb452b81de454a12ad1630cd642aa044c0890c021834595421f843e0952292c6e104ca136a111c22305d50a8e25382a28a43107c482451d962223f4571451b968a2de422b8b328a2f249c3df4513a53e2082284c051158513fe118803689e314ec95944ef98c6142a274c61722ed139e2118cae89cb19043f5822a89c32c442108a54899b4bdc8ca44c391be465225dcb25083e2a02251c94b0f5911f6369927e859f0b3c16c86cc86ff5b341bf8fab035a39f2163c1c11c710b0685082c1058e3922231cc632e11110e22186bb1a3a06c42e042d3896660f215cc2d305710c0683383011cfd0b4e169983088c350d4007445fa2ee419c0d88fac873f1d041cf4445881e326212bd3331d7503de12b80f6888705cc3624021883a008221fc6010d31048e2028122880305247ee40698efa01a21f1c1511b050f862528cd287bf090486043d982be4a8a1e2c4bb18610ede6a289e085971bc4165428f8d4e0a3a1d9c6190e7d0e9e3cc8c8a874b432c7ed838b838643b20e2ce4f038a38440d78e3486ff06c40da8e1c86ef1c2c89f4301836a45da125c3010496107c58b436fa71e58dc2d7436d894e08d21adcf0d06b644621b4cba916e50d96b0587de84f709ec869435b867a423a1abc0d90e6d0d168b7870b21d90c1e02b8037061a110c2c042fb85f645ac6f984cd22a10bee17d8de3099637b217dc4cf09a2452a177c307060a021a01ad599006a084a170c3e508710b7e479870c85bb1b4436b8a1081cf0b7407381ab03623c7216ecfbd1e6e06f483242d785ae419a16dc0e926b50a9616d82a5034a06ac7d742db9f823cec0de906885af36cc268904e85a706d40d88e2085a313d48e4933685733cec88090688037006c9c6800e856b1a0c04e42b19a36465a156c0d701b24382154cf5d21be)))) (q (q (ReplayFast.packedGroup 6 0x1ec4206817700360fcc1a18b5f16fe1d94377886e8687154c2e2875b2762565c3d8840d0d1205de3d686cf0f620fcc5c4847b16662c445bc8a1516c62d544c683170e9a1e4c32d826503f214f43b485e30be61fdc22a883f10d2213c983984b07aa0d0c1a4824f02ee37d23fccc0107811c9e3ab87f8899b1acc3d5845306cd098624c848d0926439c86c90d319ae2faa04ac2610a5202542c395b70e4d098604a85290b0e1ce427a8451294a565c8e2826114fe29dc5358a63150a27c400197cf099a28d239cc529271a0b42130c52909ea114404a8587238a28dc5eb826110922952130d1a1123a245446f9185232a29e4539982d14bd025604a94a5061614a428485c52e8260340ee81db144a11e46a387392dc22a94c4780c9005a00ac10987d90ef6582c4e8833f027a0e5c13047398b8a5d040ca95b72c8e5bec3ec40958e72296404a97f1148629043448a449093000c51947398f3a471429484b30fb25becc1e8849294a293439c862314952126b7d85292b6e13d239cc30b0f3a1f6437f91c90ef24b1c2298a5500361944ac695b713d21e744248739085e000c20b4739886a10141e08951050e42ca393c529096628942efc50b311e47b435e86c10bbe5aba271c7270e7215f2100c20131c629ec3448a7c840329d44ed8a72812b138c04a8a7714fe1a245414095812a09f41e591c50a520804acb96470faa0fcc185843b13ce29b4663824b02ea063c7e749e79232293204ac4e313ce14a42598095154a27c24f3c4e3238a56dcb7d94a513d627cc4f898211231138e4f784e313ce27b251bd4a513d1279e4f784e313ce28dca5289f2946f05d436982650d1e000c51b49e789c6279c1fc891893cf138cc2794a513cd27b61e584bb14e605d4c3494a513d927be271852909661bfcb7d95b72dc2025436789ef04ca0fe45328b8914e61d1c0ba892330d25c6c51e4a6584ca0fe45328a7502ea61a433e8419258e29f2532c747104a24548df86890d0629c4b8e918693df27b4508868913dd279e00189e689c747145328a690d12299a26ec4e309ba1b3264ac58d0b16441a124c249162d322e88c903103623dda644c85918c9313e62782a4990350945254bd78ce232045b44bc997ae2f22641c6251903189c5a64bd78c4a189c5eb4681a28e411c0d88f8c8ce318943118b5a858f1a04163867098fb0fdc5494c7b81fe59fa63ac09d170511fe631847f006d28ee2158a3a9777108cc24487b90f62c22481c90316112bc65dd8b21171201e45784c6d8e8e2d1a242c4852726496c28386b700f62f72633c4051851252e202894a98cb1daca244c618c4a318447347a982ea1d4418b83f70f5226e448a86af2f493186462892d2729252e07f8321181e31cc29b894a98b31a0c962488b91162c0a2cdc59b1711222e4458b3498af29544488ae298a73fb478f858d1fe9313e9ad82b8989b0b6c15c465f8cbe5d4261ec65f2c391b1e32f86c68c77197c31d42cf8cbe0b3a295c65f0a5530ce32f96228563197c15845df8cbe177a02dc65f00b5011632f80449863197c7a74c2f8cbe32a24eec65f13b9309e32f8c3c876f197c1db4c258cbe313a023c65f008d308e32f91ae88e7197c2394c218cbe4daa60fc65f2465307632f91e09827197ca97456f8cbe15ba607c65f1841303632f94e09813197caf34c038cbe57aa1a6c65f0699300632f961497f7197ca1b4bf58cbe54c25f9c65f2a092fbe32f8c1c97d7197ca7544df8cbe137a5eec65f232d2f4e32f920c8d9b197c36647438cbe1d0a574c6ef2fa2472c57f4425884a2ba25d1cba317112f46914939488eb110423a44ef8dfe13ba4efc9df17112ea6c088ba897932fec3118bee978f10a4ac14bbd8856295a5d4cbf30c46300251dc42914751d3e3a9874f152d2e8e5fd8af103fa2c8258dc4ad0da61e34bf3812b27ca2472576c6250e1d11f6312847c8b372bb42cd8b1a97372e6c71e81b50362386a5cdce7920c12e66b348b3291b309444ad47f1897a5cca362c8d9141519c634086c50ce21fc478b42c7836e19c20d9c2c70366070c0db81cb1c4506ce16381b31f7e06fc72042c797322e6c1638fb6973706ac0da8e28973306cc8224b6b8cbe587421c4a39885228e25acc423160920e62ff8838911f01f444745f18c4217c2347c3f70d1d198e2d886628bc71d5c2f144638a12118a269c5fd09a52d0e3ea8b8c8d8b06ac36247bf814a1efa596c083165923ae30e93e2873f1ccc1cf408f89ba023a387c607245e23bc38784ad0e325e142f4485f881e3222352c77710bd05063be814086f71dac1bd46a3a7fa1a94351482f8c5223aa269c75509a50446088882e80cf055c0334b2d810a43f23ddc6e10f75007601e801c964b03eca6f465f8cbe1d7a42ec85d06152c8e07a84a918fd231e26588c6858b022416248c79732231c5d64af78772263a577c961129e0fdc4ce4ae18b5a18d256ac983132e19fc4c44ad1861a15f23e6c7cd21352b0eb9a87ac956f118400d40a1813e0282553c76529061e2a3dac2470f692a9637296e0954728a4c4f49d593aa2a32544cb8f153e0eb45734a8185321efc6d94a2f8582432c84a82c91cb127fe2d489ff0e8231ca4f0cb7113c22a52514c7650ee22b921f1c9d91515053e1f1814e812302445c44a27806e31bcc2b49ff8e4a1cac2d447eda2ca) (q (ReplayFast.packedGroup 6 0xe40af8017108e551406580e521c239640a8d2f32171051e0c283a4827b06147ed8103067e0e2c865401782ae3d9400b814721ce056c85b81551da6040c19f813d0749051e09e83a5002e055c7b29539028e585ca478ed302a642da0a3c01702ae3d9467b85c50b3e16643a180ff242a3b4c0a989f9216d04f600b81571eca04f40a39025030a3b4c0aa90e70b3a192410d414782a2005a09ec1571eca042c00b8147027d005e1c1801721ce19240ab8f65027a16740ae8fdb04372484283415d82e6055c7b2801721ce04f42ce90d90b32172c2cf85c50b0a43b432490e121d618a467b83a5038254e472c874301ca03fc90a8ed32352434c1c68dcf172e2e7411a413d802e439c876864921c2055c7b2816321d6014c3148cf700ee3f6c2f0813d1da600ecabb81430062043c64383a5187a0e5c1c380ff212a1f3485b8043009a057419d90c7032a373c26782ad105105765578627157504f60ab96171ec9005e0ab8f65002e3b4cb0b80171da6124c2d882fd0b0a18a409e849d0b7904f60ab8f6519ee061417e90eb1fb643b42f0815d020618a445988c90c2204f490181911b9e134486982270ade0e4c1d240178b62194c1a790eb0abe16c40ab8f650c5243b4327849d093e1614aea89db1fb622e4459810b2d9e20ec4059359174a432c1b59095048e046c00b821b2a6a0aec16d8e58893f127407990eb02ae3d9431480771fb657542c490d909420584abb814300660e3c398434fa1d6157c85b834f1f023f6c24981210676062486344938b62194a1a7d0b721d6157c314881311763df20abc38302ae0d3c0c28ed2869f43ac1a790e1093e3964319814901f6124a24fc633069e438431481871b9e06141568ed3029203ec24f90d9091a43ac267851f2e8e046a24fc34f030e1524869850121da127c8e285030b0e1ce45eb449f8a92434c24f834f09da58da319c54921a60d3c2a981851da643ac2af90e7094e18cc0c3958d0e0608d425984ed144918ce87681c71cb115260c28ed3069e438431481871b9e000487544938926533c85c4493830e373a1a7d0ed0926071c1a74493a1da18a432490e721d6436424784931da612560de81851fb5124e2c5855f16490e0e06a9024869f13f472c42fd8aa643ac873855d21a6089e67b80d5204a05941138f6502064fdc90192150c76152432784a508d1089e06a9025030a055e62d8fda81ab3a6c0a881d319ee055c87390ed036a06ac31981b71cb23f6c865810b067e42dc11393f72c2e062c1b58783072e0e4c6e786530f9a00e406a897917725ec424a833321a615bc90a422783a60264085833f1da6439c876863300a6054411382fd21d6194c2af8a95167e54fc06e42fd831e373c87580d50abe1a5a113ced3007642dc08590e721da18cc0e9833d067641d4863818f07ba373cc1990eb0ca632cc06a855f212a1f3459f804d17724a842bd84892a95055e0ab90cb069e058c67b90ed036a06ac72c8fdb02164a649b4944d2a560e4c1cb804505fa373c06a822685fb56dc8d2842d3065089e76987cd21da00ec86c804f02a2089c17e434f82ae432cb678fdb035643b20abc1b721d9054667b815902ae052c0a890e7216e3d9476993f70206585c1c78383069e16643a142278c5e43aa07ece7f1cda39d424990008183089c07e822701810b6664a8f7081eb307c35f8409147a56449c5926705b2102413688f504b603d41874a41865e05e49aa4a3d84da102405c94b48597098c17a82ca946f06249354a35a94a27da4f9d325153927c6055875b0faa48843298de52a1127be3118b2893db183c99e49eb87e20624ab14369843e0da24f3c16f23fa30024edc55f0b7926de72483711c4126ce37f97f32345081e311820691db2fd496f48e1a5f2006c32948b197ea0512437c53f0eb6309241fd35511da463a41ed21f14211a960ba853b0c4a508a2acc83d166913fe2d985fd07391206b9f805709010ece30083b288f714fc3a1442184ca0c5c1fa8d36873b23143f588b113c619040d2928085bb24544d842c18a7a188c839428d873a0b9c65f41e58582432a0bbc6e10f4502ae41f828d17121d943ad85c516aa4ec450a81770faa192c2e785b101562de45b1874905ba2a6c23d812d2e1646ac634817300fa15640f2890727550b7629e8b8916f21d2436e865b0eca0b74588851d062e0fd439184e129f21d7a16ec6210f1e1034b238b33095a26cc52a975f15c60c54352428d8eb64ec4146828f99f6285a146c5cf01561d6c9d882dd000620fc3c785c508422a745ab899516f626445b2876f0cb607e4be7853d0c4224ac494828d108223a427f8b1315ca1034baf964714ae2cd414789b28843173c0bb80ab000620fc3c7864b0eb64ec42e285b10eca108443783c110921a2454b8b5116be1d341d688e1062a14f431089b690df1a243c78b5116be2c34be7840d2ebe24acb2388f306162cbc21584ad1941108641f800302ee1f5447e88490d122a5cbde800f29f2108447948498d122b7a41fc1770e4f1f54c4f40ab8eb61c4405543438f0257f20bbd1c50eb61ec42069597276217142a9817706861156586868916250d0e2e285530eb64ec4acb87b1081a05dc00d87ad0d9e5cec3c983431722285c54e8b3516ae2d945bd86ef04ca0c5c256876f0a7a196c39343438b8a154c3ad93b12b2e) (ReplayFast.packedGroup 6 0x16aa123c1e1152612f41208a8f153e329cb348915230a2a2c54f82272d0a2a6c0f08a93307649245484227844e0784549894f190d091630e91b0844f2a6c1138a91286a1f6a120c1e13031089ea54826b044e16ac54d81e115262a7c8e286d30f32245c547860b2a76246c45284bd0dfe4e0436686e925b5089e0f08a93153e52a454e91c5234a52945478a91194e613454b420d8ef21bf4a55843483c32a2c54f820d0b56078421f8a912f5e2a82110c61910e108365458a9f295252946538175041a6174547420d83c22a44ab68a99153a078e3418a9a83c32a7ca5481e10b565294653862313e507865458a9f0c022a5c9ce891524c205d44f141bf8a7612b445341698e0a181c421415d8c2e230c495888d0bd101161cc80452c2d056e0ba9093255a349a0abc61d24f5052eb238466822b14fc3ad87950ef6128c00285a927964fdc61e960a82132dec54b83ad15bd04065848555141903f6048801681ab106c58840c1881a338a046c8ed0b3e4f5a02ec2830f4500f625685f08047042c9de401f803e398c029802303120ae2011c053037e388200fc0571cde014c710806f00da00a40388073003e390c01181911c0e017419981191012203c4448883011a03041fc893b0172260c23389671cda27b401e89688183007c72180230322381c0298e2100ba0ccc08c881110ee061c036807107fa09f44b09351104209cc57b8016815b4c5c00b408d80ba5fb44ce403d81fa00f42bd405d803e390c01181911c0e015472480531c420174651822680bb007c72180230322381c0ab8e5f004e09f41068e470682253a011c01f1c86015c73780551c92014c710802700e201646ba8039004606147188e7f011a040402e8e6d0916110426880c12fca154c22c887d11021f8c3ff81e3015a538c72340c19aea007c72180231cfe017473684d1030a38c404681571cbe0154724833306aa274c723405d803e390c01181851c6202346ba81571cbe0154724802900e601741998355025a391c232828b098a534a02ec1571cbe01bc03883c8804735d40ab8e5f00ae39bc02a8e4900a638840378e070046391c02e80c10cd632acb888988818300a403984690006263a02ecd75003e390c036807101820ccc02e827d05120c4400b40c180a6388402a8e490046089a02ec0571cde39b424580531c4205246ba81191012203c40988891002220c45d80c1007a39ec2c685610b7e11d433f845c807b015c73784410916014c710806f0c92045423840238516328a00fc023044e014c710814b00ae39bc02a8e4900de01c401e8241003e39b402e81091c0e328c06a827d101e24bc41b8e748213014c0ad8e2080bb007c73680551c92090401e802300a638840a580571cde01646ba82990516328c70397e50aa609142b98e7f1cf6163431c805c803f0154724824100a638840a580571cde0164245801f1aea0a6414591bd09a239fa00fc1d300a6007c0848e06803f015472480531c42015c737806f00da01c40398ca304fa007c26282208047015c73780551c92014c710806f00da01c4039815d1c0e05a414c80db03c2005c0118e47194609f44978247003d008e02b8e6f00a63884037802300e20a7c8c6892f048f13147368221945a39fa0b4c33300a638840ae8e070232203c01d814b00ae39bc02a87b51c91057619980531c42052c0ab8e5f00ae39bc02a8e49005201cc1aa812d1c8e05740b48d750516520437d882d09161ffc7369671015d05a602981d30213062c084415d80a6388414c815b831605a20abc05500a638844db815b02ba08840ab8e068443014c71082210322062c0b48e42848b122c2478e6d0ae639ea110cd750072015c73782210f7e12440ae805500a626dc72482451c42053402c95de8443014c1108e2082bb0ccc0ae8227a5f6391a110c185037f20647184169834a38c20aec053067a0ce47038e6303260634084415b80a6388402b8e6f0b1e3a020abd475080104562c2858d2c3e39ea06ac3410231005e06a9025022a321487580d5204a04547b290ed038e396407284951da6005c0ab855f2eba439a0abc0d5204a04547b290ed038e396424a8ed301f6005c0e490cb13ca42dcac682e3212a0dc40a687cd0576061c6e7811b1012204c40a883510f2100411085850b1e1874311866921b218448e484fd129101161c9804482a305a4b0b93f70206485490185990c7504f62b68742822b04f4769803b02be005c67b832500b239640ab88472c82551406580eb291a43846e790b702a604547ed929921d60e5c1c990b90f9a1ffc0a887f321ce09849dc411582be005c19288472a8a438472c80eb1b9e04543ff873a822b04f47698157002e5904a4690b702a6211c40695e1299a5c8483a85530666576c08a4157802e0c9472c815b2196057c94c815682b7057c029801702b6042c03b9545030e0624875815d234a06fa10dc2af013e1cda0dfd0c721d6005c67b81bf24ba48d4bf693d513f6625498c8570837f0da416289dd04de52a20aec327236a0fa463c850d0589056e8658157837e3f6a09ec017030a3f6c09e83251cb2064c863814721960f340ab8395064e425417382c9147d055e08193bc828f0e4c9fb413d827a42dc67b810302be051cabb93f72406064402283971b9e439c87590950f9a056c026815682a3033401c815082af))) (q (ReplayFast.packedGroup 6 0xbcc386851117ae0bea111c0bf1482559c02b8703082a487c396947919d25d7c13686e70f2a2f34604847909ee088c4e7830505de13cc2e68650844702d40c389f50ca2088c2e68c9a817f168c05f84111721168e05f84112fa6102a05fc0bf082a487c395972f082a487c395840b0d12614205fc517312a102c2d185d50c6602fc59a463396f6186444a45d58b46145cc4a840b0baa17e628a85f18c3222f22eac40b017e201a2d1d1e530850ac63419435166102fe8f284150dce1e5405c85770e4a1bfca7480bf173e0bf4acf82b11e91145e3ea8854882310445898411153a0c5c2d1840b0dde47942118b65168e189435285168823168c2058689082247945a044118816493c20592a90822102c2dfc689161910463a5876508161bbc3c783170aa26254312923d0d125294597440b882a102c3738ac48817102c5c491e510aa2d0c3b2841115c611345a28b630ad61114214858fa6862cca208c40b10aa2d0c208844d8c4a2d8a208c36b082a102c5c491e510aa2d0c3b2921f0e8a10443738b4516c62a6c29d844d166602e407a858f1622295418b8c1a889b14ec5bc8b890eca5f24301937114aa315ca15844d0ebd163e134941f056e096c10880310012067c2c781a08817102c5b7438f863e03fcb0b8c33071e0d8a2d5c3bb04162c7a2d3c7830c75147e616851e8b4b2b5c58288fd168d102e20585a38bca4ec2205c40b16c5128e20a85f88817168c3148b892f9a1d2c29d85fd0c32102c2518b1102ea504c46088a50aca479428d44a38b46102c20a80b916222e243a586292f9a17f429d861902ea504c41788c103a62294b8b81a288172e2431484150dce16940b9840b2a521ebc3ef87c7094516962d1862910aa1f7c208975b01ea2b8c3b5857f166633fc9a996b48b4747945a2459982be55122c7c1db025d0ac607482b08b1b05d418b83f70b4656222c5d42b0e42108c9f54445888a03d22c3c30b002d15ce48b89b08ae31b0435c80e917b9158618c83ce803f007c4a5447f803e11fa277c01f09dd153600f8b228a93007c568451f803e289a286c01f13fd037600f80dc85df007c1774509803e5a5a279c01f1a8d13b600f8c76896b007c69944a3803e30ba250c01f15f9124e00f9658888b007c2224475803e325a238c01f1925119600f8c908773007c64743b5803e219a1d3c01f074d0ec600f8be2861b007c42f42df803e321a146c01f18fd07f600f94a6810f007c4aa4073803e31ca038c01f18dd01be00f8c6a80db007c4804057803e318a02ac01f0969014e00f830c806f007c01b4051803e021a014c4b70d99009e37782de803f007c4b680510a12128c232805700a6169c3248442804b45d4a8b9162803f128c2848529003e11940378025004e1284097802914de0672014c4a30a1212841da8d31003e11d43db806f00da0154028805300e21934a7788552ed61c9439683c906220e8c21c899712d60a348a14027804e11d400f899d12d650cc4ba402788ca5c6200fc027094611d400f83cb133a263c36986ef08e2000c4a78aef1a2600a44ac896d0f0617141d840298ede189cabc401f804e11d43db806f00da015402880710fb226744cb898f0e8e1b4c3b286ef00060f244a7801f0622124c00b937f07721064173401f92c211949aa832712b20eb4028801f00a63f8c0dc8f76804f128c23280ab0052258401384a323ca1194055802903fa26fc20c8475132e253c49d97bd131d00a63ad802900e61034671814b0af1128e232850900de01440298495aa8a110a0fec47512b225840fe899688cb11d4232849512f6128c4ce84ed12d618242fe896712ea5c2cbf0965d0302253c1f9896d12c2108c67c44ed88ca12544bd84a3133a11d48e289750bfe259cb2383f3081a24644b044a38c02182c306897512d6542c4b3449588ca142424a899d09da128c8e2896a894712544ce84650a12183c25144ed92ea181c251449582e611d4284805700a60ed42d3896d131e12844a7849512ea17c425684a38a52259a24ac4750ede265c0b9805703022b544b0862703fa0c5c2798494894334c4a7943b58c8e0ed224fca89130218144a6449592b245f44a2446580a2014c1bf84750a1201bc03680570052014c03981851262077c2d3864d092a45dc31289bb0a524714232977f135d125602b80530c4e3eac8b0858d22e10ed605583b51a621eb2249c3fb127511d64d2967b15a90ed60378073076906fe36d81be88e31d443a9896b0006253a22ec2630de90ed6c4385d6876314fc1da40b7895a0ec2013d1e5004e00a40398413025a052c05b94b288b31d6c38889cc888348742a08711000a1752200d5090af6140c2d243cd833e5ff40d143bfaef244ea1d2c7d527190e56b638a21036206947f0438b8616331c00b4383800a0d3a1b8cf6121d2162c871434f8cc6438c872862f203d0b4629482d0868360ac5bc42fd89660bf219cc88f061d02fe05c80be85fb1ba43664227a84e089c02e42c980062c12162ca9115b20eb45ab42ad848e0a665c5828bb04a2e3a141c5f3125109be37b978284c305ac1df4247a952091c6539683276647148d184a50a9a11a2123c22707ee471458284bd24922c4c2e8984d1619090621d8799096e1ba436392ae844f09045478a9f122e2a2c11396851536078454994a9048e4694a528a910cc2) (q (ReplayFast.packedGroup 6 0x12489a80631dd201dc0278049226a002c7c380631dd203ec24e94de80ef0124005882a8093012402f862900163e1c0318ee9029200ec0258649225e44ec89c9769037a07247f2911b2b1a061c2a382e31bba005c84e80d9099e090c414405fa276002c7c3805f2c4e002cbb440638092018c0058f87037a44ea035d13b0c5644e2031c1851fc9017e0d8903e809340fc89d87bf0017017cb0b800b077e44ec005903f00c601240d58fe500d6017c03b8657167e47140859835028a51045df407780d6002c329806b0092018c0058b3f0af625940d14063801640fc89d87bb312a002c32a8063226a058c2a9805f269101ae02f800b207e44ec0d595ef1fc9018e00585b10ca6625202fc00b207e44ec3dd989500be002c32a405f8016194c005913b1a3217140a8805f02165744bbc84f905b64924448983280bf002c0ce404f8abe44e2024c00b0c5e40fa005c00b030a3f94024913500be44bc24c913b0c62064489c8ddd099e036496a962a8017012402f864f009244d4774815500be44bc24c913b0c62013c2c2800b11664b4c0318fe5030e24846ee8e63217244e2031c17300c5017e02f859880c73ba47f29135227644e4315806a80bf013c024913502be44e402f8fe5030a4da477481870abe37740318529164e134489284a52ac1018e294840080bf013c0b985fb227244ec2f08629009244d40358ee900be018c59e8103227617840af8d190322377490180770ade44942688b2a80ef44ec0a380de80c744e402491351a32154c2ae9125094a4e3c3ed405fa276012489a804f0c5244e40358ee902e617ec2f08d190a62017c59e855d0fb64494223846880bf131489d8049226a013c314913900d63ba42f085850aa6184446588cd116a200402f962b0322377202fc06300be16f2035c1730bf6178408b855f1f022cf4409840110f2034a027c049226a44ec03b8fe52aee585c019810f1dd2013c314806b227217d42af8f810bc2204c59e88790e52034e2628a2a80d7013c024864e809f01dc7f2913b03820c947314049809244e489d804f00ee3f942f08649225e18a40af8d1927ae55dcb0b80f9021a043c77485f500d6154c069912517d60e6406fc1c32235034eb0b8ee92276178426586110386232c88d880d291e046a035cb3d0ac6594c892404f80921924897862902be16142e5859d224e1234027806d002e037c03580eb18be4274385866b0a464e2423b404fa27601243148649225e16142ce912700d6013c88d81870fe5013e878859d224e01242e585c50b0a44e4324912f0c52057c68c81511dd2054c035818703fa013c7f2406ba2720e346ee404f847e01f468c81511dd200ec8d4838d224a377402780df01a6431cc798e62809f123402787e71142222426296392de9012649882570b3a449c897848d0092013c2cf858502be346496f808d27ee043407f8ee900760f6400b80df027644944e2889313f643c43f1815300d504ee25385da8093341c6ee87ff03421ffc774825702761674893859f02be44ec68c89211cc6072c88d833f07260e5c1ec90f1213a005c3e6815305860124244848b224a176e5f585da8fff44ec68c8045030a446c3f9c1c31fc9095e0af8257027d046e08d815321e1095e03b8fe52276043c3f980e51f8a095c8d18bbe8fe7070473147e384a643c23edd61727ee169c90a47bf83623e1a317d1390c5e44ea3ddc62f22710d5e1ab94cc8f5f1dec93744918922340a200c53f08011ea69fb81a28e77158c2f08b3c8e732d3c3138b748e6f000c54647318f5a1b9c50841ad9b2e35d40d68db28df7108c3dd46f58fee241c67f46c78fba0e2a352c6050f511a5e25784b10fc519ee311986a8cd317f447c42ebad1a08b495c82ea88b302ac22c466388a24652330c451158d18ce18580170bab25dc50445178966309a289c74b0e9a1d245544501af96108c28944158c46314a205c4150a2e1404205861d160d102e28b96eb0a02102c2628b1116262c1c5678515003616dc09b91671f4e33d40a145178a0246945848517162204545888b13160a168e28a88bc8a2f1864584450188162c2a20ac40b0fc21052205c4150faa102cb7585010ef22c3c58986831621140620a87d50e022c1458981f1162259a4307891b0a022a2c07f85170b4331645894517959e1e5c00d8b0711623e92280cacf16261a0c58785a1109513de2d98b04894717fc3018b3e882b4e343af440b962a13141828b07238a102c208c7530e8e2a740018b8888174c7c58443d7ac2e4f5c0a281430af600cc0418466860b14fc2e2877b080216a4b7593f685f715042e2840127ee0f5a112c0ff27cd08161128204856f108c58940f784d65b4a05ac6e729e602d205fc385163d02d68f280bf01ea02d428b989501ee33a4218822324764824b7e4223a9f65174a8892a30bb6172205ac0b501ef003c20540b5817e088c20a921f0e5a511c3928ce9056e02c405a826d148203dc91d9209068503dea2e89f5244a03dc94595950746323409f42b7844602fc1368a4123ca10543738795139e0adca7d945d04b604bc02880f10345088ec4f840b017e128c67491e5082a088c07a85592ace5ab452080570e06487c396872504da0bec05a89f52476482417585010cf6003a17dc40b0dde33a420c975f10fe48ac49588e90daa1054bec8795139e) (ReplayFast.packedGroup 6 0x194211ac3bd0f2e1f1c217817d07ce0f74041839d08620c2c0c081730f8a1f5459e83cd181e14dc26895b726b60b6c126807f046a2c9c62e848d262d134618580e3099317545a243cd8faa0f321dec7970f8e10bc0be83e707ba020c1ce818108621f542a983bd079b1324adb82db079a19421cec39d2ba214ac32844c987820dfc24f96ca877b154c2188083061605e41f283dd030210bc3ea8c19077a09341bf80e3262e18144cc424dab6e0b6c0d19741049a275c27a43bd8aa61f541de935b05b601fc03d86510bae124ea1a875e810705e41f283dd030210c421787c70faa307c04184a118320ef4adb8f55009d1236095952d0e8e2f2a041c7c508321f543cb80832ba204f40d195b70911020e3ea865105b6122428883c10faa04c492c839d27ee4a6420080a501065584245c3bf0782060c2458b4915123b52245c9172652247448d889710b251545b28adb18ca2a4a244c3c106fe5b2c4a684839512181c4ea4401a7ee100223cd6c91fbd11de7ef981b2229100620083d68613103c1844469adda58da212c42b0849113e51c8a5a86c75f342fe874b0eca185c035853b18860c4c9c183a906c6228cb8b444d8e9a1d943c786170a7633244d4871d0e3e1a8a225c84111be196c13283f5232a4c1c4e5870709922432224c6bd2ff5111e160891487d3186c2db91ba87b3468450843c7a71602e400a41498cb211da01dc14900750ef60c1837e872f083c63d41f5864203fc1b0875d03e902fe3cd85a706420fbc90280bf03eb07d40be807086b3061461a825d06c50d3612f88f086773bdc1b1432f87760ef4028403b809600ec98e43078a76185c2fe938311461d2cbe68079188601ac2b38253062e0c74a9343038a7e3092173c76d17850b4e3b48d49274500fe29482d32df612cc01f96ec849b14a416996fb096611e4b2796e88423246c494938483f7565c3b041ef86525eca0d0cbbd1721052e0a5846881d71acc31b40b385ce2e5c17440a3b03a45dc463915480b7016c74594f703d254a413683ef065e013c058803724ce02d419393bd0e5a1cd40c887412d7a02cc3e580a312624bfc24980eb060e1412075c11f2ea60f12051c7410e6a16a49368bd7014502ce02d804f016a1f643f0926b0c9a56dc0f7405b809e03ac0f4952904da0fbc19780b10556068402d80b31262141a0d0c0c90247015c61340b3809e03ac0f4966d04da0fbcb5e83270f36064405a9267049a0cbc02d8c410166048c0ef82ab277a49b43278c0303f6127c0d08b3d1daa311425284f2834308440d08623014508463028cde8247074c0b681db24da2e54c4a9117151226044a68619253a048a059c0b50166076c3f040b384da07a41f7832f00b659b4a94804f016200dc933873503221d0407581df0c9649b434c844f0d7e0d3202dc1e904da0fbc0279529065e02c401b80b501661e6c224805b04221f1c3ec424d82d632aa108c04f04da07a41f7879b2a520cbc05880370892016c27d872d2cda064418382112c82193c08f84830ebd07a60c3804e816702cc0274123a26e019c54e40b3830e51ea051c18322ed019e784833b2229013e22380a304da013c39a83ef00ce07a4614824d02461f6400b80b3030a1f641e59069049e627c83486250302611a127cb8d2e1a1132059c7d90016093c19983cb04fa036c181826d0e6a0fa420c8763016648b4c4f40b3924e1fa40598b7d165e2dec3a398092e522d7a059c3330d1226544c8868b016507a6033804f0e661e6c0f4906b0ebd07a60518067185209b4027873507de111c09193f70fb2061464540d1872e27bc5d34089ae1a2f22033c067088e09b409187d9002e002c05182af2412013c39a83ef013e02240c0875f27ea49645eb8f0d1f5e446406890aa81131e043af4067888e09b409187d9002e028c1579209009e1cd41f7824d013e06143af93f50f0209f40c0944717ae0aec8bb906922320224033404f813e0abc3cd875f0cea19cc90481e901fe59b46078c0d0896013a09ed6a50aea04f21a6d20907b1028e223826d02461f64157835907de0fa466a824d0146027c3cd83c709124f140b588910792563407f8209069a30340be80370896143a244c07703450f1e1c49655278a0f1c3298cf508ef235cc4a4447888e1de43af4447855e027cbac926b2a9e0f6633a875e80234d6c16d807f00210efe59389d51da90e7601187a886bf0d7c1b3831f2ca90e4e1c9977e873355643f643978c4e2ca21c9c55f1de90e363eb800a864b1014190979b0cee59549e2865085f33c047688edd1b0a3c146a58499049e00e445040a9b09602a414942d9923e18543b485b707390b3e94b92ad28310b0e13283f90c3205d48e683b307aa231438a891f100509ae0ba861928ca095e8e6891524c20eca123cb6d124e466c11588c50b15090e17b82f9250d02b618580ac8333585ca268198840b105ca54800a83fb0b3c18541cb95b604dc5a641c3808610d20dfcc2d006d06c607f8c010da106865948603176d059e3c9881682bf1e4c44c415b8d8a2d520aac603037d054e65a829882a3106c0ad414782620b620a2c36b0afd04ee3ce824682471e6c4e7411b8db6134a087c6c90ae1040e135820481f701fc59640df8a262ab2069ca41024501de0b3873e80d71e442a8404f82fa00da024c6493071002e024913500d6))))) (q (q (q (ReplayFast.packedGroup 6 0x20e30297e7122a1a0c061887080d32934524817530ba00fc52340518da65bacbc485fb2492011c156841902e612ac48b857326ee245438f831702be28ca015c5a11621008e37480b9076a03dc284401f807e2c9a002d7610046001403482c7003e00ac2bf800502e601a401187d52562582c5cf894d00361944ba0852f049a2604a84818d24d609e4244402b800a01a4011801f07521f54b05805100564d6c16d86512f3604e2028d60b256205ccb7d946927360c2c0718051012101a60028069000a27049388023000a1e5c36087d30e4a0234328810f0365008e002864d004605e40ee81892b2249ac13c84ee8047023c04d401f800a008c9f7801f0046020c070c405030a08d2041c0e70047007c011943f03125a62011c01f000a020c9de9477004604343bd985507e1020e00f83c1000a192c326808324e249d404780e10d821f0c1f887410b52463c0f440e1a4ea49c43e997870ef609b40f4409b8dfe1fbc285408fa4e2039406486ff01365e1a041c083146e5632041c179031256442774051a62e056c4cc881d0cf1007e0288005003e020cb658069ac165d8492c4051803e00140d9401f803e0014028943f00d21944b0593d7058d01a608789c080a30014b058083003e0014028806901324b1c06482db256201f4328823b00362b8c047813701c23dd43118b6081c304dc10c8f750c46299a047ca6104322fa2028d76113f9007eb2792712dd6496400282730e024b1c93594110ec65bac938964f0106007c028808f0ca213f4070810b17622ecc3418bb48217051c7b88f750b123db2070c18d2a11023e93583f328221d8cb758005258e593c38087d50b62006c5c4808f0e9a2b8c3c58b8116aa0ebc48489070cba1e343f49573231605dc29e8b33142a30745b1408f95961d1c3c589090fd248645604051a58e1f542a9808f031a01442d8801b17122b8c5c08b8b16aa2a6c5e7878b0cba1e3429c8bf080a3194476a80e9094a01440c68cb6811f154c3cb8081023e5be43288ed509ba023cbb7818321ea44540e48f728107007cbb083c0803f0014041801f06420384bb08c4b2d8251a49ad40e18106007c19080050faa0384625810b26b2039e202969881c34e6cb6580e124ee4e6c18581c5262e0dfc2028999128e181409684d081c309cc38082ed2dd65c02041c005003e00ac9cd940d0d8209dcac387d30ef64964041812d06aa5b2c087889f26b5020ea588c6680570014a34401fa7de001621784310106007c00280e1080a00aa070c3c101c24fdc0cd95b701ce389c7f081b51f65039e0738e3703563972073c1a7038240ba070c3c10729001600f8083086210bc00284090057067c015819c800b0ea400f8083086210bc002840518ce067c015d3f72b6e110a002c01f010610c421787d50afe00ac323801b000a17ec24f80e727ee566c0cd95b70a0d00ae3ea842f15120ea400f808308621f1c20c87970ca21444b8c894d005604c49fb819b033a02941ed852b09be00bc20083e1091500ae18580e701c2181c2948678803f020c218842f0f8a1f1c3ea87970c52193432581db03ba007cadb865f2e32032435b86b9005e00b4015850526a24ef41e0825b0616080c4a6857f1512053416289d1090a260424f96ed025e58dcb48828701220bd43418a12829b10bc3cb84310cbe1ae49a8857f06160f04064802b277a1adc28286cf2b6e14f431182d5029a0fcc0c981691a3e0be414d809106e23f6486f8dcd0c0a0d5a14dc46f0e8e1da43d1891b115e165c09b8848829b10bc35c93510c4615fc218830b019200acadb82b307de04bc2088579146208fc98f895105aa3d8c86f90e51b9a053424c8039126d096e2188409009e1434a7d8339090d080e35b830b04064c5c048899908ee181c33c84f52dda28c43d78213047e056c31182d522223754885907b0b72126406c98da84073f2c85a81bd1ea5007e3268083086210bc3e387d5073a007c101801326a21b2c285401386160f0400993170cf211e4303860f1332584c264401f8c9a020c00f820394821024a9484ee803f0ea41ce864b003e096cbef84310616020c21787d5133225341de820284b7020c218842f28ee0efc2fd8998803f192c1ce81dd03b619340418431085e1f143ea83cd262e024433c8a1f0e8e12b43039329263e247448a815b112e498492d801f0afe096c9de93f7080200ac2ea963701766174473839903820a6a12dc53304b606f40e08e1c879b0ea41ce83cd077f10c418581dd03b6192c326842f0f8a4ef4a3b93f7080200ac92d8c67017658dc62e83be879b10c4185839d010610bc3ea82030906192c04184310616080c2ee839d0faa0ef62768182873b1f1cb5f4235864216420f4c30b002626640ad86231fc239740dc8f74810710c421787c702e606041ee83e5010619340c2864b2b1a008c2c881e9046a15fc4a696bf04b71f54544824d13021ebc20882870de22754303931f1636098c505424d8faa2a24c2e89d4846b1f54b5f83c1046a060c2bd85030a0d08d672d9115038e3dca0f4c3dd010610c4ac681dd030e19343e381e9061e096cb78850a81071e5c3e2842f08620f741f28235049a1f1c0be83e701060e7418581810faa0dfc0718999077a4c5c3038678877b10c43cb87c7085e0f743e283e5046a5afc126c1792b6e0b6c0d18325027a) (q (ReplayFast.packedGroup 6 0x376c57a8577142a1b3c5bc88f31666093c32d86f7135a12b4bec8b62829b0014c4f814d0926057c0b48b8916aa05dc07f84071a2a339c2bb8419166605cc5aa97d916c62f2425688bf28ad05de1e58a9b049e10a4a188137191224a20b4c1770782057c249814d000a627c0ce892903362dec0848a9716a205a43c786210a7a34245f3419d800a627c0af8aa3085248b20cdc17702be124c0a68005313e2a8cbec89270f1e1a2454e8b5716ca14f4624417789260534002989f01fe101c68a857702e605dc3448b3516ae00f4bec8b6482ef05cc5a88b2f007a05a6bec8b5e82bf2b8c4248ae482a72d8c127858e829b0014c4f814d16262b945bd8b89083a4dec32d86ef1256249c8cd815302be02d450b415f8a6e243469384ab0bce05cc4da4153800a627c0a68b1317122b949bd892916f6196c18c878f1546218496b8a9d0eaa000c2d2414d800a0534344851c829b2c3447e8ade828f08cc5c1413b8fb200143f0413183de2f4c1db8275006d04ae0dd83d482271da429e97030cf5043622884c2821757bc32940e78e02502c4d540c5818a1aec83440c5839206dc79d409d8f4a1e9c38987150d4217bc1ea408f82b6005a041c78308e500feb0b947724b208dc1eb402b881628fa002c0050056610a00fc3232cea08241b0825918f5001601f87d5000a60941d74005807e007c002884915c501a6930853d0cf61aac3fb4005807e001404a841b063201a406280830f5e04c4047809d0b5d020e5a681750105031601f8005003e025403483190836584ca8582fb02e6020a04ec069013a00fc3ea8005003e025418c841b0e8e05d404193770f5e17140f093f701fe4f2a04ec6d300a101a6002803f012a106c3b587470f1a04dc047809d2a1616bc18c841b00d1027601f8005012a106c09b808f013a1cdc599409d807e106c09b808f0e8e2ae48e285ae812b16fc588408f9632215c63240698a7a24440344083807e1d1c00287d516aa1b4c047937680d319ec29e96f6807f00ac5a3800516261f545c7801f15ca47145b2841b02ea00fca528b7b30d2285a01fc7d5171e0014589802b168e47145b28175003e2cd401f862316ae582c1828434807f2d949e48b7a8057007c00287d50aa607c43a8803f00562b9458994b70836285c04194a51206222c8d297190c1e24d492c95848057007c00286ff007e154c2c087d503e200ac4818925115a01a449f888a80d3154c99b846f26c61a0c49a9401013900ae8d2802a807f001400f87d50aa607c42c08751007e582c8d28419086a240c302853b2fce245493091bf00d2020c205888b28020ad2041c005003e1f542a981f10c0a14ec3a885812fce245493091bf00d201e40ba976311fe222ca528a0280d32b94589831902ea315201fc005003e1f542a981f10b021b4c3a889350c46240c9589719083210d40b9802b15ca2c4ca5b8319142e4ddc186813a8057468c3a097190226007c9589259000a1f5421a84bd0982154c2c0801b126a07c437f85b50056026401b803f0ca214140c281892b3e1ad42c8813a807f154c27e820d056900ae3f8864d1735007e3ea801f05160eba00fc77d30de0254015801f000a00fc5838b5714962cec3a3808301ce2d3201fc01f012a006c015877d000a1f5406280e700d22e7c01f8419030645c4085810d168e2cf44bf8b26821b1d442da8b650e2e2cd2085cb130b6a2c12034c069147d039e8d18741003e025400d86ff01ce14b439587970efa5c6416d87c1262a044c0bf8480818b007c04a801b00561df43cb8623018a2cf437f97192346039c089872b0e8214b416d817f0f82120498a40c58c4600ac0628b65007e2cacc268b5e818b00ac0628a57007e291cc268a50818b0254260801f003600ac3be80050f2e1bfc5cf9719234600fc20c81730e561d04073864d0a5a14bc16d87c1262a031419c8b0313265e4c5468a07065e0b7c1048be4818b183c062837e81cf5c64328958d138503963788bc4812b00ac00f8b8916aa2d1401f8b33309a2de2015c01f0efa00140158b89075e2c445aa87470ed20254071d86f14a9025604a8b63263e2ccc0ba841f040e0c5c54d8bef0a8a008c50a83f911fe4a6c0bb40958efa1e5c2a0950b2dd618ec5998a5515361b7cbd0402ba38a00ac00280e31626104404a40e3800a00ac3a385bf012b007c01587d5000a5bac04a86d32f42026c0728915237e038ca1e40e5813600143ea89b101c7000c0f04095812a292c526931f148d026e0018a92811f000c2e8402b8faa0a6200fc0050faa1e5cb75802b003e2774047809b171e1a0ca1a8b848137026c52b8a33062e1f941fb8915237e1a0c52992c708320f440b981750bf6293204dc6d3083e264c54e8747044e1c8454b809b151a469454981750255026e20f950b152605d4c348a34811f1e5c00f89dd000a00acb7583af14aa2a6cbd080518db22de200fc7d5000a00acb75801f075e29545a2841f00a22d8cc22817530ba2414bdd8b33153628545f7854b004501462fd965d008e05cc59983531535007e01596eb003e2e3c52c8b490e9601440a98b6680a3107c5a48717007e2cda00fc01f0ea231b200fc02b00a2007c0ba98468047103c2d590fb0045007eb7580691326023c5478b3d17de14dc095801e811f5bac03486f104ce023c5b28605163600fc59a408fa49e) (ReplayFast.packedGroup 6 0x1ec218816282ab01ec013827f022e01ec01397ed016a32d40aa8171014a065c50a8a9b16f22d8c5a281f91151065e01380ab24ba065432c417180f6009c0aa8dbd0a06583c3af41559666045e03d83a5001d037e3be8af080f7009c03d80df0f6501eec4f807b07e610340aa40df8d6e1acc0b8811701be009c3d88725032e36f423486730ebd065e03d989f032e18940ee8171098a02d408b80df004e02ec017846b02a5065e06f80270ca905c6013989f00f6156491a976d07e6055648c80950355054e8bb916f0996455208bc0df004e02ac32740dfb13e01ec2ee80df0eb6045cc2183cb004e058cbb6841902aa1d940a98c61100d05565c48c611669045e05a989f022e2c4422a811782aa045c0b8807b004e1bbc31289190a024aa47264155822e2e2406f875b02e201ec3b28b450a762de454d85e30a52146a08bd097142d037e0aa80df004e4b940db9765004e1ec40b887ad0dce4b9403d818d242a045c1f98193032e06cc2ac860305ae3eb40d28ff883672c9c5478b05168a2d040d98a0882ab009c99d40df836e610c0e085b102e206dc06f80270f624b94288807b0f2214ec206989f0ab212b430181551ab62a5c5bd873116f22c343b286ef062e59aa0e0c02725ca06dcbb28027308606ee1c9977f0d0e453a0dbc02725ca02ac0db89bd0af906de05580270f62064c32941b3862e1d5c0fc844b10a501ee03d819db01e2d920b1c0272fad01ee03d802726720624489407b833a06dc05a81b3004e5fb416f86530376020403d85cd02c605bc10a835b0c4e313c645968d058906ee0138459234a0a820dbc0272672063448941b3804e5fb454b8a9b004e5fb40d3c689153900a63ca86e500510676b8c8027122605cc0ce80b5004e5fb4bec845916960fcc5bf8aa1162e286c18b866f04ca5f0a0cecb7f004e5fb422c8b4b033a2a743448acc833b5f6405a802716722c5c50d86e52cba12dc18b826507ea2e445ad8ac30a721da40b985f32cad05c601397ec82bf0c2c4cc8016829b0d3463d410d8efe303c22981f481835ffcab2822f191900f63a4874d1581009e0a6815f004e030405a803d021a33ec3448b0d152e614cbde410d816a5d7c4798cfb0eca4f8449588450856067201ec15f007a009c0b880b50182053454e8b65142e2dec0d38b132ebe295c215862518c24e5459a892b021a33ca0d3cb65034e2a720d5c40d162505de42083f314ae269c5bd40c1800a627a01ec15f000a62840bb9843029a308c0af803d302e2d5a01ec15f02e2611c0a68177018205cc0af86ef308646b401388651256237c01e81b303562cd450b8cf3036b198c5bd41b3afe22a320d5c15f029a05dc0608173007a610c3ad8689081a15dc59740c1b0861d6c19380c082ef06d4002815f004e05c405a98a102ee2a745b28a17034f0fd448c417782be001401380b5034e628437786cf0f2606ac0b88177151a2a5c4fb8a930846196c13284ad07860d720bbc00502be009c0d387ab314205dc3ad81b30d1220f20d9d7bd0d12614a0d3c00502be009c0bb9183034e001405a8a1b04ca009c550831717221d340b88b6907e61d6c0558793029a1e54a0c886910da23140898b5b0f06626429f936d032606342b79489249a48045b584fd0365069e8c183f3016a05c401381a702bd05de05a8176835706ac0dac45502bd06ae002815f016a05c401381772c8e0fcc39381a7884624645498b652f7a28320cfc75b139a46040c6964682ef2d2c5a38a8f14122d64bde417182ee05c42ac4199a72a5f4415b4177a34a131416f97d9029a00148d1817708760e7c118875e82ef468c39984bd029a0ca405a8027074e1c0c116968d04e21eacabf82eb042a0e8ca72808111a206620b8d1c502e1009e3938027033e104c0af817701fe05343ca85770d122c345a88b2f0b4e27748d2853716825f14c23419f804e05dc07f815f029a1e545898b57056e27748d28b4716ca246463083f30aee2cd20bbc15f0dde02d407f814d0f2a101c68a8ce71bb62bd42bb817308321acc36788b702ee2d5c50b8b3516f627748d282630cb62d1c6058b6482ef0d74495868916a228443c182cb0ebd009e0af86ef029a02d407f876f0c4e1ee4495884502ee101c68a8ce71bb62bd42bb817308321acc36788b7004e1a24508819d91ee085c1a1875e804f1dbc37786270f7224ac4228a17166a0244131803d004e0b345b28511017a270a0bbc177033703fc20985770ab105de3b7815f0dde189c3dc892b11d224a40a6819b162605dc164419b82be066c00198408337108c3b7815f0dde189c3dc892b11d2237c494814d18c205dc5b294f30d722deca0781f70ebe534416f41778a72237445783330d1216d4b5393632faa4adc237869104a61b541b5897d0ebe577c8be80e5116d05a63448b4082bf0534002879517122e340af8b11016a05a418f94f32e161acc599842302ee2d54313945712521d7c3c084cd26e604b45a241778b4e27740238537168a5f145b14169816a28540af8b11000a2e3454d83f502d224645b1416995362e243a680b5142a057c58883f5062e00145c68765084660120afc15f153600145c68b890eca05341b580b5081a5f6450a8c5716c62de49f086f704c6196c36e892b11be1ac48ca8b3308a233ca0afc14d079600145c6878f17121d9407f80b5080e))) (q (ReplayFast.packedGroup 6 0x9c0148b71006a2e4430f80092c8202d450b83330fbe2dec10a9580806b009c004803527aa00a45a380552c8202d450b8b710ebe1de491c806b16ca5f642608b1307ea5c640c4818502961ad2035c6190bfa10848748b132822024201ac029171200d45c1867d16f500d60138029001201ac5c88b8908822d9408a8b570c462adc3ad8055066627ec0e98b71016a1e543bc8c3110722cd4b2381ab032606240ba8415006a355a035c0270f6e01ac3b38b1307e6062448c961316c9019e3ef9176801300248d2802700522dc40048067012a02d450b97d916260fd407780e3168e16b430485c10b862cd43d5818f233d03be0148027016a285c00497d916260fd4132831716e2019c04a817307aa21ac46f81b4812b562cb098b350c122d1a033c02700522dc400480670129038e3ad871125d902060138080812b009c8d291c5010316b42dd917080cf18748d28b568013009c05a8029142e2dc41998b650c320024071809501de2c4c0808b7b03f244dc8468213042a55fca9480812df2019a080c02716e202d43b3925d24d60c2c0488383171103be04a802700522dc430c80b5142e0fd489b4095804e00a45b88619016a285c1f981ab062e09940ba842128322d1c434886d0eb623142f585370e2602545bd40e3804e02d40148a1716e217fc2fe8639166a2d1cb2383f303560c5c48c826528322e444358869115e2e2408a8b5718722b94b7581768013009c0148b7116ca186405a8a170666038c2ff85fd166a2d1cb2381ab081a05d47df800916f6084c80440e3804e00a45b8861920c902ae39c861d0c3e2d6a04ac1f9119e21442ad40698f0611ea02ac0272d3500f601398948053009cc4a802908c20252014c095302e01542dd80290e9a1da430e878b1212241c487919b115601a4bec803d160a02d418b8a0901c60fd4132859307aa14dc055403d807a025402a87690b7600a43a6878b120e22ac4878909233601a4bec861d003614e42e980ef016a1d340138a050f260c5c6a686f481df025434480e3161901a63b480690339038e18b83f504ca04acaa840698c3a13fcc21405581c61da401480950e9a16dc3c5890700aa591c01e801b033e10340ce85bf0f2201a2071d8170129015604a98170052025401e801b0e9a0ccc01385b70ed218743c5890f0fd60154322911103a633c4ace85350b91015628a8806805300a41d68849012900a605a8095007a006c01480e30dca0154953890b0b760674c3d863280ab0154014810080ab038c3728029007a1df405a83a9012a006c3a68795022215dc1f9840d01de150c0ce861900aa04a42be85370b7e0c5c0878701086604c2087c8b70f0a306a02ac01b0aee1df43ca8c33021e10cc02a410f87421d0493698df031a0b1a02ac77d0f2a30cc3728577081a1f1c610800f0dca1df401387952dfa0e4411887430a8a014c02a84b90d9a043c24a40ef833a1d343c885fd130e2cec5048b050ed203ba088c75b033a17f40b440e38052038c080c789012a00f400d8101169a18648b841018c3a45c2071c09501c6201a077c31704ca05d408840e3805217fc0ce4029805247142dd4029807a025401485e501c602d48d185410efa006c0138795097a5bac11185f701de0d3c8728c310f0e563431682a881df175430486788053179400d819f0b764b942bb80b5004e1bfc014958b05be5bac42e81eb031206341a7815b0c3a422c19e8f0481c702d404a803d0036009c077819f0b7645cc8b896eb10ba038a077c01b004e47142dd91712dd6088c071c61d0d8a438a034c31700d1025604a803d0e9a02d450a80e316c61e440778b550ed214f40808b11062e05d413283f502230f542ca811310d10406206964723062de459986b90cb6543c9ae831515c503be5b180b5142a0ccc43780ef1622308c206832d078215fcb238b7904262ccc0fc85ff20f103be43783130a7e2d8c30c80b5142a1d6c1998795079605d413283f507aa21ac43688df118a424c59980ef18760cac02a8661295d03be43783c10afe04447f040e3a38a025601e8027012a2d145b180b52fb25f3450a858116220fd43be91a50b5a2d543b4861d0a72038c20f8d4d1099025601380952f9a2d1204ac0b5007a2d1450a842116221034b4c8333007a2d142fe80b5142a108458880950c3215fc88a4095881a009cace83c113f65d3cbaf842f04f203ba049d1c5129900f621b874d0eca187c04980b5007a0fcc04a83170aaa108c48c8a0d28ae1c8c493853723360f44055c1730be902560498094807b187c0138767015600f408091a5012a187c3b285550846282c50894570a720a0a055cb050aaa2822049c0932fb20672049c61f004e00f403dd84300d7009c944403d8eca1d3462197cd00d617f419a844d0d4e13c2013c02700f6010c08b8b89004e00f435992a72ed615aa01ec02702aa045c05a803d01561604206976d012633f2055c9f100f500f6013807b2fda045c0aa92790286005c05a8cb502e200f40b18581015627240fd403d878215fc687815f02b614f45c487692a860f0401e8ae30afe0c546858dd70fee28545bc884f0512271a0b8c0272fda0f040a18017022e02d4020817102b6065e2bf8f77026e2b8a0b8c07b022e058c4f885808287045c03d80272fda02d494691790616242c9998ae30afe050c9908f7682c7) (q (ReplayFast.packedGroup 6 0xab20edc00903c107160048a88838300241b441b780122ba20dac009175106ce00485d083570024a5441a58012087a0c1c00903050186004806080eb002403a41a180121f820cfc009098d06760048bf68337002498b418d80124c120bbc0090fb905c60048c0682d300245be416780122cda0b1c009133505560048ae682a3002452c414d801230420a5c009175d050e0048bfc8277002457f413180123052094c0091725046e0048b8a822b002420b411180122a7a087c0091759043600486ea820700245fc410180122eaa07ec00917a9039e58384f71615038e004813a81a700245b940cd80122d9a061c009171d02d63be80ad800a4882053c3290205025600292f881231afc359879703fa03c4073408b811603343fe80a680f361849b088ea80d707fc18b83f70a721d6404a8769012201ac03c40918d421ab441140798f1a136c1ea869b238d01ae03581732e3101ae03c80950ed207fc18b83f70f1a14e43ac80910d361a7496b891b0f4a1814035409180f202543b481ff062e0fdc29c953d1046245435691bf079e01aca19989e80f3025403c85b50ed20244c4a81ff0a72161400280ad001207fc2c287590a720244c4a80950ed216d403c80b507ee0c5c3c6869b25ae23ec48d89090f4a127cb5340b5800a0c5c1fb80ad0d3a10643e887cf0d7e2862056d38d104619746a8801b15f10256048989503fe14e404a8005271a02d43bb80ad1046197463a40b58a722bec32e8773104602b63698b88812b07fc18b83f70a721d6404a8b010ede2eec391409583fe344cc4f409183fe0fdc29c87590b0a18a42d9860b295a16b448d8091012a35240b340958b0a02543b1887f160202b420c8b9e815b0fdca56891b114a1d64305938108a224548df92610b660c5c1e797db0d5e280c3348af32d062bac7628ade812b0fdca56891b0c1616cc18b878d0a721d646a492d6812307fc30583f7295a246c29c878d0b0a18a42d685b305a5020600281812d7101ee0a682ae80e70024198406f801209245c940558012081201ec00903d900a60be9354804f00243ee80ac80230c2c07e40098012004405a8a148013002401380110201009e00880b500062824b858129004e625400880b501c617e450b40118052610c004803d010200440018a91022a0152008c011004e1e540888b8d16de2d8c5aa970b0ef614fc4ee8b33181e2b8c0a88b10807b00a401387b7007a01cc004807b168a1d6c3b3841300de2a2a03dc7b700f501ce3db8029004e2cfc04a802708261d9a037c06f0012108c48c824707e617fc2bb8a8c807b00a401e86ef0dae1e3c008802700e65c2c0018b3d164e12b4251851502ba225c47492c930260a040874073801204aa01ec029004e2cfc0018094805300f4b8580d3010200f4b858029152250d454c8683022100f601e812880df00440048a92807b01cc01e806f01c6009c0409895081a5d7c00480c301222a82061c42f2c16030a039c03d00de038c0139895195e009cc4a87b700121034baf842b03420d8c519403d807a0434039802700122a2c54e8765060d01ce086807300a9043601e8073004e043458b841306c62c4a086c03d00e6038c30c84e7171a22545bf4091816a009c3ef809106c60e2a039c0730079023e185808e80e701bc071808100e6030e5ab8b550d06030c2d1407381c601cc08686830cfe2de2086c65d0dc62e2458986ed04ca5bca039c06f01c601cca2c40d380122a72039c02701865f3495a85a316f101be0718553007a034c037810d18ea154c341858080df04c403980d3007a038c04081430ef601bc0fb811b16ee2dea0a1cb57027f0a745a9407381c600f4098813f313d01be07f84070642303c03781f500e5034e071803d026204fc0698553021a17e42b5410d95ca054458940d38aa6627c07f832123b2101c3bc8011021a01cc0698296821b339c203832101fe476437c80b5002205e41f3810d052d04fe013813f08260d8c5c4413f8a762afc462892d0c2e225492b8ade8263044401e80e30a2a00242f88a9c81c702045948b3505622cca040c027312a038c098801100122a4c30a8a8f0bfa1614040413181c604a4b8585850b7604c40cd8615256a2dec4698b7882632d1c5a288d3164d04a60088b630022611a071c009002216bc00480e302522a6c095d2a9153904a6b85800316662e345bc933511822e24457867f294261945c040e38eb60024071822b118a4cd42ac85772e160fcc20689191515038e00480e3025210ac51941298832000c67384e081c71edc3ad802701c6156499a88c527ce1dbc30a892d11de0442071c7b700121b94b85851701c5045e37f82fc8227187430c8bd88223002454d410fa92a2d02080c0b513ed0256013809481df109422740d581aa2b8a071c0ef00ab00245504011801212f401391a500aa47144d991a3098217dcc4a85ad0b761d04399854f016a5f6416f80e32e1600442e48cf5027e2e6c27e82db0dfa1d7a071c0270b7616b454881ff0c3a5bac42e954321c9015625e80e30bed0046209970b0dfe02d40138055186a06142c8878708a65bac00882f08123009c18580910fbe005a077c4231515038e8e28009004e089454e817b02fe5f640ff848103c62a6204acb7100522a52035c87b16d100d630081750c32088448a97e70e261c54a1085ea8013) (ReplayFast.packedGroup 6 0x1b41a2822f021d01b6594862700dd01a612e81dd062100b601c803104ba13cc25381dd278a192c32496eb0efa5b543e596af041e00b405d822a806300e432580310b8a172c034806d03ba0cbc04b809100aa5c8c19389eb04e6023204bc09500aa5c8c216808d80be066c1c5815f2eee0042034c0390b9601b42e2864b0c9246941e0803b012a10e407093a4807702440978cc506ee45142cd81eb0c0a2e8a018c03107820ccc9e2823f02da52142eb80390c92192c0348013064a000ca3b84391a761cd43998bff186a17d45888b6302ea00ec3118b5480773fc478f8e9d1b3a036424d803a8117079c13d8345023a1cec6944031802601a41c0808b070a106401c864b02da00c421686932daa0b7c00b818d011a0f2408f806300220e2c0cd815f0106550c20887690f7a14f47868d61211e0cdc9af408d80720774325836717fe08c2018c03903ba004c034838101160e24325864908760154b468bff065e0b7c15185cf094e03ec018408b8072192c10e96eb00aa0d9c5ff81dd046101a603480f104be0c42018cdbd006201fe44d8b2680d300e404880690c96192403f807d04b20eec00b80550f360c9c4f586b90d8209cc5ee8083145e0d1452a407f80720244034801302da0f241af864b0c92074c046807f0b9e129c0ca82a304625a34a7c82df0062022a046c4f3007101a60b696ab00d200e4048864b0c9205b40469147290a175c1bb91c51791023601c8091198a51a41e0408b868a028a034d6d5007202443258069002e451c041c38b0c4e056a034d6d500720244325842700d206240c3896280d3024465f93ef0781017e26480168073551c01c95ce80b30a54b394039834205b4951822510b6077cb209627019627ec07f801700b2020c15d94690892025c034805f01163314046913f1bbe3e3424d825100720a241bb8ae302660bfa045c9dd27a901a607f834b277201a4b60408382da4a8c0d0801713f603fc0ef82250b62074c11d977101161014207834b2d82092c0418226811705b4951962710b6017c04584bb046e03ba045c0171bbe399c1288289011508ee00193b8846f11c4ab142359666059c5008b3884630cbc1dd8309081e12a425382a3045508960b6822503bd089e0cd899903d2201430b860109c9089611282272d8108be1fc8a148457005c6de8678844f03c407f89e507020e241c295cf27aa58146078bfb06061af436498c0844b5674bae40b18162147a0b0c16104b24c2a111c25d0e7908861fc8524843f061431a421d885e0242062c0c50d0108661198ae2842f3eb48bb81bd1ff102fe001805480e309b43cd85a7017e0824038407580ea181c3068ab4842b2efc8bb421397a26182106d66930122cf2103d77d08a22872102c3750cd9080e38997e683fb000c07a41f983b62a4a0e1c091000a070a0f7cb19124e0fdca4c929b2331071e0fc88cf10a246544a9834904a6125c6fa41b9804a067e0719220832f12b42f6415781be055c2328b6482af055c54e80c301be102407182f324ce2cd40b289a1123a295c37886d305e6356c35882bd057e42a473f95b72412262a0b2c6072f1e2d920abc0df08060bcc071926700065ca40c1804f00b656dc180414184fa037a09fc61f234d04f60129410824b10c404840d3800a2382047c21d01a5010605680258ef61df40208005024a10c4012865327ae1954040cc4d054900960928431004a56343be877b28ee0104002808f0e661c9404080e1030a0f0409e801b0afa04fc0a09119038e397a0a0c1ef129a188c8bb413f87823ddc0f78fac827b0f040cb402580820204092877d0ef651dc2188041000a023c39a813f003604f40e586231ff600940dc8e8109fa193a09fcae3026e04f67d7862326aa057a097c0e127dd049604880418ef21b0c020877d0ef24d3a020c77d0ef601049eb80e302ae023a020c08f0efa1dec3998725024a1f1430e813702ae45d468280412ae216cc633857d130104960719610821b18042ec41078c02182c59e40df81c60042048c0052c21023e3bd8b570ef204fa031c0e3011d015e25686070fea25c2009c01300fe0594b3b403185a21c0c068836d1b79004e0c88193030a5d74018864b2d72006c00989d70c9213d40e9812d023e015c6de8b292442037c31180a280af54a4190966d28820e5a018c01313ae5d743258649030a04b427a8dbd16522c9c59c816728665c64595401383260614bae89d70c9213d4325816500c6080c018812f0aea15b4083814100ae518c009805b26aa024439a87ca8027192c00d92210e6a192c0c2924b28c651043cd813d07de1f2435c865f0afe004a02bc5cf024a015c08641418f360f043fc832707d5043632484f50c96005c6de867901a2516c1a2857f2231015e324830b2a521e6c27a83ed021a015c0fe412580b60bbc41f41078c9213d4325819f0c9213d4325801b1b7a329c0874031ac2e275c0188125020e047c2eb83c9040a081c00d938d02821602103c4f5033f078c6418dbd1ff6329c0cf420587de1b04365988480c75d7432580628407584c34282de83f7329c0b3406580ca05520fad78f03c107c630082c28337066c2c3403f85be539c10494f706ce2fb42fb4009801200fa009c009002507be004849e83db00241c640a38012028a0f5c00913bd07a600486c683c70024c6441e18012)))) (q (q (ReplayFast.packedGroup 6 0x46c02d943b004248bc3de87190089008602d805d00422464588402180b650ec010805d0c4a177408d83f316222ccc21f81ef045e2dbc0fc80b9004603fc18f812d278e068c2a280010af9016e010805d0c4a046c193805b124e48bc3f48b3316f24864c1583f316de111450a91a115365e6cbf494b323ee56441c495fd0ebd016e010805d0c4a5094949805a808b181ca2288c5259d00860228ae30852017431287b702360084034980d2862249c91787e900da051407190f708722a6c8d08b33088a2852036c02100d260341e0406995c60174312811b2862249c3f4834116dd008602e87b70bba046c010817700d20852010cae300ba189408d802116aa2ccc2ab870480432b8c036805d162200845aa406d888a2b8c3b8805d0c4a046ca1889270fd201b403e853d15361fa43c68c4907b101f608d8ab12342288a036c05d0c4a2b8ca1889270fd224a446e892b11be1dc421487b7023604b419093a5080a5e6c0b997e907524fb40fb806d0f3e2de433384510af616c43c58b8880db046c90c8b7880d318045b7405fa82a046a02ecb63238a011202dcb8104662952024c11b0db23012022c0331689010e412811a8067046c01980451622016c021804916c5010e02191a516a9016e0218b55006618648d28b62808b011452a804316aa00cc08d87512c9e2e34b918b630a760b9c5e18b810ee20862022c033008a2d8c30c811b124a249ca128b8d008601665aa805181c64be2022cbdf0087010c01985b30c3a046c5c6804516c624944568c3915c65d84588804982ea0144ba140458086046c0198b8d0b6618743058751008a1e9448e891b123e210445288af0fd64e04475863f08a22b8c28897611622012425b968309ea13ac50a80a50d9e0994149866516f1012601985b30236182c3a887a5123e1fac31f8511123622bc59986df097a0e6cc1e96eb083211bc52a91c30e360172022c033023616cc0228b331d8a2de2022c3f3023600cc30587512f1e2c441179683040e2de2021c0330b66187429c811b0c161d443db8bc10ede55ec9c3821123622d8c45785110b2606bca0286e10dbe28549d98234807f108c0f7403380862e34024876f0066046cbba8b628067010c019803f079602240228b8d02361d440c0978f08ca0fcc50a86e12cc22b8ca2d8a54807f2c440218b8d00921dbc3138423023600fc50a86130f7900fe0218b8d00921dbc313804514aa010c5c6842316de046c0f787bd1536249c3f49669007e2cca022c043171a2dbc2158045009209bc493919b00b2046cb8c94a502e623fc50a405980862e34024842b04de249c3f48b99023501260198b54808b010c5c680330112046c58883b908ca2a6cb2f8a1480872dbc02080050aa6010c2c0403f8762307201dc1750d4a0fdc18b86a10d3e0f5495696a0806700cc5c6811b234a2d8c302853b0c4a4e845c4403996de01045884033812a2dba018d45b107e066a017cd1102b20a9c11e9113008a4fda016c95f02ea25ca00ad259188e17d2009c0d71265000601c81dd0002017c016864b0c9205b400a828d04be172c2e784a700264a2c1af8209053e0b7c27a8dbd01a201fa00ac02f0072192c000800b002a017c016864902da00c40198cf1007500ce0f081e30496451c1bb8625019a31f45904031805e00e40ee80150002017c016864b0c9205b4019824b228e00fc62f967506ee00c416f8bc8807f451c04285cb007e0ddc5e4403380721924016955d02da00bc000805f0c96074c0188013007602142e784a7007e0d7c02c816100660ddc11c81c9068900ee13481dd09e6317c0598cd4806300e40ee864b0c9217142e591a5065e00ea017c031005a000401c801500be10ec01792af08720e241c3864b001619240b681fb03c6078402485c50b960dbc1e48dbd014e06440c380b080930e041c48c831aca054c2538beb271e279a018c02d000200e400a805f087600bc957864b0c9210e41c481dd02da074c07f83bb065e00fc2e585cf094e004c01882e5310a2f8404580339792028a018c1dd08e900be01c81dd04be568c23a4015800200b402d80f1051a33c4a42889d29f50006016816d0002103c9454001805a05b4034802d081e096412e807d00be00e43258649005a01b42048195078e000435c86c904d22f74125843b06ee44fc8a28ddf03ca133c52e4001805a097401c864b00be09641e08409032a005405382df032619241e3818900da01f404280310002600c125843b03ca0802000c64b0c9218a4000843b009200bc019846308fe47246de8b0301a20d147fd81751741012606381bf0091000617480c9049600bc89f91451dde377c2338001227901b603e808500da00b2018c02d0062021403e8259081e0f043c0867500db1acc3608195010d01a620783c880bf017c01c8091012a004c3cb802d0c9601a412f825d1d161f2c39287350e660d9c3fc40698072192c27980432909017e016840f0072192c02183c0806300e401684f3081e33c2016c03104ba00e4325816d04460f249e2835109e6172c2e784a7005a01a444896d5002e017c041889a80d300e4325803104ba05b41e48351044600b400584f3094e173c2e593c50c9201cc034806d030e226c04b808d1abe0e3c10b40979d3e31c40de838f1d2902362b18d2f1fd60e3c0de8aaa80db129c1518dbd1606) (q (ReplayFast.packedGroup 6 0xc9c0148a410902003a017c031005e119402680f500a6050c0a5813b0c4a1dc423281430dde06e40c6923d0f7203f4494814d00c2250429e956d16ad014e3448015006200bc02680f500ba014c080405d8d12119408140538d221a243b2874d0dde18a413e86252fa248f4494885110b223743c58adf062a10a4a21837906f631942de81351172537c41883df068d00be0178031837204a2017c0f502ce102407a846500a600bc3448170805f102407a846500a600bcb31918f033a05cc0db8927248201743448102805f102407a846500a61a2401785ff020500be377840901ea013423280530eca1064915892b11d2604c44b85150d2206e43ef81ed09aa00bc0358031019a05cc05b406b8dde1d94915892911ba2164348874d079609f41ff88750372511c0a8816302aa0c4c1bd8242805f1064377840904fa0aec4488015078204fc0eb802f02c62362029c1b90262050c0a58b710dde12b42ff86d50a2a4d9c0ae8b57112e23a49649813014a0bcc0ab809f00d6086c03082e327e901360888a9d00a61194026804280a72a740dc80f50812014cbc78075127224548c2835d1541014e0dc840900a501360dc8409009a014e20c9663154210a4543404d8e9e06e4026820d122a46141ae989e809b06e40268abb263e1a0c559956d159101361ae89270fd2602454940438d1203d45974007800e05ac0798019110e14b462f80430686003a021c0e300865f7c4d984388087001c0b58887096a14a400c80e307820134021873524420b82026c0030306085a025c40f00f5001e0258007009a33d4adf804b312a038c2e0404d8096001cc4a80e30a4e4d5c2e040078096006407182b9054a020427e80e9000e14fcaf694bf0e5e000c3fc400780060f046788007085a10cc29a821f017e138c609404b81c6194c0b7852900960a848d2818308bd012e00c80e30ca605bc25a825d047e1534297852d18be0ea4bf780030782313c1a191c50aa6012c00b86530b62034c2948419085a1c0cb4680bf30060a9422f84fd013203b4c19805301f20414b45874500fa063c026807f036a320c068860716d101fe834916309223c3203ec00b03c61bbc6418aa704aa2e0a026c0d701b636ca025c04d00963d42035d41f055e482407540698c32095c419406585ea281202fcb0b160a2804583403181c600c2020c76f0c421d4c2c14015802a024c01dc03b00ca025403f82c5012210640e2874f00820f8c16082dd0031006e00c801b00bd01964f0803b0f2e00540e291c5129a1864300806513aa01ac60981b9038a01f41f1806903e2285a035c015238a25340e2828700d601f4bd583e280d706e401d4065807600548e2894d095a06e40e286010e9e01f499383e28077019401d801880cb627c00a8625012500eec4f81c50e9e00ec042894d0e1e01f44ea80f500ca069c084403b9452160a012c6df0f41005601d8015004a469404182c5024a01aa012c025083226040e289e1010e07fc0f0806b13b252b41628915237e60549a3403b929a021c4c081c503fe00ec4ec408783720052012c015012200941b29770804b0054162802500d726040e281ff00d62762042c3f303e9005600a989f130207144a68aa32ee9020e0248015a34a0b14c4f80150c4e0a1c21e842501c6451a00ac703238a26048d282c50f32005431380e31f5e020c09b8c1315be22148aa845713a9020ebef805480ff01f40e282c500fe2a7454387470106275404289e10c0242ec45687e901ea4fec4fb408580fa01040e282c500fe2a1c09b8623153a1d1c04187690a7a627c5e1943113c224a4457859708de28944ea4083a63e071203fc07d038a1d4c03280f5263e2752032c1c507f6285c1d6806480fb07140ed83f713b101c63008b6c80db12cc2948a252dda56dc2ef4025804a2e7a011c175004501a6300826a80c707840fc405f800a61f202ec5ff032d016e201807080b31bfc28540498082070a022c6d501c9010e0c4835880731e5c08b4033800a49e2011d1cd07a61a848e74021af1e090200cc033168a010c58880190072101402c40198086008408d8b8d15362c4402087532ec201145b7891d1236247c3f580490812285402f8019027a295200cc84115c60c5408d805d0c021d4c011898d007200cc131829100b62de446d8c3f260e071c1288497075600645ed405b8236017401c822908ba15a45aa404980720162022c03900ba046c3d287a30c020122021c043008a01740ba80390042046c5c680231536024404a8753062e10645aa93770d3e1632022c04300ba05d401c802102362e340028091001610642078a1530d22de2021c021008a2a6c0218b8c808b00e402e811b062e0114350869f0092180416740458236017401c953d122a49848df83b316dd010e01c804500b2103c3cb89dd0efa017408d80e308221f3c48580430832111c031405981c6002a022c05d079600e408d8ae301aa0c6468b8b6e80730174019811b07e600e41e5817507ee2d1411781db004603fc0968b7927922ccc37480b901ee068c0e994a516de180402d88d50c82190c2d885110972152201cc021171a017408d80450c0200e2022c04516220104bb08b6f00b2016c4568ae300ba42ec5c4405b82361fa49ce8b78808b00845c6402380ba188c30c8021171a2dbc04a8b54804300cc5a2805d0c4a) (ReplayFast.packedGroup 6 0x2d2c524803714110056c4a8009801a000c0ba83cb000a016ca528009002a01cc037860508f90056002800d0006016c36980090a5252940ba84c51232267c4d18a1b16960994a4587511372414c60b8c371246247426d86a7095e12c4338841f11c6210438d831b063a28949ff804d003a11bc3368b86801b05d41e5800500b6007c00a800d0ea60c5c00d94a5001224641108a1a8037016c1e5801f002a003400284b300b6005418b875302ea0f2c0028919006208845ba8037141d00360068a94802b186402b400d800a016ca5289f700122a8437786fa80131bfc019801a800b016c2ac80630372003400180050c0e002400a801f004a2a54048809508322a443118022804b05d43038753004a245493091bf0de6106420d809107362b7200ac0090ab2018c0dc840b00922c2a004c55900b60014303800d0006018c0dc8009081600ac545805d134209f4016400980b615640028607001a000c03181b9003e20cc48a926121250016006800300c606e401e805116ba025400280b50012072c00a83c11eed0146031805b007a003404d8753000606e45848c7d0ab218342908a4d00a25bac56d4051a65624548df891d11d2225c28a860d0da6106c1b9856127b61aa4357981300be135a006c063007a019459e805b001a2d74c3085590a2a247c3f5824500a22d32032c063001a156402d80e3312a4be428a86190b764cc2006c063037200f42ac805b00ca02d4006893512fe240a032c09500c7016cc50803d0ab22bb4c23406196c21a0c5b2403d807a00a4c4f405f84a2348201ed1c5000200f42ac805f167e469459d83e9168d017e8d285590f6e0004055805b2cd224548c286ef305a1ee4949877116a62b64a7c8c8080b7030c34481688043008402d805f0c16041cb2e8b3a80bf18a4033405b8da618a43ef950b22ee18045b486ef00b61a545b2405b8c02000c02f40218da618a43ef805b22ee0084001950b01362da43a986ef1286017e0868c7d03fa2c22010c6290fbe45dc3058585020e2d2cac5977b02e6017c5ac91f5228e464c50483f30041016e31487df10c5011602d83f30089016e3008003004e18a403087df09d2016a030c601000604ac4d080270bba003407182d900164be40d940458c0220cc48a91850006009c2ee861900ae28fcbd48b0d0d12003402d402d8de2186448f87eb122a498448e88e9112e18042ee851509b249f4a2a804530264cc4321802d2b620bdc4c2405d8006009c300811503560c2c30c8057147e019486140278c521774300802680b7180458b81e316fe314448a9261237e0eca02bc1750c02095c04e40538da66162027c6253051013634f86970ff602a2025ca3302a20fec4f44043953a0fec061402783721f7c009802702be07a40088617127900de3cb870117e500c65858993149d00a68d18733033d001ea8396ee800300048d187330e821cac260971902fe05ec25e92492fbe1e640718029018a06140c4800b03c216446f3839e8003468c39980ad0e821cac25e924905be5f7cb8c91c50f32038c21d8439045a00a41d19801000e0002014cc3102150006000864e801b0144061800d16e22d9430081130da606e4014817500d25d0c017402983722c4a006cb6503722c4c5ab8623012210640028029018606e4006802f294a24fc59a400d80160b042078915001a2a72017c01f00062d1a014ca1701c6030c5b28b57028200a40178b710372242c5698079017e2c72017c1b90816006c581402996ae188c36981f102ea0fe41328b7100ae1a3c8298a9d0006006c593401f87ee018a009c1b900525ca41368409240a59b4520802f00620cfc00980b90316061c4a382090556010c09195b6802709b42048029240a2904018833f066609f41e580e300160ff443a880110e62034017801f2cda33540098547006e03840788891061d004e0058077002e004c6c381191b2d00c6014833304fa0f2c20480e300160ff443a8801005e007cb36817d06425ca413692051482037425f81850316082c0188891183200dcad1804e806f2a0405781ac806300a425f820b2cda5ca4204817d01ba062c093802f030a038c1369205087a016c57084b50cb2175ca6a813929f60324050402f894200a200fc0292cda05f41908409148200bc070801f006e013402580e3041613140d1812700620f14bb2975302910136014966d02fa2904204802f01c209b4902832118321314199879b079609f40c58c67128e0974a429655055646342368019029e038c00581bb07fa21cc40681211b22300c0f3402f898a00a4b36817d2e521024448805b1856513401781872b6e010e0718183157900be014966d02fa016c2048c2b0b5600bc071803195c2068c25a865913ae36f2017c409005216acb36817d00b62244262972904da4814520879b030a06c414280e31b7a1e1c20481dd061e013a014c0190372627c014874f0da603d4377802f008600c420c9121231e05cc2148aeb15e618943039262806310240188043837210241938891107e2cd40b2979d02e611f45b24031966a05949cf8ae4805f1024014874f005e1a241ae89270fd25f9cbc780430c0e2d7a017c02f0812224420c912130be00a4312870f008500be0148409008600bc20c966322422bb451d402f80861024014874f0d120d7449387e930125e3c5af4029805e))) (q (ReplayFast.packedGroup 5 0x5400480bf00aa0074023801f1412282c5008000803f016c00d86ef0df6115200ec05b0036005405f86ef08aa0074504902715ad007600e89270fd2016c004845529166184000c001141d007602d801b0dde11549bd86fb1405006e00698a0802f000400440158012003400087de8023038c0af400d80520026c2380078012115400d8625000e016c3a780e3000a03d400d86ef0da6003400a86952af200443b68146802b038c00280f507e6224418580df0096005c17a8cfa801b001c071803b07824462003c00300b6006c003800d14525dd4c20400d8026038c202800301fe1bbca6584712ac618cc20c804e800f06e42ee800500b6006c00380f5001a00545058a91234224548c28bd712ad005600280f500b61bbca1988650c42249c09587e900b6468400a8a08801b016c0068b4f011e010454a400780b6006c0068003000e2d3ca198b3e800f10141908003000a12cc294800700da09cca659351030e062c19d8650803706e4c4f40158fd20014a52828f00b61dbc001874f0b06468454b86890085003602d86010012003435386ed00360054587891524c223e4a1a8b06801b016c300800d003a009c31481b90fbe007c30c80050f36304c13986d320ce5904952802126a2098401d9116804305cc0c3818924c61c2450d401fa8b622440c49066803b003430c805b0c02001400a84b3123e1fac32185112716186400a8915230a002400e8199162d00760048a050c32003402d8601002a247c3f586430a22190448a881b123a2394422891b000a12cc00e86290f1a1bfc00f8003160a039c29d80592c1602f420c94350a0a59140e78b0f08de28fc2198acf27e21dd4102401f8356045489b400d8c32016c3008009000a13140e981d503ae003428885190c7a006c4ae895f002a0074259891b122a22949309185003e2c5c0108b050a76462402985650ace12bc2288023004a203c6e1833301c60152012c883250e1a3422d4023817207cc01c402180064e2c0d58115156e171a00fc60108fa06a4038400d8c32016c002800d03720082006c00d095e075c0ea861900b6180400486d3002a247448f88e90fd61c3431f849d04a2007c9788b12803f00244af895d00b6180400284c5160a2f6c001804515160aec58688db12b50076701805a802b002402d8601002900360eb81d50c32016c300801b001a18fc46a92410fd2080c2f4401b8372016c30c80210009003602d86010012003400ad8612fce1044582400d8012257c4ae805b0c021b4c48e891511d2498438688f9231212741288b0718b2514a004c0050966177402d8175001a000c00481c108fa0054029803503e2) (q (ReplayFast.packedGroup 3 0xc00480010372001c02d8b69141a2a4c0af91a1122a46145e38adb04660182001c0010372002c9d2817902fa000c071800107720024003815f0182003a001c0010372001c1dc8b6900b6002c56d8bc7125a207c49488af10b2000cc2f8b3d0ea24e7c0d293a502e61dc4377896f12e62d345eb81cb0a7207342cb859303a2056424780cf03b22ee441382530f6a0df2005c00700020ee4202800911220042004c0130003016c22a801d00020054004812b0006103c0058b410d1200ba004c05b000a1154004801b2cba003401f80170155007600280092cba016c00d800d08aa108c00b80ab04266252000c05b0036) (ReplayFast.packedGroup 0 0x32038c00080052ef6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40584 : (runProg 6 (evenMask 217) (s40584,get4 s40584 0) p40584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h78 h96 h103 h110 h111 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7400,(R u1 Z4 1)⟩,⟨Z889,Z5083,Z889,Z889⟩,⟨(R (R Z1526 u14 14) u32 32),Z5837,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2351,Z6893,Z2351,Z2351⟩⟩,⟨⟨(R u68 Z171 68),Z3635,(R Z7530 u64 64),(R u68 Z171 68)⟩,⟨Z1079,(R Z5309 u120 120),Z1079,Z1079⟩,⟨(R u103 Z1803 103),Z6206,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u52 Z2669 52),(R (R Z7035 u64 64) u111 111),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R Z7711 u64 64),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R Z5507 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2016 103),Z6512,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2847 117),(R Z7160 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1368,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1368,Z1368⟩,⟨(R Z2187 u110 110),Z6743,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3040 121),Z7252,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3467,(R Z7430 u110 110),(R u65 Z21 65)⟩,⟨Z942,(R Z5135 u124 124),Z942,Z942⟩,⟨Z1568,Z5970,Z1568,Z1568⟩,⟨Z2413,(R Z6916 u64 64),Z2413,Z2413⟩⟩,⟨⟨(R u65 Z219 65),Z3696,(R Z7604 u64 64),(R u65 Z219 65)⟩,⟨Z1115,(R (R Z5351 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u68 Z1851 68),Z6301,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z7068,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3879,(R Z7744 u110 110),(R Z466 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5562 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2054 u39 39),(R Z6598 u64 64),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2928 57),(R Z7187 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4466 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1390,(R Z5683 u120 120),Z1390,Z1390⟩,⟨Z2230,Z6781,Z2230,Z2230⟩,⟨(R Z3179 u64 64),(R Z7280 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3531,Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z5229 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),(R Z6943 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z310,Z3737,Z7647,Z310⟩,⟨Z1134,(R (R Z5404 u114 114) u120 120),Z1134,Z1134⟩,⟨(R u117 Z1914 117),Z6350,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),(R Z7106 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z543,(R Z4175 u120 120),(R Z7787 u110 110),Z543⟩,⟨Z1305,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1305,Z1305⟩,⟨(R u121 Z2115 121),(R Z6662 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2944 121),Z7207,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4598 u114 114),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5768 u114 114),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2267,Z6818,Z2267,Z2267⟩,⟨Z3237,(R Z7306 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3585,(R Z7480 u111 111),(R u4 Z153 4)⟩,⟨(R Z1018 u116 116),(R Z5281 u120 120),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1743,Z6122,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6998 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z358,Z3782,(R Z7677 u64 64),Z358⟩,⟨Z1169,(R (R Z5438 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1957,Z6450,Z1957,Z1957⟩,⟨(R u53 Z2762 53),Z7129,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4372 u32 32) u96 96),(R (R Z7827 u110 110) u111 111),(R u68 Z580 68)⟩,⟨Z1336,(R (R Z5627 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2151,(R (R Z6705 u64 64) u111 111),Z2151,Z2151⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7234 u110 110),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z811,(R Z4720 u120 120),Z811,Z811⟩,⟨Z1481,(R Z5802 u114 114),Z1481,Z1481⟩,⟨Z2299,Z6857,Z2299,Z2299⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7350 u111 111),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7408 u111 111),(R u1 Z8 1)⟩,⟨Z895,(R (R Z5117 u32 32) u96 96),Z895,Z895⟩,⟨(R u78 Z1534 78),(R Z5843 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2359,Z6901,Z2359,Z2359⟩⟩,⟨⟨Z175,Z3642,(R Z7556 u64 64),Z175⟩,⟨Z1090,(R Z5324 u124 124),Z1090,Z1090⟩,⟨Z1818,(R Z6218 u110 110),Z1818,Z1818⟩,⟨(R u52 Z2677 52),Z7042,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u65 Z422 65),Z3859,(R Z7719 u110 110),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u103 Z2026 103),(R Z6521 u111 111),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u52 Z2872 52),(R (R Z7167 u110 110) u111 111),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4452 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1374,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1374,Z1374⟩,⟨Z2194,Z6749,Z2194,Z2194⟩,⟨(R u52 Z3072 52),Z7259,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z7438,(R u65 Z27 65)⟩,⟨Z950,Z5170,Z950,Z950⟩,⟨(R u15 Z1572 15),Z5990,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2454,Z6923,Z2454,Z2454⟩⟩,⟨⟨(R Z250 u14 14),Z3713,(R (R Z7629 u64 64) u110 110),(R Z250 u14 14)⟩,⟨Z1120,(R Z5376 u114 114),Z1120,Z1120⟩,⟨(R u68 Z1862 68),Z6314,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z7073,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3883,Z7754,(R u78 Z479 78)⟩,⟨(R u121 Z1276 121),(R (R Z5589 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2058 103),(R Z6614 u110 110),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4499 u120 120),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1394,Z5691,Z1394,Z1394⟩,⟨(R Z2238 u111 111),Z6786,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3183,(R Z7286 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3547,Z7462,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5237 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R Z6970 u64 64),Z2498,Z2498⟩⟩,⟨⟨(R Z328 u79 79),Z3743,(R Z7657 u111 111),(R Z328 u79 79)⟩,⟨Z1146,Z5411,Z1146,Z1146⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u117 Z2750 117),Z7111,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4243 u124 124),(R Z7804 u110 110),(R u4 Z548 4)⟩,⟨Z1313,(R (R Z5615 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R Z6673 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z7217,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4628 u114 114),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5774 u114 114),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2272,Z6824,Z2272,Z2272⟩,⟨Z3255,Z7320,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,(R (R Z7487 u64 64) u111 111),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R Z5289 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1762 u114 114),Z6142,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2613,Z7010,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z367 68),Z3799,(R (R Z7682 u110 110) u111 111),(R u68 Z367 68)⟩,⟨Z1177,(R (R Z5442 u32 32) u96 96),Z1177,Z1177⟩,⟨Z1969,Z6456,Z1969,Z1969⟩,⟨(R u117 Z2789 117),(R Z7136 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4430 u32 32) u96 96),(R Z7836 u64 64),(R u68 Z587 68)⟩,⟨Z1340,(R (R Z5631 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2161,Z6714,Z2161,Z2161⟩,⟨(R u57 Z3002 57),Z7239,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5060 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1495,(R Z5807 u120 120),Z1495,Z1495⟩,⟨Z2316,Z6869,Z2316,Z2316⟩,⟨Z3331,(R Z7374 u111 111),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7422 u64 64),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1544,(R (R Z5860 u114 114) u124 124),Z1544,Z1544⟩,⟨(R Z2370 u14 14),Z6905,(R Z2370 u14 14),(R Z2370 u14 14)⟩⟩,⟨⟨(R u65 Z202 65),Z3649,Z7567,(R u65 Z202 65)⟩,⟨Z1100,(R (R Z5343 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6246,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2683 52),(R Z7049 u110 110),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z430 65),Z3866,(R Z7724 u111 111),(R u65 Z430 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5517 u32 32) u96 96) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2030,(R Z6532 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z7176,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1378,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1378,Z1378⟩,⟨Z2210,Z6754,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7269 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7443 u64 64),(R u65 Z31 65)⟩,⟨Z958,(R Z5184 u124 124),Z958,Z958⟩,⟨Z1594,Z6010,Z1594,Z1594⟩,⟨Z2459,(R Z6931 u64 64),Z2459,Z2459⟩⟩,⟨⟨(R u78 Z262 78),Z3722,Z7637,(R u78 Z262 78)⟩,⟨Z1124,(R Z5386 u120 120),Z1124,Z1124⟩,⟨(R u53 Z1891 53),Z6328,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),(R Z7079 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z4126,(R Z7759 u110 110),Z493⟩,⟨Z1282,(R (R Z5593 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2067,Z6630,Z2067,Z2067⟩,⟨(R u121 Z2936 121),Z7195,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4563,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1404,Z5756,Z1404,Z1404⟩,⟨Z2242,(R Z6790 u111 111),Z2242,Z2242⟩,⟨(R Z3207 u110 110),Z7295,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3566,Z7468,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1712,(R Z6090 u111 111),Z1712,Z1712⟩,⟨(R (R Z2502 u110 110) u111 111),Z6976,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3756,(R Z7664 u111 111),(R u4 Z340 4)⟩,⟨Z1158,(R Z5427 u120 120),Z1158,Z1158⟩,⟨Z1942,(R Z6400 u64 64),Z1942,Z1942⟩,⟨(R u53 Z2754 53),(R Z7115 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4275,(R (R Z7812 u110 110) u111 111),(R u4 Z557 4)⟩,⟨Z1325,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1325,Z1325⟩,⟨Z2131,(R Z6685 u64 64),Z2131,Z2131⟩,⟨(R u57 Z2952 57),(R Z7226 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4656,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1470,(R Z5784 u120 120),Z1470,Z1470⟩,⟨Z2281,Z6833,Z2281,Z2281⟩,⟨(R Z3261 u111 111),Z7335,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3599,(R Z7508 u110 110),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z5298 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1787 u39 39),(R Z6168 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,Z7022,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R Z7696 u64 64),(R u68 Z377 68)⟩,⟨Z1181,(R Z5484 u120 120),Z1181,Z1181⟩,⟨(R Z1974 u110 110),(R Z6478 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),Z7146,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z595,(R (R Z4438 u32 32) u96 96),(R (R Z7843 u110 110) u111 111),Z595⟩,⟨Z1349,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1349,Z1349⟩,⟨Z2176,(R Z6727 u110 110),Z2176,Z2176⟩,⟨(R u57 Z3012 57),Z7243,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z851 65),Z5071,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1499,(R Z5814 u124 124),Z1499,Z1499⟩,⟨Z2321,(R Z6877 u64 64),Z2321,Z2321⟩,⟨Z3352,(R Z7385 u111 111),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z7426,(R u1 Z16 1)⟩,⟨Z935,(R (R Z5125 u32 32) u96 96),Z935,Z935⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨(R u15 Z2405 15),Z6911,(R u15 Z2405 15),(R u15 Z2405 15)⟩⟩,⟨⟨(R u65 Z212 65),Z3677,Z7582,(R u65 Z212 65)⟩,⟨Z1108,(R (R Z5347 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u4 Z1836 4),(R Z6278 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z7056,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3875,(R (R Z7731 u64 64) u111 111),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),Z5530,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,(R Z6568 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2921 57),Z7180,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4461 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1386,(R Z5668 u120 120),Z1386,Z1386⟩,⟨Z2219,Z6767,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7275 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3501,Z7448,(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R Z5209 u32 32) u96 96),Z967,Z967⟩,⟨(R (R Z1602 u79 79) u96 96),Z6030,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2467,Z6937,Z2467,Z2467⟩⟩,⟨⟨(R u78 Z274 78),Z3730,Z7643,(R u78 Z274 78)⟩,⟨Z1128,(R Z5393 u120 120),Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R Z6336 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z7089,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z517,(R (R Z4139 u32 32) u96 96),(R (R Z7765 u64 64) u110 110),Z517⟩,⟨Z1299,(R (R Z5597 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2086 57),Z6654,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),(R Z7199 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4586,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1420 u32 32),Z5761,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2252,Z6800,Z2252,Z2252⟩,⟨(R Z3232 u64 64),Z7299,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3575,(R Z7475 u110 110),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1734,Z6106,Z1734,Z1734⟩,⟨(R Z2506 u110 110),(R Z6981 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u4 Z347 4),Z3763,(R Z7672 u64 64),(R u4 Z347 4)⟩,⟨Z1164,(R (R Z5434 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1949,Z6426,Z1949,Z1949⟩,⟨(R u53 Z2758 53),Z7123,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4320 u32 32) u96 96),(R Z7819 u110 110),(R u4 Z564 4)⟩,⟨Z1330,(R (R Z5623 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2141,(R (R Z6692 u110 110) u111 111),Z2141,Z2141⟩,⟨(R u57 Z2956 57),Z7230,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4692 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1474,(R Z5793 u124 124),Z1474,Z1474⟩,⟨(R Z2293 u124 124),Z6842,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7340 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R Z7518 u110 110),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z5302 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1796 103),Z6190,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2663 u116 116),(R Z7028 u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z387,Z3833,Z7706,Z387⟩,⟨Z1192,(R Z5499 u120 120),Z1192,Z1192⟩,⟨(R u103 Z2007 103),Z6494,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2843 117),Z7153,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4443 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1363,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1363,Z1363⟩,⟨(R Z2183 u110 110),Z6734,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3036 121),Z7248,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z882,Z5076,Z882,Z882⟩,⟨Z1509,(R Z5826 u114 114),Z1509,Z1509⟩,⟨(R Z2346 u110 110),Z6884,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3359,(R (R Z7394 u64 64) u110 110),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7401,(R u1 Z5 1)⟩,⟨Z890,(R (R Z5089 u32 32) u96 96),Z890,Z890⟩,⟨Z1531,(R Z5838 u114 114),Z1531,Z1531⟩,⟨Z2353,Z6895,Z2353,Z2353⟩⟩,⟨⟨(R u68 Z172 68),Z3637,Z7540,(R u68 Z172 68)⟩,⟨Z1082,(R Z5310 u124 124),Z1082,Z1082⟩,⟨Z1805,Z6210,Z1805,Z1805⟩,⟨(R u52 Z2671 52),Z7037,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3841,Z7712,(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R (R Z5509 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2022 103),Z6513,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7162 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1370,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1370,Z1370⟩,⟨(R Z2188 u110 110),(R Z6744 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3041 121),(R Z7253 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3470,(R Z7431 u111 111),(R u65 Z24 65)⟩,⟨Z944,(R Z5161 u120 120),Z944,Z944⟩,⟨(R u15 Z1569 15),Z5974,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2414 15),Z6917,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨Z225,Z3707,(R Z7609 u111 111),Z225⟩,⟨Z1116,Z5355,Z1116,Z1116⟩,⟨(R u68 Z1853 68),Z6302,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7070,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3880,(R Z7745 u111 111),(R u78 Z472 78)⟩,⟨(R u121 Z1270 121),(R Z5582 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u39 39),Z6602,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2929 57),Z7188,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4467 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1391,(R Z5684 u124 124),Z1391,Z1391⟩,⟨Z2235,Z6782,Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R Z7282 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3534,Z7455,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z5231 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),Z6050,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2478 u64 64),(R Z6945 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u103 Z311 103),Z3738,(R Z7648 u110 110),(R u103 Z311 103)⟩,⟨Z1135,(R (R Z5405 u114 114) u124 124),Z1135,Z1135⟩,⟨(R u117 Z1917 117),Z6354,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z7107,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4179 u124 124),(R Z7790 u64 64),(R Z544 u79 79)⟩,⟨Z1310,(R (R Z5612 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 Z2117 121),(R Z6664 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2945 121),Z7209,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4599 u114 114),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5769,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2268,Z6819,Z2268,Z2268⟩,⟨Z3242,Z7308,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3586,(R Z7482 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z5283,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1749,Z6126,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3786,(R Z7678 u110 110),(R u68 Z361 68)⟩,⟨Z1172,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1172,Z1172⟩,⟨Z1962,Z6453,Z1962,Z1962⟩,⟨(R u53 Z2763 53),Z7131,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4386,(R (R Z7831 u64 64) u111 111),(R u68 Z581 68)⟩,⟨Z1337,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1337,Z1337⟩,⟨Z2154,(R (R Z6706 u64 64) u111 111),Z2154,Z2154⟩,⟨Z2999,(R Z7235 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z814 1),(R Z4727 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1484,(R (R Z5803 u114 114) u120 120),Z1484,Z1484⟩,⟨Z2304,(R Z6860 u111 111),Z2304,Z2304⟩,⟨Z3317,(R Z7352 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7410 u64 64),(R u1 Z9 1)⟩,⟨Z901,(R (R Z5118 u32 32) u96 96),Z901,Z901⟩,⟨Z1535,(R (R Z5853 u114 114) u120 120),Z1535,Z1535⟩,⟨Z2360,Z6902,Z2360,Z2360⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R Z7558 u111 111),(R u1 Z176 1)⟩,⟨Z1093,(R (R Z5327 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u4 Z1822 4),(R Z6222 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u52 Z2678 52),Z7043,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u65 Z424 65),Z3860,(R Z7720 u111 111),(R u65 Z424 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5514 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6529 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u52 Z2878 52),(R (R Z7169 u64 64) u110 110),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1375,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1375,Z1375⟩,⟨Z2196,Z6750,Z2196,Z2196⟩,⟨(R Z3075 u64 64),(R Z7262 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7439,(R u65 Z28 65)⟩,⟨Z952,(R Z5178 u114 114),Z952,Z952⟩,⟨(R u15 Z1573 15),Z5998,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2455,Z6924,Z2455,Z2455⟩⟩,⟨⟨Z251,Z3716,(R (R Z7631 u64 64) u111 111),Z251⟩,⟨Z1121,(R Z5378 u120 120),Z1121,Z1121⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,⟨(R u53 Z2731 53),Z7076,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z482,Z3884,(R Z7755 u110 110),Z482⟩,⟨(R u121 Z1277 121),(R (R Z5590 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2060 103),(R Z6618 u111 111),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2933 121),Z7192,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4510,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1397,(R Z5696 u114 114),Z1397,Z1397⟩,⟨Z2239,Z6787,Z2239,Z2239⟩,⟨Z3199,(R (R Z7287 u110 110) u111 111),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3548,(R Z7464 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5238 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),Z6078,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2499,Z6971,Z2499,Z2499⟩⟩,⟨⟨Z334,Z3745,(R Z7659 u64 64),Z334⟩,⟨Z1151,(R Z5413 u120 120),Z1151,Z1151⟩,⟨Z1935,Z6378,Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z7112,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4262 u32 32) u96 96),(R Z7805 u111 111),(R u4 Z551 4)⟩,⟨Z1315,(R (R Z5616 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z6674 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),Z7220,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4632,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1447,(R (R Z5776 u114 114) u124 124),Z1447,Z1447⟩,⟨Z2273,(R Z6825 u110 110),Z2273,Z2273⟩,⟨(R Z3258 u111 111),Z7332,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,Z7502,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z5290,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1763 u114 114),Z6146,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 Z2623 52),(R Z7012 u110 110),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u68 Z371 68),Z3801,(R (R Z7684 u64 64) u110 110),(R u68 Z371 68)⟩,⟨Z1178,(R Z5451 u124 124),Z1178,Z1178⟩,⟨(R Z1971 u110 110),Z6462,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2805 u114 114) u120 120),Z7139,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4432 u32 32) u96 96),(R (R Z7837 u110 110) u111 111),(R u68 Z589 68)⟩,⟨Z1341,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1341,Z1341⟩,⟨Z2164,Z6716,Z2164,Z2164⟩,⟨(R u57 Z3003 57),Z7240,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z843 65),Z5065,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1496,(R Z5808 u124 124),Z1496,Z1496⟩,⟨Z2318,(R Z6870 u110 110),Z2318,Z2318⟩,⟨Z3337,(R Z7376 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z7423,(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R (R Z5122 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u78 Z1545 78),(R Z5866 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2374 u14 14),Z6906,(R Z2374 u14 14),(R Z2374 u14 14)⟩⟩,⟨⟨(R u65 Z206 65),Z3651,Z7568,(R u65 Z206 65)⟩,⟨Z1101,(R (R Z5344 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u4 Z1831 4),Z6262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u52 Z2684 52),(R Z7050 u111 111),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z431 65),Z3868,(R Z7726 u64 64),(R u65 Z431 65)⟩,⟨Z1235,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1235,Z1235⟩,⟨Z2042,Z6538,Z2042,Z2042⟩,⟨(R u57 Z2917 57),Z7177,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1379,(R (R Z5652 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7271 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7444,(R u65 Z32 65)⟩,⟨Z961,(R (R Z5195 u32 32) u96 96),Z961,Z961⟩,⟨Z1597,(R Z6014 u110 110),Z1597,Z1597⟩,⟨Z2461,Z6933,Z2461,Z2461⟩⟩,⟨⟨(R u78 Z263 78),Z3726,(R Z7639 u110 110),(R u78 Z263 78)⟩,⟨Z1125,Z5389,Z1125,Z1125⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6330,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7081 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4127,(R Z7760 u111 111),(R u15 Z499 15)⟩,⟨Z1288,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1288,Z1288⟩,⟨Z2071,Z6634,Z2071,Z2071⟩,⟨(R u121 Z2937 121),Z7196,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4567 u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1415 u32 32),(R Z5757 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2243,(R Z6792 u64 64),Z2243,Z2243⟩,⟨(R Z3208 u110 110),Z7296,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3568,(R Z7470 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5242 u32 32) u96 96),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1720,(R Z6098 u64 64),Z1720,Z1720⟩,⟨(R (R Z2503 u110 110) u111 111),Z6977,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u4 Z341 4),Z3758,(R Z7666 u64 64),(R u4 Z341 4)⟩,⟨Z1160,(R Z5428 u124 124),Z1160,Z1160⟩,⟨Z1945,Z6402,Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z7117 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4278,(R (R Z7814 u64 64) u110 110),(R u4 Z560 4)⟩,⟨Z1326,(R (R Z5620 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2136,(R Z6686 u64 64),Z2136,Z2136⟩,⟨(R u57 Z2953 57),Z7227,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,(R Z4663 u124 124),Z758,Z758⟩,⟨Z1471,(R Z5785 u120 120),Z1471,Z1471⟩,⟨(R Z2289 u124 124),Z6834,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3263 u111 111),Z7337,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3601,(R Z7509 u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z5299 u114 114) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1788 u39 39),Z6170,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2660 u116 116),(R Z7024 u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,Z7699,(R u68 Z378 68)⟩,⟨Z1182,(R Z5485 u124 124),Z1182,Z1182⟩,⟨(R Z1975 u110 110),(R Z6481 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R Z7149 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z599,(R (R Z4439 u32 32) u96 96),(R (R Z7845 u64 64) u110 110),Z599⟩,⟨Z1350,(R (R Z5636 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2177,(R Z6728 u111 111),Z2177,Z2177⟩,⟨(R u57 Z3013 57),(R Z7244 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z854 65),Z5072,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1500,Z5816,Z1500,Z1500⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6878 u110 110) u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3460,Z7427,(R u1 Z17 1)⟩,⟨Z938,(R (R Z5126 u32 32) u96 96),Z938,Z938⟩,⟨(R u15 Z1565 15),Z5958,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2407,Z6912,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z213 65),Z3690,(R Z7587 u64 64),(R u65 Z213 65)⟩,⟨Z1110,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1110,Z1110⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z6282 u111 111),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 Z2722 53),Z7062,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3876,(R Z7740 u64 64),(R Z462 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5547 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2050,Z6570,Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z7182,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4463 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1387,(R Z5669 u124 124),Z1387,Z1387⟩,⟨Z2223,Z6773,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,(R Z7449 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,Z5214,Z968,Z968⟩,⟨(R (R Z1603 u79 79) u96 96),Z6034,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2469,Z6940,Z2469,Z2469⟩⟩,⟨⟨Z277,Z3732,Z7644,Z277⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6338 u111 111),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),(R Z7094 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z535,(R (R Z4140 u32 32) u96 96),(R (R Z7767 u64 64) u111 111),Z535⟩,⟨Z1300,(R (R Z5608 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u57 Z2089 57),(R Z6657 u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),(R Z7201 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4592,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1422,(R Z5764 u120 120),Z1422,Z1422⟩,⟨Z2254,(R Z6803 u111 111),Z2254,Z2254⟩,⟨(R Z3233 u64 64),Z7301,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3578,(R Z7476 u111 111),(R u4 Z146 4)⟩,⟨(R u68 Z1008 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1735,Z6110,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6988 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3775,Z7673,(R u4 Z351 4)⟩,⟨Z1165,(R (R Z5435 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1950,Z6430,Z1950,Z1950⟩,⟨(R u53 Z2759 53),(R Z7124 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4359 u124 124),(R Z7820 u111 111),(R u4 Z566 4)⟩,⟨Z1331,(R (R Z5624 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2145,(R (R Z6697 u64 64) u110 110),Z2145,Z2145⟩,⟨(R u121 Z2978 121),Z7231,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4695 u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1475,Z5795,Z1475,Z1475⟩,⟨(R Z2294 u124 124),(R Z6845 u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7342 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,(R Z7519 u111 111),(R u68 Z168 68)⟩,⟨Z1070,(R Z5303 u120 120),Z1070,Z1070⟩,⟨(R u103 Z1797 103),Z6194,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,(R Z7030 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3835,Z7707,(R u1 Z389 1)⟩,⟨Z1198,(R Z5500 u124 124),Z1198,Z1198⟩,⟨(R u103 Z2009 103),Z6497,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7157 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4444 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1364,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1364,Z1364⟩,⟨(R Z2184 u110 110),Z6736,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3037 121),Z7249,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z885,Z5078,Z885,Z885⟩,⟨Z1518,(R Z5834 u120 120),Z1518,Z1518⟩,⟨(R Z2347 u111 111),Z6885,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3372,(R (R Z7396 u64 64) u111 111),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7405,(R u1 Z6 1)⟩,⟨Z891,(R (R Z5102 u32 32) u96 96),Z891,Z891⟩,⟨(R u78 Z1532 78),(R (R Z5839 u114 114) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2354,(R Z6898 u111 111),Z2354,Z2354⟩⟩,⟨⟨(R u68 Z173 68),Z3639,Z7552,(R u68 Z173 68)⟩,⟨Z1087,Z5312,Z1087,Z1087⟩,⟨(R u103 Z1808 103),Z6212,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u52 Z2672 52),Z7038,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,Z7713,(R u65 Z418 65)⟩,⟨Z1209,(R (R Z5511 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R u103 Z2024 103) u111 111),Z6514,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u52 Z2865 52),(R Z7164 u111 111),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4449 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1372,(R (R Z5645 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2189,(R Z6745 u111 111),Z2189,Z2189⟩,⟨(R u52 Z3061 52),(R Z7254 u111 111),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R Z7433 u64 64),(R u65 Z25 65)⟩,⟨Z945,Z5165,Z945,Z945⟩,⟨(R u15 Z1570 15),Z5982,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2417 15),Z6920,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨Z228,Z3710,(R Z7620 u111 111),Z228⟩,⟨Z1117,Z5356,Z1117,Z1117⟩,⟨(R u68 Z1857 68),Z6306,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2727 53),Z7071,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z473 78),Z3881,(R Z7747 u64 64),(R u78 Z473 78)⟩,⟨(R u121 Z1271 121),(R Z5583 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,Z6606,Z2056,Z2056⟩,⟨(R u121 Z2930 121),Z7189,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4468 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1392,Z5685,Z1392,Z1392⟩,⟨(R Z2236 u111 111),Z6784,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3181 u64 64),(R Z7283 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,(R Z7458 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z5232 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),Z6058,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z6948,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),Z3739,(R Z7649 u111 111),(R u103 Z317 103)⟩,⟨Z1136,(R Z5408 u120 120),Z1136,Z1136⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z7108,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4204 u32 32) u96 96),(R (R Z7793 u64 64) u110 110),(R Z545 u79 79)⟩,⟨Z1311,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1311,Z1311⟩,⟨(R u121 Z2119 121),(R Z6670 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2946,(R Z7211 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z722 15),Z4602,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1444 u124 124),(R Z5771 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2269,Z6821,Z2269,Z2269⟩,⟨Z3244,(R Z7317 u111 111),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,(R (R Z7483 u110 110) u111 111),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5286 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1760,Z6130,Z1760,Z1760⟩,⟨(R u52 Z2576 52),(R Z7006 u111 111),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u68 Z365 68),Z3789,(R Z7679 u111 111),(R u68 Z365 68)⟩,⟨Z1175,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1175,Z1175⟩,⟨Z1963,Z6454,Z1963,Z1963⟩,⟨(R u117 Z2787 117),Z7132,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4411 u124 124),(R Z7833 u110 110),(R u68 Z583 68)⟩,⟨Z1338,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1338,Z1338⟩,⟨Z2157,(R (R Z6708 u64 64) u111 111),Z2157,Z2157⟩,⟨(R u57 Z3000 57),(R Z7237 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4728 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1485,(R (R Z5804 u114 114) u124 124),Z1485,Z1485⟩,⟨Z2308,(R Z6862 u64 64),Z2308,Z2308⟩,⟨Z3319,(R Z7361 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,Z7411,(R u1 Z10 1)⟩,⟨Z911,(R (R Z5119 u32 32) u96 96),Z911,Z911⟩,⟨(R u78 Z1536 78),(R (R Z5854 u114 114) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2362,Z6903,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z180 1),Z3645,(R (R Z7561 u110 110) u111 111),(R u1 Z180 1)⟩,⟨Z1098,(R (R Z5340 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u4 Z1825 4),(R Z6224 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u52 Z2679 52),Z7047,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R Z7722 u64 64),(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5515 u32 32) u96 96) u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6530 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R Z2883 u64 64),(R (R Z7171 u64 64) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1376,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1376,Z1376⟩,⟨Z2198,Z6752,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7440 u110 110),(R u65 Z29 65)⟩,⟨Z954,(R (R Z5179 u114 114) u120 120),Z954,Z954⟩,⟨Z1590,Z6002,Z1590,Z1590⟩,⟨Z2456,Z6926,Z2456,Z2456⟩⟩,⟨⟨(R Z253 u14 14),Z3718,Z7633,(R Z253 u14 14)⟩,⟨Z1122,(R Z5379 u124 124),Z1122,Z1122⟩,⟨(R u53 Z1879 53),Z6322,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z7077,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3885,(R Z7756 u111 111),(R u78 Z485 78)⟩,⟨(R u121 Z1279 121),(R (R Z5591 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2061 103),(R Z6626 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2934 121),Z7193,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4554,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1398,(R Z5703 u120 120),Z1398,Z1398⟩,⟨(R Z2240 u111 111),Z6788,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3205 u110 110),(R (R Z7289 u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R Z7465 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z5239 u32 32) u96 96),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u65 Z1703 65),Z6082,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,Z6972,Z2500,Z2500⟩⟩,⟨⟨(R u4 Z335 4),Z3746,Z7661,(R u4 Z335 4)⟩,⟨Z1153,(R Z5414 u120 120),Z1153,Z1153⟩,⟨Z1937,Z6382,Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z7113,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4263 u32 32) u96 96),(R Z7807 u64 64),(R u4 Z554 4)⟩,⟨Z1316,(R (R Z5617 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u121 Z2126 121),(R Z6677 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),Z7221,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4636 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1450,(R Z5780 u124 124),Z1450,Z1450⟩,⟨Z2275,(R Z6826 u111 111),Z2275,Z2275⟩,⟨Z3259,Z7333,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,Z7505,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),Z5291,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1764 u114 114),(R Z6154 u110 110),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2639,(R Z7015 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z372 68),Z3803,(R (R Z7686 u64 64) u111 111),(R u68 Z372 68)⟩,⟨Z1179,(R Z5469 u120 120),Z1179,Z1179⟩,⟨(R Z1972 u110 110),Z6466,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),(R Z7142 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4436 u32 32) u96 96),(R (R Z7839 u64 64) u110 110),(R u68 Z590 68)⟩,⟨Z1346,(R (R Z5633 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2166,Z6719,Z2166,Z2166⟩,⟨(R u57 Z3010 57),Z7241,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5069 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1497,(R (R Z5811 u120 120) u124 124),Z1497,Z1497⟩,⟨Z2319,(R Z6871 u111 111),Z2319,Z2319⟩,⟨Z3341,(R Z7380 u111 111),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z7424,(R u1 Z14 1)⟩,⟨(R Z916 u114 114),(R (R (R Z5123 u32 32) u96 96) u120 120),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u78 Z1546 78),(R Z5872 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2402,Z6907,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z207 65),Z3671,(R Z7577 u64 64),(R u65 Z207 65)⟩,⟨Z1103,(R (R Z5345 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u4 Z1833 4),Z6266,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2690 52),(R Z7052 u64 64),(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z436,Z3873,(R (R Z7727 u110 110) u111 111),Z436⟩,⟨(R u57 Z1239 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z6546,Z2044,Z2044⟩,⟨(R u57 Z2918 57),Z7178,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1381,Z5664,Z1381,Z1381⟩,⟨Z2213,(R Z6761 u111 111),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7272,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7445,(R u65 Z33 65)⟩,⟨Z964,Z5206,Z964,Z964⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6018 u111 111),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2463,Z6934,Z2463,Z2463⟩⟩,⟨⟨(R u78 Z268 78),Z3727,(R Z7640 u111 111),(R u78 Z268 78)⟩,⟨Z1126,Z5390,Z1126,Z1126⟩,⟨(R u117 Z1903 117),(R Z6333 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z7083,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z505 15),Z4128,(R Z7762 u64 64),(R u15 Z505 15)⟩,⟨Z1291,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1291,Z1291⟩,⟨(R Z2082 u120 120),(R Z6638 u110 110),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2938 121),Z7197,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4579 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1418,(R Z5758 u124 124),Z1418,Z1418⟩,⟨Z2245,Z6794,Z2245,Z2245⟩,⟨(R Z3209 u110 110),Z7297,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3572,(R Z7473 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1724,(R Z6100 u64 64),Z1724,Z1724⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6978 u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3759,Z7667,(R u4 Z345 4)⟩,⟨Z1161,(R (R Z5431 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1946,Z6418,Z1946,Z1946⟩,⟨(R u53 Z2756 53),Z7120,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4291 u114 114),(R (R Z7816 u64 64) u111 111),(R u4 Z561 4)⟩,⟨Z1328,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1328,Z1328⟩,⟨Z2137,(R Z6688 u64 64),Z2137,Z2137⟩,⟨(R u57 Z2954 57),Z7228,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4679 u114 114) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1472,(R Z5786 u124 124),Z1472,Z1472⟩,⟨(R Z2291 u124 124),(R Z6836 u111 111),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3293,Z7338,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3602,(R Z7511 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z5300 u114 114) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1789,Z6174,Z1789,Z1789⟩,⟨(R Z2661 u116 116),(R Z7026 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z379 68),Z3829,(R Z7701 u110 110),(R u68 Z379 68)⟩,⟨Z1186,(R (R Z5495 u114 114) u120 120),Z1186,Z1186⟩,⟨(R Z1976 u110 110),(R Z6490 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2819 53),(R Z7151 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4440 u32 32) u96 96),(R (R Z7847 u64 64) u111 111),(R u15 Z615 15)⟩,⟨Z1355,(R (R Z5637 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2178,(R Z6730 u64 64),Z2178,Z2178⟩,⟨(R u57 Z3014 57),(R Z7245 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z859,Z5073,Z859,Z859⟩,⟨Z1505,(R Z5817 u114 114),Z1505,Z1505⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6880 u64 64) u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3355,(R Z7389 u111 111),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7428,(R u1 Z18 1)⟩,⟨Z940,Z5130,Z940,Z940⟩,⟨Z1566,Z5962,Z1566,Z1566⟩,⟨(R u15 Z2408 15),(R Z6913 u110 110),(R u15 Z2408 15),(R u15 Z2408 15)⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R Z7596 u64 64),(R u65 Z214 65)⟩,⟨Z1113,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1113,Z1113⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6294,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2723 53),(R Z7065 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z464,Z3877,Z7742,Z464⟩,⟨(R u57 Z1254 57),(R Z5548 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2051 u39 39),Z6578,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2926 57),(R Z7184 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4464 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1388,Z5670,Z1388,Z1388⟩,⟨Z2224,(R Z6776 u111 111),Z2224,Z2224⟩,⟨Z3158,Z7278,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,(R Z7450 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,(R Z5218 u120 120),Z969,Z969⟩,⟨(R (R Z1604 u79 79) u96 96),Z6038,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2472,Z6941,Z2472,Z2472⟩⟩,⟨⟨Z281,Z3733,Z7645,Z281⟩,⟨Z1130,Z5398,Z1130,Z1130⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6340 u111 111),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2743 117),Z7095,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4154,(R Z7775 u64 64),(R Z540 u79 79)⟩,⟨Z1302,(R (R Z5609 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z6658 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z7204,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4594,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1423,(R Z5765 u124 124),Z1423,Z1423⟩,⟨Z2264,(R Z6805 u64 64),Z2264,Z2264⟩,⟨(R Z3234 u64 64),(R Z7303 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3581,(R Z7478 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R Z5254 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1736,Z6114,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6989 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3778,(R Z7674 u110 110),(R u4 Z352 4)⟩,⟨Z1166,(R (R Z5436 u32 32) u96 96),Z1166,Z1166⟩,⟨Z1951,(R Z6434 u110 110),Z1951,Z1951⟩,⟨(R u53 Z2760 53),(R Z7125 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4369 u32 32) u96 96),(R Z7822 u64 64),(R u68 Z574 68)⟩,⟨Z1334,(R (R Z5625 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2147,(R (R Z6698 u64 64) u110 110),Z2147,Z2147⟩,⟨(R u121 Z2979 121),Z7232,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4699 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1476,(R Z5796 u114 114),Z1476,Z1476⟩,⟨Z2295,(R Z6847 u64 64),Z2295,Z2295⟩,⟨(R (R Z3314 u96 96) u120 120),Z7347,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3632,Z7525,(R u68 Z169 68)⟩,⟨Z1076,(R Z5304 u124 124),Z1076,Z1076⟩,⟨Z1799,Z6196,Z1799,Z1799⟩,⟨(R u52 Z2667 52),(R (R Z7031 u110 110) u111 111),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3837,(R Z7708 u110 110),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),(R Z5504 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2010 103),Z6502,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2845 117),Z7158,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1366,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1366,Z1366⟩,⟨(R Z2185 u110 110),Z6737,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3038 121),Z7250,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z887,Z5080,Z887,Z887⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5835 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2349,Z6886,Z2349,Z2349⟩,⟨Z3373,Z7398,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3393,(R Z7407 u110 110),(R u1 Z7 1)⟩,⟨Z892,(R (R Z5115 u32 32) u96 96),Z892,Z892⟩,⟨Z1533,(R Z5841 u114 114),Z1533,Z1533⟩,⟨Z2356,(R Z6900 u64 64),Z2356,Z2356⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R Z7554 u111 111),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z5314 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1815,Z6214,Z1815,Z1815⟩,⟨(R u52 Z2673 52),Z7041,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u65 Z421 65),Z3858,(R Z7715 u111 111),(R u65 Z421 65)⟩,⟨Z1211,(R (R Z5512 u32 32) u96 96),Z1211,Z1211⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6518 u110 110),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u52 Z2866 52),(R Z7166 u64 64),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4451 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1373,(R (R Z5646 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2193,(R Z6747 u64 64),Z2193,Z2193⟩,⟨(R u52 Z3067 52),(R Z7256 u64 64),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,Z7434,(R u65 Z26 65)⟩,⟨Z948,Z5167,Z948,Z948⟩,⟨Z1571,Z5984,Z1571,Z1571⟩,⟨(R u15 Z2420 15),Z6921,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R Z249 u14 14),Z3712,(R Z7622 u64 64),(R Z249 u14 14)⟩,⟨Z1119,Z5361,Z1119,Z1119⟩,⟨(R u68 Z1859 68),Z6310,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z7072,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3882,(R Z7753 u64 64),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),(R (R Z5588 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2057 103),Z6610,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2931 121),Z7190,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4478,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1393,Z5686,Z1393,Z1393⟩,⟨(R Z2237 u111 111),Z6785,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3182 u64 64),(R Z7284 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3546,(R Z7460 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z5235 u32 32) u96 96),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,(R Z6958 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u103 Z323 103),Z3741,(R Z7651 u64 64),(R u103 Z323 103)⟩,⟨Z1137,(R Z5409 u124 124),Z1137,Z1137⟩,⟨Z1928,Z6362,Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z7110,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z546,Z4236,(R (R Z7795 u64 64) u111 111),Z546⟩,⟨Z1312,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1312,Z1312⟩,⟨(R u121 Z2121 121),(R Z6672 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7212 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4614,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5772,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2270,Z6823,Z2270,Z2270⟩,⟨Z3246,(R Z7319 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,(R (R Z7485 u64 64) u110 110),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R Z5288 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1761 u114 114),Z6138,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2585,(R Z7008 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z366 68),Z3795,(R Z7681 u64 64),(R u68 Z366 68)⟩,⟨Z1176,(R (R Z5441 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1966,Z6455,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z7133 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4424 u32 32) u96 96),(R Z7834 u111 111),(R u68 Z586 68)⟩,⟨Z1339,(R (R Z5630 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2159,Z6713,Z2159,Z2159⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z825 1),Z5057,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1487,(R Z5805 u114 114),Z1487,Z1487⟩,⟨Z2313,(R Z6868 u64 64),Z2313,Z2313⟩,⟨Z3325,(R Z7367 u111 111),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z7417,(R u1 Z11 1)⟩,⟨(R Z913 u114 114),(R (R Z5120 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u78 Z1543 78),(R Z5855 u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2365,Z6904,Z2365,Z2365⟩⟩,⟨⟨(R u1 Z186 1),Z3647,(R (R Z7565 u64 64) u111 111),(R u1 Z186 1)⟩,⟨Z1099,(R (R Z5342 u32 32) u96 96),Z1099,Z1099⟩,⟨(R u4 Z1827 4),Z6234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u52 Z2680 52),Z7048,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z428 65),Z3863,(R Z7723 u110 110),(R u65 Z428 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5516 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6531 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u57 Z2914 57),Z7173,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1377,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1377,Z1377⟩,⟨Z2207,Z6753,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7266,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R Z7441 u111 111),(R u65 Z30 65)⟩,⟨Z956,(R Z5183 u120 120),Z956,Z956⟩,⟨Z1592,Z6006,Z1592,Z1592⟩,⟨Z2458,(R Z6929 u111 111),Z2458,Z2458⟩⟩,⟨⟨(R Z254 u14 14),Z3719,Z7635,(R Z254 u14 14)⟩,⟨Z1123,Z5382,Z1123,Z1123⟩,⟨(R u53 Z1888 53),Z6326,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),(R Z7078 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z490,Z3886,(R Z7758 u64 64),Z490⟩,⟨(R u121 Z1280 121),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2065 103),(R Z6628 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2935 121),Z7194,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4556,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1403,(R Z5705 u124 124),Z1403,Z1403⟩,⟨(R Z2241 u111 111),(R Z6789 u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3206,(R (R Z7291 u64 64) u111 111),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3563,(R Z7467 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5240 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1706,(R Z6086 u110 110),Z1706,Z1706⟩,⟨(R (R Z2501 u110 110) u111 111),Z6973,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u4 Z339 4),Z3749,(R Z7663 u110 110),(R u4 Z339 4)⟩,⟨Z1157,(R (R Z5418 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1939,(R Z6398 u64 64),Z1939,Z1939⟩,⟨Z2753,(R Z7114 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4264 u32 32) u96 96),(R Z7811 u64 64),(R u4 Z555 4)⟩,⟨Z1317,(R (R Z5618 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z6678 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7224 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4640 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1469,(R (R Z5783 u120 120) u124 124),Z1469,Z1469⟩,⟨Z2279,(R Z6828 u64 64),Z2279,Z2279⟩,⟨(R Z3260 u111 111),Z7334,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,Z7506,(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),Z5293,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,(R Z6158 u111 111),Z1765,Z1765⟩,⟨Z2658,(R Z7021 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z373 68),Z3806,Z7691,(R u68 Z373 68)⟩,⟨Z1180,(R Z5478 u124 124),Z1180,Z1180⟩,⟨Z1973,Z6470,Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z7144 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4437 u32 32) u96 96),(R (R Z7841 u64 64) u111 111),(R u68 Z592 68)⟩,⟨Z1347,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1347,Z1347⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨(R u57 Z3011 57),Z7242,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5070 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1498,(R Z5813 u120 120),Z1498,Z1498⟩,⟨Z2320,(R Z6873 u64 64),Z2320,Z2320⟩,⟨Z3351,(R Z7382 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,Z7425,(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5124 u32 32) u96 96) u124 124),Z917,Z917⟩,⟨(R Z1548 u96 96),Z5923,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2404,Z6908,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z7579,(R u65 Z208 65)⟩,⟨Z1104,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1104,Z1104⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6270,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2691 52),Z7053,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z440,Z3874,(R (R Z7729 u64 64) u110 110),Z440⟩,⟨(R u57 Z1242 57),(R (R Z5520 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2046,(R Z6554 u110 110),Z2046,Z2046⟩,⟨(R u57 Z2920 57),Z7179,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,⟨Z2215,(R Z6763 u64 64),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7274 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7447,(R u65 Z34 65)⟩,⟨Z966,Z5207,Z966,Z966⟩,⟨(R Z1601 u96 96),(R Z6026 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2465,Z6935,Z2465,Z2465⟩⟩,⟨⟨(R u78 Z269 78),Z3729,(R Z7642 u64 64),(R u78 Z269 78)⟩,⟨Z1127,Z5392,Z1127,Z1127⟩,⟨(R u117 Z1905 117),(R Z6334 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z7084,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4137 u32 32) u96 96),(R (R Z7763 u110 110) u111 111),(R u15 Z512 15)⟩,⟨Z1296,(R (R Z5596 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2083,(R Z6642 u111 111),Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R Z7198 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4583,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1419 u32 32),Z5759,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2248,Z6798,Z2248,Z2248⟩,⟨Z3211,Z7298,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3574,Z7474,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1729,Z6102,Z1729,Z1729⟩,⟨(R Z2505 u111 111),(R Z6979 u111 111),(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3762,(R Z7670 u111 111),(R u4 Z346 4)⟩,⟨Z1163,(R (R Z5433 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1948,Z6422,Z1948,Z1948⟩,⟨(R u53 Z2757 53),Z7122,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4303 u124 124),Z7818,(R u4 Z563 4)⟩,⟨Z1329,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1329,Z1329⟩,⟨Z2140,(R (R Z6690 u110 110) u111 111),Z2140,Z2140⟩,⟨(R u57 Z2955 57),Z7229,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4683 u114 114) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1473,(R Z5792 u120 120),Z1473,Z1473⟩,⟨(R Z2292 u124 124),(R Z6838 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7339 u110 110),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3603,Z7516,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z5301 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1790 u39 39),Z6186,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2662 u116 116),(R Z7027 u110 110),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z384,Z3830,(R Z7704 u64 64),Z384⟩,⟨Z1189,(R (R Z5496 u114 114) u124 124),Z1189,Z1189⟩,⟨(R u103 Z2004 103),(R Z6492 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2821 53),Z7152,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z618,(R (R Z4441 u32 32) u96 96),(R (R (R Z7850 u64 64) u110 110) u111 111),Z618⟩,⟨Z1358,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1358,Z1358⟩,⟨Z2182,Z6733,Z2182,Z2182⟩,⟨(R u57 Z3015 57),(R Z7247 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z864,(R (R Z5075 u32 32) u96 96),Z864,Z864⟩,⟨Z1507,Z5821,Z1507,Z1507⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6882 u64 64) u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3357,(R (R Z7392 u110 110) u111 111),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7429,(R u65 Z20 65)⟩,⟨Z941,(R Z5134 u120 120),Z941,Z941⟩,⟨(R u15 Z1567 15),Z5966,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2411 15),(R Z6914 u111 111),(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨(R u65 Z218 65),Z3692,Z7599,(R u65 Z218 65)⟩,⟨Z1114,(R (R Z5350 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u68 Z1848 68),Z6298,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z7067 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3878,Z7743,(R Z465 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5555 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u39 39),Z6582,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2927 57),(R Z7185 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4465 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1389,Z5680,Z1389,Z1389⟩,⟨Z2225,Z6779,Z2225,Z2225⟩,⟨Z3177,(R Z7279 u110 110),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3530,(R Z7452 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5222 u32 32) u96 96),Z970,Z970⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨(R Z2475 u64 64),(R Z6942 u110 110),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),Z3735,Z7646,(R Z304 u39 39)⟩,⟨Z1132,(R Z5399 u120 120),Z1132,Z1132⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6346 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2744 117),Z7101,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4167 u114 114),(R Z7786 u64 64),(R Z541 u79 79)⟩,⟨Z1304,(R (R Z5610 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u121 Z2112 121),(R Z6660 u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2943 121),Z7205,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4595,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1441 u96 96),Z5766,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2266,Z6806,Z2266,Z2266⟩,⟨(R Z3235 u64 64),(R Z7304 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3583,(R Z7479 u110 110),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z5279 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1738,Z6118,Z1738,Z1738⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3780,(R Z7675 u111 111),(R u4 Z353 4)⟩,⟨Z1167,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1167,Z1167⟩,⟨Z1954,(R Z6446 u64 64),Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7127 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4371 u32 32) u96 96),(R Z7826 u64 64),(R u68 Z577 68)⟩,⟨Z1335,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1335,Z1335⟩,⟨Z2149,(R (R Z6700 u64 64) u110 110),Z2149,Z2149⟩,⟨(R u121 Z2982 121),Z7233,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4704,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1479,(R Z5798 u120 120),Z1479,Z1479⟩,⟨Z2297,(R Z6855 u64 64),Z2297,Z2297⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7349 u110 110),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3633,(R Z7528 u111 111),(R u68 Z170 68)⟩,⟨Z1077,(R Z5308 u120 120),Z1077,Z1077⟩,⟨(R u103 Z1802 103),Z6202,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u52 Z2668 52),(R (R Z7033 u64 64) u110 110),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z395 1),Z3839,(R Z7709 u111 111),(R u1 Z395 1)⟩,⟨Z1205,(R Z5506 u124 124),Z1205,Z1205⟩,⟨(R u103 Z2013 103),Z6510,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7159 u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1367,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1367,Z1367⟩,⟨Z2186,Z6742,Z2186,Z2186⟩,⟨(R u121 Z3039 121),Z7251,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z888,(R Z5082 u114 114),Z888,Z888⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5836 u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2350,Z6889,Z2350,Z2350⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40584 ok40584)
