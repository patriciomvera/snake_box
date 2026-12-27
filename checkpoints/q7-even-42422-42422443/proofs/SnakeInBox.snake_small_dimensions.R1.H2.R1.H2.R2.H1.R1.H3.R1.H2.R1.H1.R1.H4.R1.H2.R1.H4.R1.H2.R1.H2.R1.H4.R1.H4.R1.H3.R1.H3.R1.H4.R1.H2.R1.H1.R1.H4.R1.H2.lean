import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s29122 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227927) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 981890283426496556) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1022399588314824718) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 8117315072439892623382) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 963875885453852724) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1022425977802244128) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 8191291205416773091360) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5570207763) (lf 810742499852582956) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651726) (lf 8412634134196832010298) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 1044959920737026108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 7969885257028256448574) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269907) (lf 1035940073541779532) (lf 1269907) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 1135026966555738188) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 7969714093854136991758) (lf 134705007206597) (lf 134705007206597)) (lf 7986798679))) (node (node (node (lf 1335435) (lf 3260709) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1135026964408254508) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1022405086275698708) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 7010483408616565243930) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 1144031965176578100) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1022438072698765348) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 8191210142822503530532) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980840614172431630340) (lf 837768495663366196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 8486484160886587736122) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125265038) (lf 1022438074980466758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 8560262142076933308496) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094669) (lf 1035944471454072916) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 8412679184486756958292) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 7969669061156398088212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072827))) (node (node (node (lf 188423) (lf 3260721) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 7896044228741662457902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 1022407285433204758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778329) (lf 7969741125347505913888) (lf 778329) (lf 778329))) (node (node (lf 11745239183) (lf 3424613) (lf 11745239183) (lf 11745239183)) (node (lf 103915460059277) (lf 119859653066806) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 1022420481317765168) (lf 14698504387) (lf 14698504387)) (node (lf 15638241481) (lf 8560262118987189125158) (lf 15638241481) (lf 15638241481))) (node (node (lf 10256777044238889312262) (lf 126452763508790) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 29140480991253) (lf 139651668508748) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 5903597691702104670220) (lf 6107603027) (lf 6107603027)) (lf 2056437)) (node (node (lf 846764701211852940) (lf 138553767010404) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115557187765) (lf 1135033564296691798) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076798002144061571222) (lf 6936804515414115024916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139))) (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 1035920284480454790) (lf 1144034163797213230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 1022420479841370138) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 7231970441589584003104) (lf 827491) (lf 827491))) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (node (lf 26941189316623) (lf 1035953265466703926) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1022435875017654328) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 7674737348549831868472) (lf 1958091) (lf 1958091))) (node (node (lf 10805780631) (lf 139650460065850) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 138553767493732) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 6936804511016068513804) (lf 51133264076821) (lf 51133264076821)) (lf 958565)) (node (node (lf 10403111055) (lf 1144009974406823980) (lf 10403111055) (lf 10403111055)) (node (lf 139100905971885) (lf 1022401787203895308) (lf 139100905971885) (lf 139100905971885)) (node (lf 119311240331416) (lf 8560262109091584475156) (lf 119311240331416) (lf 119311240331416)) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 1581217) (lf 139650863038508) (lf 1581217) (lf 1581217)) (node (lf 106115691389105) (lf 1022408384407977998) (lf 106115691389105) (lf 106115691389105)) (node (lf 139103053766861) (lf 7674674279463350894614) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 9597722763) (lf 3440973) (lf 9597722763) (lf 9597722763)) (node (lf 15637749925) (lf 138551351476276) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1130524463487221792) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 8191345248612301635616) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12013707411) (lf 954857687928700972) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 8486430117691059191866) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609573945543) (lf 972881979761164350) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927759) (lf 8191327250706466537534) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 139651667558407) (lf 12550627475) (lf 12550627475)) (node (lf 3825655861) (lf 1135033563625603148) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 7305739393590442262542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783959))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1144040760732860460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1022418280415428628) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 7969822186842263846938) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11610988683) (lf 3473751) (lf 11610988683) (lf 11610988683)) (node (lf 6862972516324592599178) (lf 1144039661758087220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1022418281623388198) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 8191327236412815376420) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147925139) (lf 954862082686615559) (lf 12147925139) (lf 12147925139)) (node (lf 7084346957107568115856) (lf 1135032462905999418) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5436465229) (lf 1022438075651555408) (lf 5436465229) (lf 5436465229)) (node (lf 15906709713) (lf 8560289168072744091736) (lf 15906709713) (lf 15906709713))) (node (node (lf 14832328845) (lf 139652204494855) (lf 14832328845) (lf 14832328845)) (node (lf 94905178115550791936065562) (lf 8486484175180238897236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 6936696429023057936404) (lf 119311441748119) (lf 119311441748119)) (lf 1139548161054703836))) (node (node (node (lf 1237127) (lf 3424565) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1144016571610906670) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377182403) (lf 1022420479572934678) (lf 125908377182403) (lf 125908377182403)) (node (lf 778273) (lf 7969786161343779700768) (lf 778273) (lf 778273))) (node (node (lf 13892968591) (lf 3359079) (lf 13892968591) (lf 13892968591)) (node (lf 130304812916909) (lf 17047224374) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 1022431476434206768) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007725) (lf 7231970454783723536440) (lf 1007725) (lf 1007725))) (node (node (lf 963853893275631750) (lf 17046741046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661720085) (lf 963886881375436884) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 7231790286609372577804) (lf 14430150867) (lf 14430150867)) (lf 2056439)) (node (node (lf 990895282450497676) (lf 139653278367751) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 1144039664308224090) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 8117396136133673811988) (lf 1777753) (lf 1777753)) (lf 3514795))) (node (node (node (lf 1646727) (lf 3195197) (lf 1646727) (lf 1646727)) (node (lf 2751782949) (lf 105565196304436) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 1022438072027676698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 8191201133424225517600) (lf 1876195) (lf 1876195))) (node (node (lf 14026940559) (lf 3473779) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169870) (lf 139653412601910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 990893081346408504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 8191291218610912624696) (lf 2056363) (lf 2056363))) (node (node (lf 14563877013) (lf 116561118535764) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 17047716032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 8560117989505461846028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852564533)) (node (node (lf 14966546575) (lf 8043591158634331406380) (lf 14966546575) (lf 14966546575)) (node (lf 1564735) (lf 1022413881831981068) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 6936696430122569564182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8412643133699505373228) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 1022424877082640398) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 8560117995003019984918) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403045515) (lf 3440975) (lf 10403045515) (lf 10403045515)) (node (lf 3154485291) (lf 8486430114392524308532) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1022413883442593828) (lf 7047094345) (lf 7047094345)) (node (lf 65427989127207) (lf 6936804524210208047140) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14161207443) (lf 139649520558124) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842846736) (lf 8412670162993851039802) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122609573945487) (lf 1022425980218163268) (lf 122609573945487) (lf 122609573945487)) (node (lf 2089199) (lf 8191327254005001420868) (lf 2089199) (lf 2089199))) (node (node (lf 12550627475) (lf 138552290631758) (lf 12550627475) (lf 12550627475)) (node (lf 106115288703145) (lf 1135024767666667598) (lf 106115288703145) (lf 106115288703145)) (node (lf 1761367) (lf 8117459183229922230286) (lf 1761367) (lf 1761367)) (lf 958569))) (node (node (node (lf 303109) (lf 3440941) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 1135006073821233198) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530236715075) (lf 1022425976996937748) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967038159) (lf 6936714450018637217824) (lf 14967038159) (lf 14967038159))) (node (node (lf 13758734477) (lf 3440987) (lf 13758734477) (lf 13758734477)) (node (lf 33538393350157) (lf 105565598990390) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521035) (lf 1022425978204897318) (lf 6107521035) (lf 6107521035)) (node (lf 7047274597) (lf 8117396146029278461990) (lf 7047274597) (lf 7047274597))) (node (node (lf 14295441557) (lf 138550545784884) (lf 14295441557) (lf 14295441557)) (node (lf 3691405347) (lf 139654889685050) (lf 3691405347) (lf 3691405347)) (node (lf 114912858316945) (lf 1022438076188426328) (lf 114912858316945) (lf 114912858316945)) (lf 130857723297968)) (node (node (lf 14832378005) (lf 1035945571099918422) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 1144039663905570900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804250415303) (lf 7969714097152671875092) (lf 135804250415303) (lf 135804250415303)) (lf 9335178535360133824700))) (node (node (node (lf 598023) (lf 3424567) (lf 598023) (lf 598023)) (node (lf 88858040197222780681601030) (lf 138551351427118) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 1022435872735952918) (lf 125908377247941) (lf 125908377247941)) (node (lf 761937) (lf 7231952427191074488352) (lf 761937) (lf 761937))) (node (node (lf 2214731791) (lf 3506535) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488486564) (lf 138552290164790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1022439173015715888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811083) (lf 8191201146618365050936) (lf 811083) (lf 811083))) (node (node (lf 3825410071) (lf 927843786745823290) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 138552693751892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 6789095450437302304780) (lf 14698602707) (lf 14698602707)) (lf 2056419)) (node (node (lf 12819112091) (lf 139653412855910) (lf 12819112091) (lf 12819112091)) (node (lf 16980091067) (lf 1135033565236215908) (lf 16980091067) (lf 16980091067)) (node (lf 729173) (lf 7969840197942238478356) (lf 729173) (lf 729173)) (lf 3227913))) (node (node (node (lf 1646725) (lf 3547567) (lf 1646725) (lf 1646725)) (node (lf 3288670245) (lf 864793395116589108) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 1022408385615937568) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 7969849211738563002400) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 105015240155303) (lf 954868686601748538) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1022424880169648188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 8560289150480558047288) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 125357211574372) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 8412670172889455689804) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330785989) (lf 7674512145478718750734) (lf 121510330785989) (lf 121510330785989)) (lf 16980549813)) (node (node (lf 14966841495) (lf 105564659433516) (lf 14966841495) (lf 14966841495)) (node (lf 12953575611) (lf 1022424876948422668) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956933029675162) (lf 7674566193072293806102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3457315) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 1135023665873322028) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305052832) (lf 1022438071222370318) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1826911) (lf 7969930271034297679894) (lf 1826911) (lf 1826911))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234467) (lf 8412670159695316156468) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 1022424878559035428) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 8117396144929766834212) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1220629) (lf 138550143148078) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 8043744288718243676218) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092566125297862) (lf 1022439174357893188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 8191327255104513048646) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797013) (lf 981901275925528660) (lf 10805797013) (lf 10805797013)) (node (lf 105565532881048) (lf 1135032464248176718) (lf 105565532881048) (lf 105565532881048)) (node (lf 48934106488855) (lf 8191345238716696985614) (lf 48934106488855) (lf 48934106488855)) (lf 729145))) (node (node (node (lf 1351813) (lf 3457327) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 864793394713935918) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 1022439171136667668) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376104025) (lf 6789149504627947126816) (lf 6376104025) (lf 6376104025))) (node (node (lf 9961593089371192508422) (lf 3318163) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 90673421238057828838834188) (lf 112163071557686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022438072832983078) (lf 13758980235) (lf 13758980235)) (node (lf 15638257893) (lf 7969885243834116915238) (lf 15638257893) (lf 15638257893))) (node (node (lf 1237015) (lf 113258623778870) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 981896881838440524) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1044959922616074328) (lf 14027432081) (lf 14027432081)) (lf 129757943038128)) (node (node (lf 12684796045) (lf 138553095938138) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 1135026967226826838) (lf 1548349) (lf 1548349)) (node (lf 135804653068439) (lf 7231862348601457147924) (lf 135804653068439) (lf 135804653068439)) (lf 1148555360443547838))) (node (node (node (lf 598033) (lf 3227961) (lf 598033) (lf 598033)) (node (lf 127005338443943) (lf 1135020367472607278) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 1022405086678351898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 5973352481) (lf 8117396142730743578656) (lf 5973352481) (lf 5973352481))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 138552827101238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301387) (lf 1022424879901212728) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 8117423177522647384120) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 1026940574693621850) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 7674566187574735667212) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 14966595735) (lf 17047715847) (lf 14966595735) (lf 14966595735)) (node (lf 12953559213) (lf 124807724097604) (lf 12953559213) (lf 12953559213)) (node (lf 977398781112287384) (lf 8191210134026410508308) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178765))) (node (node (node (lf 1384601) (lf 3293509) (lf 1384601) (lf 1384601)) (node (lf 7046832169) (lf 1144016572013559860) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 1022420480244023328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 7674728328156437577760) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 1035933479894564922) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 1022435875286089788) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941709) (lf 7969930291925018607676) (lf 1941709) (lf 1941709))) (node (node (lf 1270046982567772170) (lf 16913006727) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 65425170161703) (lf 1135024767532449868) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510599237781) (lf 6493974567954688507918) (lf 121510599237781) (lf 121510599237781)) (lf 2023543)) (node (node (lf 999903581619568790) (lf 864793394579718188) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 17114341567) (lf 1022438071088152588) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 8560009908611962896406) (lf 1810525) (lf 1810525)) (lf 3293461))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 155659) (lf 155659)) (node (lf 158331889188880) (lf 1026926279700283436) (lf 158331889188880) (lf 158331889188880)) (node (lf 1144019871287689390) (lf 1022401787338113038) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 121510733455565) (lf 6936804516513626652694) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 15637749927) (lf 981890283963367476) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1022431475360464928) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 8560226086891635212320) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 810742494416699399) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 1135019268766269498) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 1022424880303865918) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 7969930293024530235454) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269899) (lf 138552156414028) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1144034165810479180) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 8117288046444081840142) (lf 121510330671253) (lf 121510330671253)) (lf 7986798647))) (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1144034163662995500) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 1022407285298987028) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099727) (lf 7674566195271317061658) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 1135026964945125428) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 1022439172210409508) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 7969876235535350530084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981059645083369476) (lf 105565196951604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879686289) (lf 1135026965347778618) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 1022439174492110918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040927441) (lf 8191345275000580702288) (lf 16040927441) (lf 16040927441))) (node (node (lf 12684845205) (lf 138552693268564) (lf 12684845205) (lf 12684845205)) (node (lf 34638710399003) (lf 1135024768069320788) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038389123694614) (lf 6051252713483388846100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089211))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 8043618181331607306286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853827) (lf 1022408384944848918) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376071201) (lf 8191102054232423186464) (lf 6376071201) (lf 6376071201))) (node (node (lf 13892722831) (lf 3457381) (lf 13892722831) (lf 13892722831)) (node (lf 103915728511141) (lf 125357211287606) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 1022421580829409328) (lf 14698504331) (lf 14698504331)) (node (lf 15638241449) (lf 8117396151526836600880) (lf 15638241449) (lf 15638241449))) (node (node (lf 118207768879251) (lf 126452897726518) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286629) (lf 954876383585796174) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933395) (lf 6493893502061884063756) (lf 5704933395) (lf 5704933395)) (lf 2007267)) (node (node (lf 990879889287708812) (lf 138553767026788) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115557187757) (lf 139654889914454) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076770979996205891734) (lf 7231952420594004721684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907))) (node (node (node (lf 1187975) (lf 3473723) (lf 1187975) (lf 1187975)) (node (lf 1035923583082487942) (lf 1144039661355434030) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 1022424877887946778) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 7674692299359418548256) (lf 843875) (lf 843875))) (node (node (lf 9731956877) (lf 3359091) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994319) (lf 138553766740022) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 972878682836893752) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 7969885253729721565240) (lf 1958059) (lf 1958059))) (node (node (lf 12416393367) (lf 139650460082234) (lf 12416393367) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 139653279121508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 7674674273965792755724) (lf 48933972254741) (lf 48933972254741)) (lf 958549)) (node (node (lf 12819062935) (lf 864790096044785708) (lf 12819062935) (lf 12819062935)) (node (lf 16980091061) (lf 1022405085738827788) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 6051252714582900473878) (lf 1794139) (lf 1794139)) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 12953329817) (lf 8412634126500250615852) (lf 12953329817) (lf 12953329817)) (node (lf 106115691323553) (lf 1022413881966198798) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 7969822184643240591382) (lf 14832853197) (lf 14832853197))) (node (node (lf 10403029131) (lf 3457357) (lf 10403029131) (lf 10403029131)) (node (lf 12416589993) (lf 139650863104052) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1022439171941974048) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 7674593222366639472676) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161191059) (lf 963864887317676076) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365777) (lf 1135020368277913658) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967751) (lf 1022435875420307518) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 7969930296323065118788) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 139651668041804) (lf 12550627467) (lf 12550627467)) (node (lf 3825655833) (lf 139654889832524) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 7674674275065304383502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 139654889570348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1022420479438716948) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 8560117997202043240474) (lf 14967070927) (lf 14967070927))) (node (node (lf 13758472331) (lf 3490135) (lf 13758472331) (lf 13758472331)) (node (lf 1417261) (lf 1135033562014990388) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1022420480646676518) (lf 5302231115) (lf 5302231115)) (node (lf 9076843046387410583718) (lf 7969786164642314584102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14295408787) (lf 954862086109429812) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 1144039662160740410) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 1022439175163199568) (lf 44535523155985) (lf 44535523155985)) (lf 15906513073)) (node (node (lf 14832607387) (lf 139652204912724) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124557991190806554) (lf 1135026967092609108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881991) (lf 7010483405318030360596) (lf 122610110881991) (lf 122610110881991)) (lf 1139548161054703804))) (node (node (node (lf 1368199) (lf 3473717) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 918839888777412654) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1022424877619511318) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241853521) (lf 8117360113933724549152) (lf 6241853521) (lf 6241853521))) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130304007577741) (lf 963882476215304246) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 972874283179769904) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 7674692312553558081592) (lf 892971) (lf 892971))) (node (node (lf 1253401) (lf 17046757430) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 981901279884951636) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698586323) (lf 7674512144379207122956) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 990895282853150860) (lf 139653278654564) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100906021045) (lf 1135033564565127258) (lf 139100906021045) (lf 139100906021045)) (node (lf 5973401685) (lf 8560117993903508357140) (lf 5973401685) (lf 5973401685)) (lf 3383707))) (node (node (node (lf 1187973) (lf 3244349) (lf 1187973) (lf 1187973)) (node (lf 3288670247) (lf 1035926877187260468) (lf 3288670247) (lf 3288670247)) (node (lf 113812943986883) (lf 1022439171539320858) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892579) (lf 7231979448788838760480) (lf 1892579) (lf 1892579))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 17047715894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 1022439173552586808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 8560226100085774745656) (lf 1663147) (lf 1663147))) (node (node (lf 12416458905) (lf 116561118552148) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 1135020369485873228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237843) (lf 8117540246923703418892) (lf 121510599237843) (lf 121510599237843)) (lf 7852433461)) (node (node (lf 14966841499) (lf 8412526040109193527340) (lf 14966841499) (lf 14966841499)) (node (lf 34638576148527) (lf 1022418279878557708) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825607806998102042) (lf 7010483406417541988374) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 1135020367338389548) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 1022425976594284558) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16980353237) (lf 7010609507207108591638) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3457359) (lf 11476787339) (lf 11476787339)) (node (lf 3959791659) (lf 1135020367875260468) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1022418281489170468) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 7231952429390097743908) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 95666571755566) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227708629008) (lf 8486457139288823463994) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131405666967695) (lf 1022431477776384068) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958095) (lf 8560262135479863541828) (lf 1958095) (lf 1958095))) (node (node (lf 14698111123) (lf 139651802259534) (lf 14698111123) (lf 14698111123)) (node (lf 106115288703129) (lf 1144031966921408590) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106587159) (lf 8117504219226196017166) (lf 48934106587159) (lf 48934106587159)) (lf 958553))) (node (node (node (lf 565253) (lf 3457325) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 1144013273075974190) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1022431474555158548) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587351) (lf 7010501426313609642016) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124849165) (lf 1035930175722176566) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1022431475763118118) (lf 13893214411) (lf 13893214411)) (node (lf 7047274569) (lf 7305766428382346068006) (lf 7047274569) (lf 7047274569))) (node (node (lf 117110136316053) (lf 139650057412660) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 927853686309896268) (lf 12550840499) (lf 12550840499)) (node (lf 14027448521) (lf 1130524467245318232) (lf 14027448521) (lf 14027448521)) (lf 1071986469257216176)) (node (node (lf 12684894349) (lf 138552827502678) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150619963546) (lf 1135033564162474068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441649815) (lf 8117288049742616723476) (lf 119311441649815) (lf 119311441649815)) (lf 140204310257855))) (node (node (node (lf 598021) (lf 3473719) (lf 598021) (lf 598021)) (node (lf 88859811084653856798556166) (lf 139650863054894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 1022438071759241238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241787937) (lf 7305739403486046912544) (lf 6241787937) (lf 6241787937))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 981901273039798326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1044959919931719728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 8560136028093227171896) (lf 811051) (lf 811051))) (node (node (lf 5972893719) (lf 927843786880041018) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 139652205379668) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 6493974566855176880140) (lf 14430134467) (lf 14430134467)) (lf 2056403)) (node (node (lf 14966595739) (lf 139653412872294) (lf 14966595739) (lf 14966595739)) (node (lf 106115557138605) (lf 1144040764490956900) (lf 106115557138605) (lf 106115557138605)) (node (lf 119311441764553) (lf 8560136008302017871892) (lf 119311441764553) (lf 119311441764553)) (lf 3260681))) (node (node (node (lf 1253521) (lf 3195205) (lf 1253521) (lf 1253521)) (node (lf 3825541157) (lf 7822257255745224917044) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 747685507328426016) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930430971973) (lf 8117423164328507850784) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 97318524477583) (lf 963875885856505914) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1022425979681292348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 7305766440476973973564) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269787) (lf 126456723185766) (lf 1269787) (lf 1269787)) (node (lf 65425170178103) (lf 8486457149184428113996) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510330785941) (lf 5903633721598635327502) (lf 121510330785941) (lf 121510330785941)) (lf 16443547861)) (node (node (lf 14966841487) (lf 1026915279751790636) (lf 14966841487) (lf 14966841487)) (node (lf 140200686117051) (lf 1022425976460066828) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956933029609626) (lf 7969714098252183502870) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 1144030865128063020) (lf 12013838499) (lf 12013838499)) (node (lf 869299194036617376) (lf 1022439170734014478) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376087639) (lf 8191291199919214952470) (lf 6376087639) (lf 6376087639))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 1135023666410192948) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 1022425978070679588) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 7231970443788607258660) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 139649654759470) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 8412679170193105797178) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 1044959921273897028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 8191345269503022563398) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805797005) (lf 981901276059746388) (lf 10805797005) (lf 10805797005)) (node (lf 101716906541208) (lf 1135033563759820878) (lf 101716906541208) (lf 101716906541208)) (node (lf 47834326425623) (lf 5903633724897170210836) (lf 47834326425623) (lf 47834326425623)) (lf 13872483031964266987576))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 7527109347266800336942) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 1044959918052671508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778333) (lf 7010510433512864399392) (lf 778333) (lf 778333))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511147) (lf 113262583201846) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 1022439172344627238) (lf 13893198019) (lf 13893198019)) (node (lf 128108608659625) (lf 7969930279830390702118) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10256632912558071889926) (lf 116557158711350) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550824083) (lf 1026932878112227404) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1022439175968505948) (lf 941365585509941392) (lf 941365585509941392)) (lf 811059)) (node (node (lf 14832279693) (lf 139652607565914) (lf 14832279693) (lf 14832279693)) (node (lf 33539064504365) (lf 1144034166481567830) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804116066455) (lf 7674584206371291693076) (lf 135804116066455) (lf 135804116066455)) (lf 1148555359906676926))) (node (node (node (lf 598041) (lf 3309881) (lf 598041) (lf 598041)) (node (lf 127005338427555) (lf 8043735274921919152174) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670172896167501956) (lf 1022407285701640218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 729121) (lf 8191183119025716002848) (lf 729121) (lf 729121))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 1035947767908483126) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1022425979412856888) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 8191210153817619808312) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 1035930177802911802) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 1035947773948379226) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 8117288045344570212364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1728691)) (node (node (lf 12819112079) (lf 17047715975) (lf 12819112079) (lf 12819112079)) (node (lf 139101174472877) (lf 1022395190134030348) (lf 139101174472877) (lf 139101174472877)) (node (lf 119311374647448) (lf 7969930269934786052116) (lf 119311374647448) (lf 119311374647448)) (lf 3195149))) (node (node (node (lf 1646745) (lf 3342661) (lf 1646745) (lf 1646745)) (node (lf 7046897705) (lf 918839889180065844) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 1022421579755667488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 7674737335355692335136) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 138551351525434) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 1130522266342981692) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941677) (lf 8191291220809935880252) (lf 1941677) (lf 1941677))) (node (node (lf 1270064574753816586) (lf 17047224453) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 93696104730989123407855654) (lf 1144031966787190860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 6789122473134578204686) (lf 134704738771141) (lf 134704738771141)) (lf 974951)) (node (node (lf 999903581619568782) (lf 7822257251347178405932) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12819325103) (lf 1022439170599796748) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 6789140491931134230550) (lf 6241869909) (lf 6241869909)) (lf 3326229))))) (node (node (node (node (node (lf 286731) (lf 3293463) (lf 286731) (lf 286731)) (node (lf 1319065) (lf 1035933478955040812) (lf 1319065) (lf 1319065)) (node (lf 106115691421881) (lf 1022405085873045518) (lf 106115691421881) (lf 106115691421881)) (node (lf 139103053766869) (lf 7231952421693516349462) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1812045835) (lf 3342663) (lf 1812045835) (lf 1812045835)) (node (lf 11879653541) (lf 1026926280237154356) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1022435873407041568) (lf 5973286983) (lf 5973286983)) (node (lf 130307497435301) (lf 8117540257918819696672) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10134659219) (lf 810742499986800684) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 1144026468021010490) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945547) (lf 1022425979815510078) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484269) (lf 8560226103384309628990) (lf 16980484269) (lf 16980484269))) (node (node (lf 1532059) (lf 139651667558405) (lf 1532059) (lf 1532059)) (node (lf 31339772813353) (lf 1135032464113958988) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 7305658328797149446158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1022408384810631188) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 8117288053041151606810) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550758563) (lf 1144034164199866420) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 1044959919126413348) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 8560226089090658467876) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182981059645284720644) (lf 927840488345157684) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953460905) (lf 1144034164602519610) (lf 12953460905) (lf 12953460905)) (node (lf 1712209) (lf 1044959921408114758) (lf 1712209) (lf 1712209)) (node (lf 16040927409) (lf 8191345279398627213400) (lf 16040927409) (lf 16040927409))) (node (node (lf 14832328853) (lf 138552693284948) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550665770) (lf 1144031967324061780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 6125039689778361270292) (lf 122610110882003) (lf 122610110882003)) (lf 2056411))) (node (node (node (lf 581639) (lf 3375413) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 8412553062806469427246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289283) (lf 1022413882503069718) (lf 117111747289283) (lf 117111747289283)) (node (lf 778321) (lf 8560036935707285307424) (lf 778321) (lf 778321))) (node (node (lf 11745222795) (lf 3506533) (lf 11745222795) (lf 11745222795)) (node (lf 97318390243469) (lf 126456722931766) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 1022424879364341808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1049465172316979368) (lf 8117540266714912718896) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14429659287) (lf 16912523318) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286613) (lf 138552291098702) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 7674485122781442850828) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 990895282853200020) (lf 139653278367749) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953559227) (lf 8486529214475047567450) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002144061472918) (lf 7674674278363839266836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675))) (node (node (node (lf 1253511) (lf 3506491) (lf 1253511) (lf 1253511)) (node (lf 1035923583015338118) (lf 1135033561612337198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 1022425977399590938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 7969840204539308245024) (lf 811075) (lf 811075))) (node (node (lf 10805715087) (lf 3391859) (lf 10805715087) (lf 10805715087)) (node (lf 34637770711055) (lf 139653278367798) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 990893079735795768) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 8191246182614638837816) (lf 1859787) (lf 1859787))) (node (node (lf 14563877015) (lf 112163072024652) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 138553901711462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 7969822179145682452492) (lf 51132995510293) (lf 51132995510293)) (lf 958517)) (node (node (lf 14966546583) (lf 7527082324569524437036) (lf 14966546583) (lf 14966546583)) (node (lf 16980091053) (lf 1022407284762116108) (lf 16980091053) (lf 16980091053)) (node (lf 52233044189211) (lf 6125039690877872898070) (lf 52233044189211) (lf 52233044189211)) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 1135019267826745388) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171377) (lf 1022418280012775438) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353243) (lf 8117396137233185439766) (lf 16980353243) (lf 16980353243))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 15637815465) (lf 1135019268363616308) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1044959918857977888) (lf 7047028805) (lf 7047028805)) (node (lf 9003074083391570215076) (lf 8560036937906308562980) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403111059) (lf 138550008913964) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 7896161328929044070458) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858267791) (lf 1022438074443595838) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 8560226106682844512324) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111115) (lf 954876379626373198) (lf 14698111115) (lf 14698111115)) (node (lf 3825639449) (lf 8486457150283939741774) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 7969822180245194080270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139654554501334))) (node (node (node (lf 106501) (lf 3309863) (lf 106501) (lf 106501)) (node (lf 88255274414894044227608580) (lf 864790096179003438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 1022421578950361108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 8117540254620284813338) (lf 17114587355) (lf 17114587355))) (node (node (lf 11611021453) (lf 3359067) (lf 11611021453) (lf 11611021453)) (node (lf 33538393350181) (lf 1144040761269731380) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1022421580158320678) (lf 6107537483) (lf 6107537483)) (node (lf 9076870067985174806694) (lf 7674674288259443916838) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283283) (lf 963869285364187188) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 1135033562417643578) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1044959922079203408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 15638077617)) (node (node (lf 10805747853) (lf 981902375571374166) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276715) (lf 1144034166347350100) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653084887) (lf 7305631310497920057364) (lf 135804653084887) (lf 135804653084887)) (lf 1139548161054572732))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 954868685796442158) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840344261) (lf 1022425977131155478) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 6936804522011184791584) (lf 761945) (lf 761945))) (node (node (lf 1187857) (lf 3424615) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 138552155930678) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 1022435874480783408) (lf 51132727140365) (lf 51132727140365)) (node (lf 909411) (lf 7969840217733447778360) (lf 909411) (lf 909411))) (node (node (lf 1677910037) (lf 105565599604794) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 1026937276158738516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 5903633720499123699724) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 10805797015) (lf 138553901228134) (lf 10805797015) (lf 10805797015)) (node (lf 12685107373) (lf 1144040763819868250) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 7010609506107596963860) (lf 5973401685) (lf 5973401685)) (lf 3178761))) (node (node (node (lf 1253509) (lf 3309887) (lf 1253509) (lf 1253509)) (node (lf 3825541159) (lf 138550545137716) (lf 3825541159) (lf 3825541159)) (node (lf 118211393167559) (lf 1044959918455324698) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859779) (lf 7305766425083811184672) (lf 1859779) (lf 1859779))) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510375) (lf 918839889582719034) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 1044959920468590648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 8117540271112959230008) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563942553) (lf 117660630179926) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 1144027568740614220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 8560262104693537964044) (lf 119311307530437) (lf 119311307530437)) (lf 16980549861)) (node (node (lf 12819030159) (lf 8486313016404165951532) (lf 12819030159) (lf 12819030159)) (node (lf 1432179320012849198) (lf 1022420478901846028) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610379350171) (lf 7231844335302459260950) (lf 122610379350171) (lf 122610379350171)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 87650737709102135901454371) (lf 7896161321232462676012) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 869299194305118384) (lf 1022431474152505358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980353229) (lf 7674701301061115166742) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3490127) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 1144027567130001460) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 1022420480512458788) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 7674674287159932289060) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161240211) (lf 105564794298414) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1135023666812846138) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609439695047) (lf 1022435875822960708) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958063) (lf 8191345268403510935620) (lf 1958063) (lf 1958063))) (node (node (lf 14698111115) (lf 963886877416013908) (lf 14698111115) (lf 14698111115)) (node (lf 864792845361676440) (lf 1135026966689955918) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 52232775721031) (lf 8117540248023215046670) (lf 52232775721031) (lf 52232775721031)) (lf 860249))) (node (node (node (lf 1155205) (lf 3522861) (lf 1155205) (lf 1155205)) (node (lf 125905692565667) (lf 105564793651246) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1022435872601735188) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587343) (lf 7674584212968361459744) (lf 17114587343) (lf 17114587343))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 138550947823670) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022435873809694758) (lf 13758980291) (lf 13758980291)) (node (lf 7047258185) (lf 7674701309857208188966) (lf 7047258185) (lf 7047258185))) (node (node (lf 14295670933) (lf 139650057429044) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 954875284074168396) (lf 12148170915) (lf 12148170915)) (node (lf 14027448465) (lf 999917871176597592) (lf 14027448465) (lf 14027448465)) (lf 130857723101360)) (node (node (lf 14832377997) (lf 139652339130454) (lf 14832377997) (lf 14832377997)) (node (lf 9224218816401005428890) (lf 1144040763417215060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631495) (lf 8560009907512451268628) (lf 122609976631495) (lf 122609976631495)) (lf 1148555360443678942))) (node (node (node (lf 204817) (lf 3522871) (lf 204817) (lf 204817)) (node (lf 88859811120682653817520134) (lf 7600977388355065577518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1022439171270885398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761889) (lf 7674674284960909033504) (lf 761889) (lf 761889))) (node (node (lf 5435957263) (lf 3391851) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488486540) (lf 138552692867126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 1022420481854636088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 7674701319752812838968) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 954865384510095418) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 1035945574925123670) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 6936696424625011425292) (lf 14430134419) (lf 14430134419)) (lf 2056371)) (node (node (lf 10805764239) (lf 17047715845) (lf 10805764239) (lf 10805764239)) (node (lf 12953559221) (lf 139654890029156) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764505) (lf 7231979442191768993812) (lf 119311441764505) (lf 119311441764505)) (lf 3293449))) (node (node (node (lf 1384593) (lf 3227973) (lf 1384593) (lf 1384593)) (node (lf 7046766629) (lf 8486340042399976734772) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1022413883174158368) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 8191210140623480274976) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155279) (lf 981890284366020666) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 1022431477239513148) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 7969849227131725791292) (lf 1941733) (lf 1941733))) (node (node (lf 50031738707987) (lf 126456723202150) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 1135023668020805708) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 7305586271203111387150) (lf 121510599237829) (lf 121510599237829)) (lf 16443547829)) (node (node (lf 855771900466610318) (lf 138550008266796) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12953575599) (lf 1022431474018287628) (lf 12953575599) (lf 12953575599)) (node (lf 9224362949183415074970) (lf 8117288050842128351254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8412679162496524402732) (lf 11476983971) (lf 11476983971)) (node (lf 869298094524989600) (lf 1044959917650018318) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6376087631) (lf 8191327228716233981974) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217707533) (lf 3391829) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234443) (lf 1144030865664933940) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 1022431475628900388) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288199) (lf 7674692301558441803812) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10182836929063844724740) (lf 139649654775854) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 8486466146488078221370) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 1022431477910601798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 8117540284307098763344) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684894363) (lf 1026937272199315540) (lf 12684894363) (lf 12684894363)) (node (lf 105565532782744) (lf 139654889848910) (lf 105565532782744) (lf 105565532782744)) (node (lf 52232641372183) (lf 7010438369321756573716) (lf 52232641372183) (lf 52232641372183)) (lf 1007707))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 7600896323561772761134) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 1022401787874983958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376103969) (lf 7305658338692754096160) (lf 6376103969) (lf 6376103969))) (node (node (lf 9961593105863934074886) (lf 3375461) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318390292621) (lf 116561118134326) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 1044959919260631078) (lf 14698537163) (lf 14698537163)) (node (lf 15638257865) (lf 8191291208715307974694) (lf 15638257865) (lf 15638257865))) (node (node (lf 10256777027746147745798) (lf 117656670355510) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 837768498751226002) (lf 1035940077366984780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 1044959922884509788) (lf 1728595) (lf 1728595)) (lf 111830139851395718072385586)) (node (node (lf 14832607381) (lf 1035953267547095140) (lf 14832607381) (lf 14832607381)) (node (lf 1423171021246464044) (lf 8486529212276024311894) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076798002144061571270) (lf 7969732111551181389844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9408965512754617893054))) (node (node (node (lf 598057) (lf 3359035) (lf 598057) (lf 598057)) (node (lf 783718705347707014) (lf 1135024765519183918) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 1022408385213284378) (lf 1630279) (lf 1630279)) (node (lf 663585) (lf 8560118000500578123808) (lf 663585) (lf 663585))) (node (node (lf 3288604689) (lf 3539307) (lf 3288604689) (lf 3288604689)) (node (lf 26941189349391) (lf 138553095569462) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 1022431476971077688) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 7969876246530466807864) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 138550948438074) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 138553096405082) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 7231862344203410636812) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450)) (node (node (lf 14966595727) (lf 864786797509853228) (lf 14966595727) (lf 14966595727)) (node (lf 16980123837) (lf 1022398488668962828) (lf 16980123837) (lf 16980123837)) (node (lf 977398781112287384) (lf 8560226080294565445652) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244301))) (node (node (node (lf 1646761) (lf 3162439) (lf 1646761) (lf 1646761)) (node (lf 11342766245) (lf 927847088434823220) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 1130507970812559392) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 7969930276531855818784) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 139650863153210) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 1022438074309378108) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 8117540273311982485564) (lf 16980484325) (lf 16980484325))) (node (node (lf 1270064576834265106) (lf 17047224455) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 93696104730989123407855638) (lf 8412697194487219961932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 7010483402019495477262) (lf 119311307415701) (lf 119311307415701)) (lf 974935)) (node (node (lf 999903581619536014) (lf 1144016571476688940) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 140200551866543) (lf 1044959917515800588) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241869901) (lf 7305658333195195957270) (lf 6241869901) (lf 6241869901)) (lf 3162391))))) (node (node (node (node (node (lf 548875) (lf 3326231) (lf 548875) (lf 548875)) (node (lf 1319057) (lf 138551351410732) (lf 1319057) (lf 1319057)) (node (lf 106115691421873) (lf 1022407284896333838) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853205) (lf 7305739397988488773654) (lf 14832853205) (lf 14832853205))) (node (node (lf 1812062219) (lf 3375437) (lf 1812062219) (lf 1812062219)) (node (lf 12416524453) (lf 1035933479491911732) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1022438072430329888) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 8191327234213792120864) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403094675) (lf 105564660080684) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8043708259921224646714) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1022431477373730878) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 8117540274411494113342) (lf 15906480301) (lf 15906480301))) (node (node (lf 1794203) (lf 139651668025420) (lf 1794203) (lf 1794203)) (node (lf 31339772813337) (lf 1144039663368699980) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 7969741115451901263886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783975))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1144039661221216300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1022413882368851988) (lf 13624713411) (lf 13624713411)) (node (lf 14967070935) (lf 6936804518712649908250) (lf 14967070935) (lf 14967070935))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550758539) (lf 8486529193584326639668) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 1022413883576811558) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 8117540260117842952228) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10268876947) (lf 954862085975212084) (lf 10268876947) (lf 10268876947)) (node (lf 12953460881) (lf 8486529196882861523002) (lf 12953460881) (lf 12953460881)) (node (lf 44535523156041) (lf 1022435876628267088) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040730801) (lf 8560280160873489334360) (lf 16040730801) (lf 16040730801))) (node (node (lf 12684845197) (lf 139652204896340) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550600218) (lf 8412697198885266473044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748167) (lf 6789122476433113088020) (lf 119311441748167) (lf 119311441748167)) (lf 2056379))) (node (node (node (lf 1171591) (lf 3391797) (lf 1171591) (lf 1171591)) (node (lf 8412526040113556504708) (lf 1135009372356165678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 1022418280549646358) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376005665) (lf 7010555469509138186272) (lf 6376005665) (lf 6376005665))) (node (node (lf 13892706443) (lf 3539301) (lf 13892706443) (lf 13892706443)) (node (lf 103915728511117) (lf 16913006646) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1022425978875985968) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 8191327243009885143088) (lf 893027) (lf 893027))) (node (node (lf 14429642899) (lf 16912539702) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 139651802726478) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 6789068428839538032652) (lf 5839151123) (lf 5839151123)) (lf 2007219)) (node (node (lf 990895282853200012) (lf 139653278638180) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139101174472891) (lf 1135032465053483098) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076798001593970114710) (lf 7969822183543728963604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443))) (node (node (node (lf 1384583) (lf 3522875) (lf 1384583) (lf 1384583)) (node (lf 1384489) (lf 139654889586734) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1022431474957811738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 8117414157129253093408) (lf 811043) (lf 811043))) (node (node (lf 11879456911) (lf 3424627) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 138553900974134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1022438074040942648) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 7969930289725995352120) (lf 1859755) (lf 1859755))) (node (node (lf 12416393365) (lf 113262583668814) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 139653413339238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 8191183108030599725068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852564565)) (node (node (lf 12819062927) (lf 7822230229749414133804) (lf 12819062927) (lf 12819062927)) (node (lf 9298023808194401697964) (lf 1022408384273760268) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 104576584825608357357961290) (lf 6789122477532624715798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535)))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 1144026467081486380) (lf 12953329809) (lf 12953329809)) (node (lf 106115557171361) (lf 1022420479036063758) (lf 106115557171361) (lf 106115557171361)) (node (lf 139103053717709) (lf 8191183113528157863958) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13624254603) (lf 3408207) (lf 13624254603) (lf 13624254603)) (node (lf 15637881001) (lf 1144026467618357300) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1022408385884373028) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 8117360116132747804708) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 139649520541740) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 8043735281518988918842) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131406606508239) (lf 1044959920871243838) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958119) (lf 8117540277710028996676) (lf 1958119) (lf 1958119))) (node (node (lf 14698373275) (lf 1035941173053407310) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 1135023668155023438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002018649834291348) (lf 8191183109130111352846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986815033))) (node (node (node (lf 172037) (lf 3375405) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 8412526041208705155118) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 1022424877485293588) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 6789140497428692369440) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13758505101) (lf 3391835) (lf 13758505101) (lf 13758505101)) (node (lf 26941055082509) (lf 139654889635892) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1022424878693253158) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 7969822193439333613606) (lf 1908841) (lf 1908841))) (node (node (lf 12147957909) (lf 1035926879402246196) (lf 12147957909) (lf 12147957909)) (node (lf 3959873587) (lf 1144040761672384570) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 990910671921840216) (lf 14027448525) (lf 14027448525)) (lf 130857723298000)) (node (node (lf 12684894357) (lf 1026938371845161046) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 1135032464650829908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881943) (lf 7674566191972782178324) (lf 122610110881943) (lf 122610110881943)) (lf 1139548160517701820))) (node (node (node (lf 139271) (lf 3408183) (lf 139271) (lf 139271)) (node (lf 56628540203047) (lf 963875885051199534) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 1022431474689376278) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241853473) (lf 7010591498306157215776) (lf 6241853473) (lf 6241853473))) (node (node (lf 1140973581) (lf 3457383) (lf 1140973581) (lf 1140973581)) (node (lf 6936768500368374268044) (lf 139651667558454) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 1022438073504071728) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 8117414170323392626744) (lf 909355) (lf 909355))) (node (node (lf 2214797335) (lf 105565599621178) (lf 2214797335) (lf 2214797335)) (node (lf 93091568007182266614972436) (lf 1035944475413495892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916691) (lf 6789077436038792790028) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 10805797007) (lf 138553901244518) (lf 10805797007) (lf 10805797007)) (node (lf 139100906021037) (lf 139654889947226) (lf 139100906021037) (lf 139100906021037)) (node (lf 729175) (lf 7674692292762348781588) (lf 729175) (lf 729175)) (lf 3211529))) (node (node (node (lf 1384581) (lf 3350935) (lf 1384581) (lf 1384581)) (node (lf 7046766631) (lf 139650056765492) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 1022407286104293408) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 7674701306558673305632) (lf 1859747) (lf 1859747))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 97318524510351) (lf 927847088837476410) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1022421581634715708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 8191327247407931654200) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 125357211557988) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930791) (lf 7896161338824648720460) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 5903624714399380570126) (lf 119311307530389) (lf 119311307530389)) (lf 16980549845)) (node (node (lf 14966513807) (lf 1144013272941756460) (lf 14966513807) (lf 14966513807)) (node (lf 106115691405487) (lf 1022421578413490188) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956933029675210) (lf 7305631311597431685142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326223)))) (node (node (node (node (lf 1138823) (lf 3359011) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 8043735273822407524396) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118368) (lf 1022435872199081998) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135028616763703500) (lf 8117423158830949711894) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 11476885643) (lf 3178833) (lf 11476885643) (lf 11476885643)) (node (lf 11745468587) (lf 8043735278220454035508) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 1022421580024102948) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 7969822192339821985828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 138550143131694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1144030866067587130) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 1022438074846249028) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 8117504250012521594950) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 963886877550231636) (lf 14698373275) (lf 14698373275)) (node (lf 105565532881064) (lf 1144034165944696910) (lf 105565532881064) (lf 105565532881064)) (node (lf 52232775720983) (lf 8191327224318187470862) (lf 52232775720983) (lf 52232775720983)) (lf 860217))) (node (node (node (lf 1220741) (lf 3408175) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 139649654112302) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 1022438071625023508) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144036915530088654) (lf 6494001599448057430048) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 9961448974183116652550) (lf 3539291) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421238059478307651596) (lf 139650459451446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 972868787232243750) (lf 14698520779) (lf 14698520779)) (node (lf 7047258153) (lf 8117423167627042734118) (lf 7047258153) (lf 7047258153))) (node (node (lf 7822230218758660702340) (lf 12885991478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 963882483328925772) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 1022439175700070488) (lf 14027432137) (lf 14027432137)) (lf 130857454665904)) (node (node (lf 14832607393) (lf 138553095921754) (lf 14832607393) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 139654889898068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976533143) (lf 6789140490831622602772) (lf 122609976533143) (lf 122609976533143)) (lf 1148555360443678910))) (node (node (node (lf 335889) (lf 3211577) (lf 335889) (lf 335889)) (node (lf 88859811120685952419553286) (lf 8486430111093989425198) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670170696942895236) (lf 1044959918186889238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 7969822190140798730272) (lf 729169) (lf 729169))) (node (node (lf 2214731789) (lf 3441003) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1035945568885194806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1022421581366280248) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 7969849224932702535736) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 963872583764852794) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 138552827969622) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 12819112087) (lf 17047715973) (lf 12819112087) (lf 12819112087)) (node (lf 139101174472885) (lf 139654890045542) (lf 139101174472885) (lf 139101174472885)) (node (lf 119311374647496) (lf 7674701299961603538964) (lf 119311374647496) (lf 119311374647496)) (lf 3326217))) (node (node (node (lf 1646737) (lf 3260741) (lf 1646737) (lf 1646737)) (node (lf 3825606697) (lf 1135009372758818868) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 1022418281220735008) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 8560145022098342395936) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96218744414351) (lf 1026926280639807546) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784583) (lf 972880880249536572) (lf 52232238784583) (lf 52232238784583)) (node (lf 2072813) (lf 8560172059089269456956) (lf 2072813) (lf 2072813))) (node (node (lf 50031738707979) (lf 16913006725) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307581975) (lf 1144030867275546700) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007239381) (lf 6125039686479826386958) (lf 134705007239381) (lf 134705007239381)) (lf 16443416757)) (node (node (lf 999887088542466190) (lf 139649519894572) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 140200686117039) (lf 1022435872064864268) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956382669815962) (lf 8191075027137100775446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 8412697176895033917484) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1022399588717477908) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 6789122479731647971354) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 1135024765921837108) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 1022435873675477028) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288167) (lf 7969840206738331500580) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10182981044251920580612) (lf 98964972421172) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751766673) (lf 1135024766324490298) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297806) (lf 1022435875957178438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 8191327260602071187536) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832378011) (lf 1026937272333533268) (lf 14832378011) (lf 14832378011)) (node (lf 864792845361676440) (lf 8043744303011894837332) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103367511432038939215151174) (lf 7674521155976508391444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007675))) (node (node (node (lf 122887) (lf 3244337) (lf 122887) (lf 122887)) (node (lf 125906229502117) (lf 7822257252446690033710) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1022405086409916438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376071249) (lf 7674593220167616217120) (lf 6376071249) (lf 6376071249))) (node (node (lf 9961593105863866925062) (lf 3391845) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 95119232770189) (lf 117660629778486) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 1022418282294476848) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 8191327237512327004198) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546404981246148614) (lf 125353251864630) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 138552156880972) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1044959923018727518) (lf 5839167571) (lf 5839167571)) (lf 2023669)) (node (node (lf 14832607373) (lf 1035953267681312868) (lf 14832607373) (lf 14832607373)) (node (lf 173726931255340) (lf 1144039664039788630) (lf 173726931255340) (lf 173726931255340)) (node (lf 8191327264458147414166) (lf 7674593213570546450452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 1135026964542472238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 1022413882771505178) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859683) (lf 7010609512704666730528) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 34637904994343) (lf 139652607197238) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 972878681226281016) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 8117450199120411656248) (lf 1958115) (lf 1958115))) (node (node (lf 10268893333) (lf 138550948454458) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 139652608032858) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 8560036924712169029644) (lf 51133264076869) (lf 51133264076869)) (lf 2007157)) (node (node (lf 14966841505) (lf 8412499018511429255212) (lf 14966841505) (lf 14966841505)) (node (lf 12685058221) (lf 1022399588180606988) (lf 12685058221) (lf 12685058221)) (node (lf 119311374549144) (lf 8117540251321749930004) (lf 119311374549144) (lf 119311374549144)) (lf 3260685))) (node (node (node (lf 7379454317793767374980) (lf 3211591) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 954868686199095348) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1022424878290599968) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 8117504229121800667168) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 8781442908838841073806) (lf 7896125300132025040954) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 1022439173821022268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 8191327249606954909756) (lf 15906676941) (lf 15906676941))) (node (node (lf 1270064576834265098) (lf 963882479503720524) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 93696104703966975552176150) (lf 8486484170782192386124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 7674566188674247294990) (lf 134704738771093) (lf 134704738771093)) (lf 974903)) (node (node (lf 999903581216882830) (lf 954868685662224428) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 17114325179) (lf 1022398488803180558) (lf 17114325179) (lf 17114325179)) (node (lf 51133398294605) (lf 7674593214670058078230) (lf 51133398294605) (lf 51133398294605)) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p29122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116601d845888af00ec22b445b8076116a1d7c7a7075d0ec63d383b087671e9c1d943b58f4e0ed2346c6690d191ec63d087b08f5f1e843d747ab8f421eaa3d4c7a10f513f763d28fdca0b300e482c4feb8f4a3faa469c04b11a53dce01d8f72911f223c36a47bf8f7e003204ac0950dd941e602f811d0fe61f3a215c47b0cda10ac3ae50778eba045c83850758aa615540155073a0e6398c32b8e64a0e7197432d8ef8a0e31b9c37280991f4141be0e581c5011602ca214c503085211e2836c04700960bfa835c79d0f3e2c8a834c6f1044a0ad2833c79d179d140625585290a0141961919054a0c70a6c1e6819b05a941862a4858a897f12fc0638098a0bf1c4c259851ea0bb2d942308b56a0b736bc6b784f91b594166033801b0489415e389852f0e69415638985350e694146331870b0f064142829c209083541461278696a09f0c8416c504d8d5e0c1c398504b909620ce4708832a0931c4c3984f3b852a3cea15dc2bb0dd9411e3878730912723844495045867a1d72821c79f052a0fac1d2504186660f241b5503f869a230e46188e1109540f615a903b918223dc41850399cde195c73850379072218a7a9cf530e7940d619f8394a06709a465e501fa03e017a818c2ef05ea0eda817c05f203e029a816c7110f6d40ae38786a6a05318cc7e850278e2a0c6439848cd919a23dc448502591c2230a44cc89911be20523e8c8ef0fa2017a811c16300fd4086178825e8ffb23e43fe500f82d6403a472c8fd11ca1cf23f9c8fb0fe53d96699865b19111f6e3ed8f650625407e80987cea03b03ec09e4b938c3618745c94b979776187c5cb501ba03617ec2fe8b74a0372e043008baaa0330cb41978a6c90a323dc42850178ed2239e47b88e70e79211e47e88468fcb23e43f2501587d62baa454c7810b3e22a434a501391f61f6a808c16d201f03c403f500d81e601fa805c0ad05a9226e44d8568a013011c182481f91de207a803c9c7139601fa802c0e900fd400e0b7807ea0030c6420d4fff864e0c9403f4ffd862e1c5418045eb8f42184c79943a7874e219c2f5458f84e2089a2c3c5870e8a163a7fdc1851e6f0f3479b4ff986760ce47d14fad8f461c7c7d6486790ce21c445b4ff78f461e1c38b87b69f1f1e947c74ff58f421dbc30987a89fab3f543db48a791ee229a44ac8bb11293fce07a807e9fe321c44334fef90a6233e47088ce9fdb151430d85e69f2f198c7cb4feb8dca1d5c2fa4fe988c21a527f3c44500553f96145839e9fc714bc28e4fe1896613a27efc4a100fd3f7625b854b0c0617d27edc7a711aa0ed4798833906763e9a7ecc80f101323e44044f2f902a1f4e3e9805e91ab1e9c37582a5054e3cba42cc8ef10b1223e46a88fd111d216e45c885a8b4315142d04fd78df21cba7eac74f075d3f4e38a873491b3236436a4fd18e221ed27e7c71505f93e963d3875b06720cec7d285f69f9b1e9c15083ef07653f2e15086ec9f931d1c3ad85889f8b1c1c7e24fc785360f347e2c0b105a93f0e3b786130f593f061e887a70e0618543d74f498f4e3d227dfc7110f753ef637b87aa8bb7172c2d045d78bae01ec2ed454f8a9a153c0154fbb851a0ca27dcc7a707fe1eea7dbc7a707fe1ee22e2c7a7032e3e7a2dfc5c50e9a16fa7dac7130dd93ece25f84bb00551a6633186989f6319ac38c84750f161ab27d7c7890f693eb61fe87b69f570a0c13e868a91a719ac337825e8f971f2c46986d49f531b5417388d511fa20da45ac31908311f263e488b4915f23f44574fa789863e96260802a9f4712e425a802a9f4319b4337802a9f3f154431385f6911723844454f9d8a8217fc2f34f9b8cd21db437e868a9ed719a43808f6a9f3323dc466439987321b527cbc4610d3122a646788e111513e5636a88b311c223627c9c295065e0eaa7c8c53f0b3d3e3e3b786050f513e362f384d3115b22b447f88869f17127c2f0483991c220e27c4c105026d1f4e46f87d29f0f109423c436d807209f410b824486c70d8c3a3836c9f0b012c13f82f104b93e0e3f988fb102105fe2a885f082fb05fc001817c8217035c1014109821604243ae4f8186660eba7bfc5a50b5a1d727bec03702ce01fa351c66b0d461bb27bdc21704853de614486c49eef013421484b308ed3dd6282853a9ee719a433684549ee339b42438e769edf09fc13e82d09edb125424b84e89ed71e9c14d86ec9ed3012c140807e9ecf09dc1c74f6591f620f27b1c04d093601fa7b0c1ad03660daa7afc83d103b23ec40e4e2784fa012c10b82609aa33544713819b1ac135460d9819d1aa13d761788f5b809609fc131487d91f221f27acc71f07ee1eda7abc7a10dfa1db43d546cb8d8e1b2c7aac73d074a3d4e47388f710c13d3e1f88f4e832b1c84291419383260654015485d91fe2172796cf2d0bed3d46238802a9e9f1e9c14d83c307653ce633087690de23ce27a6c33306d53d2e0fc82f503ed1a2633486889e930ec41d987470dba1ec27a3c80111de1fa27a2c223060e0ad27a1c7a5096e17d27a0c135038908e6106823900fd3cfe3d285510c4612f42f74f3d8f4a154431184bd0bed217e47e885e9e770cb41d24f39844a19ea79bc29b07650e6647e88d4872f0e6403c83969e6b0cbc1d44f338ede1ec2798c5f50eb60ed2797c5f51e5b155c2ac802a9e57187c255846109fd) (q (ReplayFast.packedGroup 6 0x239a887c77107ae1eaa886c29705a9442e14b8300a213035c0535107844a0d32882c4390cf5440e11f836aa1db0f2487650d3826a434a880cfb30dd943fe25990bd8e3242f287ec6ff21f71dd434450f9811200aa874c3ef21d143de18a8418a1eb08fc34550f38f0643c612790511fdf3fbc1bd50ef8cc61e0c47350ed86660ec279ac70d1e6943ae3bb81350b151b3e15383b28a031b3c28050e985423e02873c0b10e0e439614b831505a921ae43590e38fea0472797cf2f0405438603e80790bc1176e29f85daa1bf1bac16a50dd8502098a86dc6af0d1523ee36b86dd11f5436639f87470f6e1b8c1d750d78eee04d42c450d58a921622869c77706cd43460b5839ca19f11142c250cd86660d9a865c7f30f99432611f87010d19431e03985e0a18b0a4c19683a8a1871c141f287b0a1830a6c1d750bf896e182c2fa4f4987a23d2285ec4750a313e061e08f80a1771e1c38b87b4a1370fbc84d50938e0e02c42774fcd878a3f327d5c45d0b3d1aae35286ab0dae1c6c7d5909304b942e60c78fdaa16f063c1e28fdaa127085c345507b884a11da301c6030a96424c83d8451094e177c0b4858c9fcf04d419a8fe70b1942d637785cb0ece14fc30090b38872159c268888b114142c645588daa15f1d842a285cd21493dfe33585ab1efe1a94356821f215b0a0c12e50ab8876017e437805ea1531bf43b687a8889b1bfc2268688a14f1f2446d508b8dfa422a852c4391fa9428e45c88b0a1431f3c4168250a13f0c04181829f04c142762cf88a71161426e15083aea0f71bfc83d50998a9211443088584a12f1f3c4218310a12b1ac47c6c6ef1f193bc63cc87951de140868108eee9fab17fc7ea88d8a127152c30184510b09424609f908f8ffa1f12846c7730d11422e3b68688a1131b6c3d4508787ba1eba842c5fd095a237a841c3f70e3e1eea840c67720ff159c45188c4a0fb1bfc3b9907b88a21a22827c7030c121ea247bc52911ed40c644988b2a05f1c0c3d550298e3a3eba307c7030c1e1ea2810c7971e51407630a87030f5d403e2d585de9fdb0a141244fe98a820c7e25785e686370c7c18d807e9fab159c44f88b09f3b1f3c42183129f2715442f74f8d887219da7bac71d0f693cee44888a70b3d3cd614888c08a371b8428d4f31884a11ea796c3991195236625688d89e5700b481743a78f3e0e9a47fc79d1f1922a633188a88d971e9479646c98d921b2a47ec7811fd123ee3d18fd491f31e9c79848f78e123caa47ac7a7206123be3cf8f3a91db010480e48eb8f4640a2474c6fb209d238e025902091c30a2c80748df8f3a3fb22c7c0310b1d0e560b1839491bb0fac7c948d98f3a3e72464c4a31ee919de3308676823b00bc08e46958cc61a52114c031045108ae018822a844f00c411344418066110221ec033087910ee019843a887f00cc21f40a3805a028a052c02d0149027e016809e814300b405040a7805a029a09fc041027d04f6020813c828301040a0413b808204ea090c02f024102de01f80b6817700fc05d40b9807e02e205fc03f017d02f601f80bc84a7010c129425580860952128c04304a104960178124845b00c411642578086095a091c02f0245047e017811e917f1e7c79a4465808a1192233c04508cd118e022846288d3011423446978cc61a5a44ec8fd113922ee47e88be903323fc40c47d591fe1f52440c8ff1191213647f884c801b237c006487791be21da415c8df1055208646f88208fbf237c3ef484191be21023f5c8df0fd521d646f88808f8723bc3e1487191de21d2414c8ef1051200647788008feb23bc3fa485590e2215241ac871106922ae45d88aa914722ec451488d91762232460c8e111b108564708214917323dc47a484991ee212244fc8f7113d21ee47b88c090df21bc43d488590de2212436c8b910d9210e45c8842905b22e441648239172208a3e0c8fb0f8121ce47d887290d323ec434480b91f6202a3dfc8f90f7d209647c88248e7b23b439e48db91d61cf246bc8e90e792066471873c8dab237436a481791b61b523ebc8d70da9085640c82148fab205c10a405f8fae017a3e7c7d500bd1f363e7805e8f8b1f3402f400d8f8a00323e3c7c700191f0e3e1800c8f831f0400643a58f3e0e921d5c79f07550ea63cf83a88bcf1e742f345e98f3a17a233cc6610cf119ee330867a8853013421450658df64192816c7a3205940ae335902aa0bf14bc82f50578df2415a7e3c7071f8d3cde3d38f369ff71e9c7fd4ffd852e3ff27dfc7a31f7d3ef63d08fbc9fa31e8c7e84faf8f463eba799c7a11e653f0e3d08fc29f5719a47d54f89806e3e227c3c04d1f0d3e7e3d28f9e82ff1e940bf4f818f4e3e027bdc27d1ef53d663d18f5884bb012c12e425f8096097a130c04b04c10996025826488f7013423d4479809a11e223bc04d08ed11f6026847c8f731e8c3dc47b78f461eda3ddc7a30f751ed63d187b48f7b1e8c3de42638096098a121c039048517ce3d285f28be31e942f843b78f4e0eda2fbc7a50bed17be3d285ee8beb1e942fa47ad8f421eb2216c66d0859032e02380ca8d5b19ac356414980920522059c035016504de01b81368d1719a434546ab8cd61aaa354c66b0d511a9e33586a68d4b19ac352424180720902124c0390491091601c8244848f00e4123445580761152229c03b08a5) (ReplayFast.packedGroup 6 0x37ac1168f7f1cde122473584831cda3cc42488e770d4238ec1ba845f0e321a3c23f847322be1a740b48dab01f60194036807900b6017463d8c7d0d72175c22a855d0ada15d425986f90eba13bc3768221011a00ac19b82451c66047c10987f1104a09528adc63b1ce945661ba821304a93dfe7bf822d0bad452602980510f7e084c1308e3aa257020c8ae47e7a0261f9a7bfc45f09ea05946f581691b5603ec0b78e4f00e6016423f8c7b18fa15747bf8e771ee21234286850b0a0639ac6be857b084a438c22a912b0fd202e404080831aae02cc15fc7010dda0afc345512b81f6016c3fa880102420e2409d50e39b56016c02c84c709c2355c041811f224e02827bfc45f02d205bc0b280791b56393c23f87130e521cb420d867f1cda120473585750af61ea45b48ff70f6e1b143a7868306d238cc1a38a888cff142428681fc88bf08b40b78e4f02ca37ac23f845f1cde19fc735848d090239dc736847d0d4238ec1ba872d08363fdc564467f845a117c737807308fe14ec33f802902ca37ac0b48dab01f605bc727807900b6111c7bf87dd0fea047419f8347048a38ca7bfc169045a117c73784e11aae19fc22384c7005211fc83d8e6d02ca37ac6d580fb02de393c03c805b00b202840538083010a0aac6be8e21048607a47198e75068e16747afc11d225604f233fc47f045a41ec7b8845f1cde05946f581691b5603ec0b78e4f00b6016402e85a5098e13846ab867f08ae19c43418e33068e04743fb87df10420284002822a8cff05a4116845f1cde13846ab84c708fe41ec7b881651bd636ac07d807300b6016402e855d023e1fdc39688410fbe391c050808101060c446be82db01951696039853a88bf11fc24184891cda41ec735422d82d236ac0b7816500e611fc2ea845f045a14ec7378483091239b4735842508a5117e22f85a50a5e39ba2d2c45f09664524735816500ca01b423f8c7b18fa120c2488e6d1cee169c2d885ab084a457c37c875d0e26417c3768093044200ac08981f888bf452473585d50b2205946f581691b5603ec0b78e4f00b6017423f845f1cde120c2488e6d1cee10947c384570d4219c43418e3b1c660dd41098347027e08ac411880488bf452473585d502d236ac0b7816500e601e423f84d708be3dc42d885ab084a3e1c8ac870f0b4a1a9a2d6c3370055169610e825d05ee07f222fc4e11aae137c26b84dd18f631f439687231c8e1bb420d845f168e1e243db445f88be1cfc3c485ad1ebe39d222fc4c71bd611fc63d8c7d205a459473a85ab1cda117c33f87a90b4a115c35c8b648b4b16943ae80fb08fe009c22386c50442016c02c805d1efe0b6c1508311067a20fc19f90e28cff016402e847f0cfe457c36280290d5a097416d82f7062235f441e808322b5459630c8f5f0e8a457c21285c6a29305a46d5816f1c9e05946f5807908fe123424084891cee39b473785b10b5639d4297872d1fa2106c5a38f5f22921a8471d83751591452623c86c500521a043ba8e3304c20d1c71d837514d13d7e30e8b5f209e2da2116c5911bd613d423f916922ca39bc1168e3322923d7a8b2c47f090612248b28e6ca2d311fc73b8f71091a459623884531cd508b672783470b2237ac27a872d1c8e08b47afce6b090239b428685ab1afa39d48b2863b1ce508b623f845b08a619c4011822d05560abc0598d56845b016402e822d1ebe0c4a8b3c05900ba0ac4186516580b6016447688030fd6450405c8e21010606a46ab516389c6139c73784891cd54586041805922bb02e48ad87e6901b040c0bd813d100220328acc47f18f631f429d86f90dda1c8c38784791ee1149e23f84f518f631f42418527091e12447368e711cee01347c3842508ee1a742c885a70b6616ac6f58e7509f635f48af875d22b207e401d805b00b2024408980cb005601cc07380e3066a086c7238d571c660abc05187dd100223b46d5857d026d456663e8c7b090639b42478e7108fe109423b85a7092239dc7c3869d22be1d742d98deb0b221a6c350804d0076016c02e82db22ba388404881130056084414f915905fa20b4073828d100a01fc47681691b55457e33f857b08ad45762418e6d091e39c423f842508ee16ac2d9817303f1456e80980a0a2b311fc24184911cda39dc7c3868f0d42094c71d5157810a027c0bd88090fb144e625e862b0bed3d4683a91390b7a051c7a85155850a09128a9c777026a45461b3836b229f0a1c121514d829e450408187e92297200409e4fdf80763f7a8a4c68308b5451e5448a0707762bea8a2c0890165450e06484029ea71df42e7861b0b3d3be677f8ef90c8e3992477cf5311dd450604380b89b7300bc01980311b7144fe0b3836aa27b347c65a86931a7144ee0b1839ca27341d42e051378e9e1d6c2e05135822e00aa174c29505d13cc624a8f30a267084c1135131858a090a897c2f501ce0ca2892c29b224a1d1c1da512d823a44ae3f987fe9f5b1dc41e583330f561b741da43fd87fa0a847d6874f076d0fce1f983c507620ecc3a786e30f6d44a63779104a24f1f7c3fb51258e0a0f3c3d551238e0a1eaa890c65709a1447e3bb875ca23b1c141ed87aaa2371c643c584750d49446611287690cf1445e19588e6a22b198447350c1833e105a1e1c3c32181444e3b887aaa1b30fcc1e388fba1b223ec3d551118ef6))) (q (q (ReplayFast.packedGroup 6 0x1460058e330072025c738822d00b211fc63d8c7d00a6388404281410afa15e42b7857f1cd639cc24684810912133c73b8e6d1cde0284144804d0fba01fc43880510d3a10c43ae821b06b2090479b833c8283002c71980971ce208b423f8c7b18fa0504735848d090239dc73683bf086204dc1b083590eba169c2ec4431851200940848361083f1a041224141801638cc04b8e71045a11fc63d8c7d0282397c1af8137004e115c34186871ee204241dfc5b10bb105060298e21010a0164158809f0fc2210c02e8312814709f412e4053845a016402e810700a604dc0d18e5f0562028c41e831281470cfc43483be80a7002c7198039012e39c4116805908fe15f42bc8e6b1ce612342408489099e39dc7368e6f05123d8c0748d7d010602843ee87e110e2210c0d18e5f00a21a8471d82e122cd01462ae91490ce2110420f853508f1002e35d8e6b090239b433f82af0016028c6d58141050638ec109828f1c9e025c738822d00b2014c028805d0f7e15e473984cf014e1f7440f858f04520d0c2188e5f0256068c71080850f86040c29847bf8d7639ac0518dab055e016450286bb1cd619fc157800b014636ac0a082831c76084c116805300a201743ee87d9103e163c114833f086204dc07c81070f7e02147104a05813e029c04284cf1c42069473946bb8cfe0abc00580a31b5605041418e3b04260a3c727822301360c1c04b8e71045a016c02c805d08fe15f48b68027026e0cfc113881d103e215c41e87dd013e029c04284c71c42116c0d1867d0d76397c20982d922ce3d9c1278a04a2db016402e847f22d9050601b80971ce208b423f8f6300fe39b402584811c7639ac109857d0281028e05182208d37016c02c805d044e208c3fc87e10b030474001809e8283016402e847f008e00746be8457010619c42c040a38cfe002c157822d0aba2094051869b1cda12047358fdf0092011c6f58d7d01f6020c0a040a380b60164002800901451a6e005867f045a013415788251fbe39ac02d91730fee1a6a8b7d16f1af945ce02c805d0fbe208405384350451209602d805d05060a3c71d8e4f04260d1c092845f044d19fe15780971ce2016c02c805d08fe39dc7b8848d1cd61094110855d0afa36ac33f87dd013e029c0018005098e047c22a87f70ce22084114467f812e39c42468e6b0afa36ac2ae822d00b61fd408f80f901f614c66f584298b660522005c2af012e39c4116847f001639dc7b88491091a39bc73585e101d235f40418425012e39c423f857d028219fc6d580fb0ce237ac22a85b30a6241ea005c8251cd6122473780e91afa020c1578059085201d44128e6b091239bc0748d7d001600242408e6d055e017423f82290ce210d48a4868f0d4245bc71d514980ea1b12005c083090239b4157805900ba027c3ee87e10fb2207c42191730452084400582131c761a848a45173890239b402c805300a2017421887bf0422084c71d86a104be0b6c1874825855e016402e847f104a000c00280831afa03a473784831cda10948a5916d88ae114c33884c70452207c3ee80a6a297025c738805b00b215742be85751b5639cc08f84cd0fee1f7c053482580ea0abc04b8e71045a016c02c82210aba15f46d5809f0fba1fd434dc125067e0d1c1cd8e4e8cff016402e81410012160231cc8230fc116061148429903e1f7404f4221812e39c4116847f0bc1050604b8e7100b601642ae857d1b56028e04f9127023d025e02d805900ba11fc249848f090a122c73b8e6f1cda39ac21280971bd6050407480ef01ea35f46ab8e470106028c22a82210ce21a0c27a85091c6639d4157859701721fa4400881f027a002411440a3891e39bc0a080ef1aae03a46be808301ea391c03a80971bd6122c73584851cda10942498e7700b6016423f8c7b18fa131c26b84df0a6211dc23c85910d1e1a6c35086ed1c7610a48b780a30012452c3ee442985560abc71986830432090a0a0c0971bd6122c73584851cda1094026848f1cde124c73b822d00b6017423f8fdf05060a24147828d1c7638cc7278e4704260dd421484c709c2355c15785811afa143423b84790b221a3c12a882d100a05022c0c05900ba0b84041916d04a110a621284550cfe209204bc48b1cd612147368425091e39bc2498e7708fe18e473984dd08aa025c6be850d1049025e2458e6b091e39bc31c8e7309ba088427a80970106021c6ab81a91c4108862498e77091639ac2428e6d084a11fc4128454812f025c3f480590171025e2498e77091639ac2428e6d084a11fc2478e6f0c7239cc26e84550d0638cc338803b009a08b402e87f5103e025c35086bb1c7601fc10980ef01ea08a46ab82af1c8d025e31c8e73091639ac23f84851cda10942478e6f09ba114c2c18dab092639dc22a867d0b0215c42ae803b009a016c63d8c7d1e623e1c21485bb0a161bb43ae810f044200ac04b8e2122e303f408f516f80b20174170808304a645b6051916ba026209a31cc4851cda11fc2478e6f091639ac21286390a1216dc23b422d88fe08b4738848b1cd612147368425091e39bc2498e7722da45ac26e864d1ce545b61168e71091e39bc2428e6d091639ac23f8f870a12190473a46398c7239d28b5c6b908a945a647691658ffe457e3f9811e9eff179440648258d7211e222fc8230ff108b60b78e4f02ca) (ReplayFast.packedGroup 6 0x13748bac49d08a945ce18e828f0e6145be1ba8c3ea29300dc8a4516d994a30ec1a38ceca2d7127422b483d8f8220f28b3c0ef0a75458e14382448ad70554137856aa2c31da433a834ca2bf31dc6378347184145766918d370b3231528adc1e70a45452e18b8730a293041c0458fa0a28b1d0c3d4511f87ca1db43d8467f8eea19fa19ec6d70dba0c0210fc21f0679444e38086888853059421450f5884a115a871c4bd0a3d0a0614082609f13057c7c450bd842e0902307c76f0c1d3d4e2a28f52a0ab0ce415283ae9ffb1ab485686a49fb71a341448688888f1bfc223868c9f4b1c1c16b4f71831e182c7ed4f678e561c9c37641ff8092011c0ff4f37832e355c0cb8e6f076d355e3ad8d569cdf1bac15282a70d95207e21c881e9cdb12cc29790bc9cd712dc2f74e5f8cd61e2c7194e478b16139c2c443cb8dee0f2c8894e338a92447a39ccfff0e6f1ce436b873691fb198c47e4e2186561e1440c4d7d8f121ee26abc5f709863e9263ec4750f1616f2502c4ab09fd17162e281970dd60eda2d6c299053a16b2464c69d0cf122ee1428328910b0364186809f202620f2438c4d10a4a1cba434c6b90e1e1cba421c7111f5d20fe46088d6904b4094459481f8cee1344403c88d11891fbe14482488fc7128422d47e1865620623ecc46111511efe14983a48d77111421646a18d06162a34ec8bb11e51a3e2c183628d0f0cdc094836684670b6416a8233053a00aa340c54b0c0e435a33fc70121e919f650c85fb144116c61a3822682230524087c111021e1d72279c8850fdd13ae27986db09d5169e19c82a50769163e08e838f10b61fe2110c4810842047c110843a8aff1a4c129457b8e021a2a2bbc16305020e6a2b6c7fd027515ae06b802d008203ec298d15f0f99149e25386c50a421a3207bc4a10df203da290c6f50d89146e3ba868c8a17221440344e58a361482187c7cf10860c3a220c43b10de1f8a218c0790bbd0efe10c86ec86c301cc2ef43138276002412842c18e7e1d342c442598e3e10043dd422d8c221622110c86f0ff508460b685de812f121c3e840538ee21ec2028c4db09ca1bb2005c47f00b2025c738800b1c8e014407a80e701da39bc6be8d57090612240418e6d1cd6149c212805308a615d473984cd22b9014e263800b1c8e014407a8e6f091239ac0768d5701ce35f4041852722c101460058e4700a239ac24684891cee1cb473740518016391c116803b00a239bc24184911cda39dc1468f6280a3002c723872d0076002c723822d08fe39dc7b8804d00fe0a2c3cb8e4e8017025c738822d08fe014c73684811cd6002c2ba85e08017014c73684831cde002c6ab84811cd613840778051060e025c738822d08fe31ec63e8211119214ec39187290a221bb46be808d01660b047fe84190f5e25e45288fdf05c20a0c71d4211a2b639ca0a0c8cf11ad014e029822081ef19f422a4053812e39c40298e6f091239ac2ba86511ce5016e071914480a7002c6ab805322c639cc04b8e7100b616ac8ad405b845a025c738847f0bbd014e0058d5701de11fc29d800b1aae0144116803501de3d8c1418e3b0aba13d4284850d1afa0b840298dab034207ea029c051051e393c1448e3301de016c02c8347104a049415587f101661f9404080ba80a3025c738805b00b211fc63d8c7d1cee3dc4248848d1cde39ac07784e1084a115422987730aba15f46d5853b09ea142c281850d057e35f4059808b1c4203f48a0811f0fea1fa2005c22100a2002c7198039060e08b423f8053004a006407c8141051201fc07b8d7d01d239bc2448e6b0d06452c155824281ef006423f8039045a0a2403f80f9004e157404d80b501ee084473684811cd61a0c871845484231574108411382261d720a0c05301f215740288dab001638cc01c80971ce208b402d805908fe39dc7b88491091a39bc735811f0fe21f9412c8d7d0106050483d84f50171096600f801901d21434065807f20f63e1c38d82590b621a9a029c55d00a2014c189435781f6047a189cf71042336ac04b8e71045a11fc2ef8141812e39c402d85910b6637ac02ec0fb22d1014e0058e330072025c738822d08fe0a2402987730af615dc3bb86c51cd639cc82c8249048a0db43478489099e01fc15582111c7639bc074916e80a7002c71982890aba01446d580971ce208b402d805900ba11fc63d8c7d00a639b42408e6b0ada1a0c0a0875d04360914121833f055604943fb884106250506362878b0bbd014e0058e33051200e418380971ce208b423f8f6300a61a742d886c508fa1bd482a4053801638cc144822d00723d8c2ae8051012e39c423f8c7b18fa050419f83611cd6122473780e91afa014c1df875d06ae0b6c170825d1c750efe2d385de86af0cfc0288dab001638cc02d83571cbe459c09287f5107d0d8602682890aba36ac01c80971ce2016c02c8c7b18fa15b434184250eba049410d87f7048600ac3ef82ab0102027a0a0c00b1c660a2404b8e7118f631f40a08e6b0ada1a0c3ae8359843609120a0c00b1c660a2411680391ec615740288dab091239bc0748d7d00a609041558083012e39c4116805b00b211fc04f87dd0fea047c07d8deb0b66177a029c083001638cc04b8e7100b2017423f8c7b18fa00a41088217043638ec3ae82e10ad6169c739847b099e1a3c050916b04a5)) (q (ReplayFast.packedGroup 6 0x4a5e3ce854111c9168e3c2866308c2456c46d83771156168a94ac0c903f54a4e3468fdb04810a8615083fb076d4a46190928f8df61cd2946c295065e093c1bd82e71072214a061c0c309c93e9e3ad83371f4e17da945c4b701621c1c27852898dee40b439f87aaa34b1e7c8d24fef849e3fbc8aac6b120a13e963838fa522aa0b523dfc32d07761efa8ffc76910c6218481288490cf21e5c1a6515b8cc647fa20fc28f083d3d463188f50814b09a4052458f82ae163a15fc669057d10ae026842a91ff12b447f50a58c6a456a293c28f0a4d180e3b986029fab15047ea50218ece4292778cef120414a1638b9284a5071bdc941528782c60e6a932c15724c9497e24e925ea01b012480651ef82ae47ba919c0d5246547e606a91f888cb1234232463982a618e28e6c269239945ce37d9172a49b055408f512b819e44aa2bfc26f0afd16c613985b0842b199c10a47d58cce1f5288fc6ff223d48b6144922c8d070a2434151f587c649321aac28706a947561479228a35b12f48fa513384d244ca892c6d923a923f638488fc90d31bd443443cf879e4492898c2852261439e1ec90e691db053447648eb8f1223aa471c27f11c523763cf88dca33f034c188919f1075024e0738092a1eb125487a40e381c646b28bfc49f22fd43263ba90c8a0f7125483d4f87892a3e1a7bdc0391ef54a163c38ffca4b70cdc92d41899f463fe40c483b4a23f185488f510d862e4432941c3e50f5d4a06103820500fd1136360844ca4ff12dc30585f2a4fb1094352527b87ba3ef2801c28b200549e622a8023016549de1428240a4eb2394427837a8bbb128c2ee522d894248b2939c07d00ee0b148988021016549c602081530fa143ee12090fb048549be1378675042608a204ac0e70196024c04a526d8c6216fa935c6db0a3d49a6390851c8d071a0c12252678df61cca932c3470249498e1fa82faa4c31b5c37182d0a4bf00ec07784e100fe007422a525d8ee62e8292dc3350055496607a853a8147085c05152578a2203a429d52558e2612cc37c86eca01b058480652538f1240b2928c71f08021eda927c335066e3eca926c61500a5492e0c581891f41492625584d0a48f19b433587570e9616f4922c49708f10d861ee8fc2860701dc1b042fb86061b8c17d44578cda19a422b52438aa218942f7524188c21ac44544f938c4e3e4a8b2c0fb22c90d5e0a6835697431bd434541158cea2e82089c115022548fe04180cf014148f609585e0a477084c12852398b22177a91bc019002205a4251807ea46b126403f5233810e47e2918c55d0bc10b660b685e0859f0b3c36e82d8a45f04fc72fc50b08cd1a8672f86c4883f48a4122841f0d4148b634186c4a457129c2f0522982de0e6a913c4a108ad489624d847aa447129c2ef51138482444c12252219f06080a212c425092a114a90fc4e10a754876404817aa437036c26580a0a43302140505217851e01fa8e8c54b0be945960a6916523a1485639886db0a45484e0b69204a423020c06780b8a41f05942ef520d82de0e72905c105029148262a585f0a40f1c743dd52058946177a04bc045012d16068098580a407133c0505201894603cc29d51ff91ca232c34c45ab894614242d5847686ab0d5412251fd851e1b12047c15522e10236046808f0dd947ee25181650b5e176285ec27d217947e627c80b88a6300bc2984513805e0564247853088cb108434984648a0f141c28986eca3ef12042108463087621cc43f50298c5e40a28adc71d22b61eea8fac62b0bdd47ce30b81ab1ead47c607e8565044118e62cc813c89b703bc26d808f016502960528639226547be07e83470239473e13691cea3db20b412a51eb8046032a8f4c269042608aa02ec14d00b9479e29d82ef8df213c2049c09305de032a8f2c087016d478e382874323c30f943d54c25984a1a4c61851df8b32315a8eec0911f414536068914ca3ab1b9c8ea51db809204348ecc1831f4146ee8dd8c9319aa0d2461451d781a230528eac2d7238a0b528e9cc2102b232128e8c0fb0275473e1b7838ea373128c2f051b5a36a346c2448d2ca06746e48198ca4a39b0d2489951cb82ba055461a51c981ae471e042809ea38b19a43379154a38705a42bc85e0a38303840698c14a37f077418251bd86922a628ddd1bb18560d0c61151bb868a0d1c64a513f872e44fc1ce51b984ea09bc64751b7806600c464c51b58922123468951b389ea459a8d8c0d701be2fd22c0c7f30b0146be1ae9162a35b02240654cd3a35a334c1358cbca35b09e41378ca6a2f712648bd51aba356349c3218d2aa35719643238d36a353200c09e51a79862166460f51a59182218c1d451a39116134a5b9c5e518a52dc65b986b116e1468653f8a85087229ea8cfc7e5016d458e334866f22c5467642e8844a337143423c51998cea31fa8cbc14f0279465602280411899464e32d8c8ca3231d2c3ab866b0cda170c2e0850908f1463e2b28a98a31b4634670c7950f2e33828c6cced0f3234e28c5c4a70d8946268c486590ca634c28c4cd290c9e349a8bed17922f9461e334866f05120912840c6ef087242028c2cc7f0ac632128c1cc210cb630d27b9c6690cda115c3078f72a3031974689517f8cd219b42ba8456a2fb320c32b8c84a2f719ac33685ab08f50c3e170830ea2f3196c32e8d26a2ef) (ReplayFast.packedGroup 6 0x2e8a8dfc1df237d452e37d871522954dc6389851c943328343008a18a6df035c7974a058a52281226ec70f0d721a2426e8732a2031c4c880536d8c0e48223e3c0310f8e47a29b5c209030e07129a4c761065e0e2411287bf07764d24430468f847e1a3c8645369893e16329b3c049008e07da9b2ca210f7e2a8a9b1c39108394d86217858c8cf31d843778678a6bf0a5c168510b81920fd418a8721221528c61ea8a30a6bb1c5417f50cb87ea0bf2090d0cb02414d6e37b8ff4a6b347fc5a6535788ea171a88aca83150a150488a53318e264cc2844c6f7204d17ce2f885f30e8a42229aac06d025e4a729a9c07500e60e6a34ec69d0f353e1620e8f85082d4d4638786a8a69f41ec35441418cc6050482852bf8d7a1e2c387846f0d49199e3308439257d0cc6333833110314d360558183038d4d2e05584b909dd4a9e37a84538eea114a945c6350f0e3dd28faccdf11cd10963c5842487570cbc1d5423986423f14371823891bb18a425e92a723e9150e37d87308a571be41ec832104724a2c39844d5852a0cbc3cf866108721bbc41f87d70f961b542a1887b110e3fc4894924909aa23741d2852b0566455a989c70f262508e637d83210e624a4425283d9016214e49a088e904721072945c3210c1602c47e2928b11d21a0e14c8682a69321241a652e58c164b929a3c6630e163e529a2c28b1ef93f1e1908fc6a6874d0420a8417041a3ffa9a0c39307223ffc03f85390e694cfe238842c8d3f1cfc34f52cb8dea1ae4965533d8bc2170a355c3dd0f55109634484250d554cee39f902c877f19a41df52618c1a4cd28b9c28724c245ca428c24f10c221441bd53398d5e409a965d2cb0d514cde29d807301e60e6c20d533587ba4c62999c73f1f794bce37b876d25e5168e38485a28aef189c104818703f2106420d8f9f07aa1bac2bb82fca66314bc7eb532f8efe093c828879706f50bee17d8283213d4bf60c392fca65b058c0a453138dea4c4a995c4a50a7523ee1e888faa55b12ac95650958ec642526abc28304c517160cb86271aae1712994c71d264f18d43dd53258de2205a991c32120ad40ee81d9068a6430c1c1c1841aa63f089488c88c306a1467687a84e89fa70cb41498225075246741a844d986323f4a1dfc3190e2a1cd426e84d90d1a0efc949489b8ec614fc2e6881911354bde1e892f6a3ff1bc48ff405387c6014a98ec60d2151441637791051f1a088c35792610e6147fe19683bb0f7e08948ff531b8dee4c5298cc6f70f5d4c5e42e88bc8f5b18343b883e30f594c563b883e30f554c4e35c8730a6231c3425587ca9eab34247aa45578e2a1e9437c8556a61f0f641908418a52b18ac94a530d86320bea985c6e305a939ae3058e6aa6131bd4344418d831a130c2fb53078df60b5295ec66325794c163589118a4870f1496b44b7896e490a981c7630a7e17343be8cf711cd4c0688888b082ff061c0bf43e18ee21c141f087aa8c4b189442152fd897a4bf297fc6f70f514bf631585f282ff189c0bf4453a536114a97dd2ef0e614be63a387aca5ef18343d687450e8e063c30683b50dd617d297ac039006e0daa979c70f24f93ea6331870b049e3ea2978c6b9223549f635c927d0d114bbe357879a90e31bbc21c84ad0e221bdc7e8861911b222cc812888b10e23e323f1c7e308b6127439748718d5e21c242fc7130a5e1cca369c79f10be1b4a976c53723f94bae29c8f68a5d307f40fc92e78122032a7e5c7151f954b9605881c6a5c709fc19451f58c523dd23dcc6330f711c0e38191f4a5c30fa481652c18e861eaa46ac18f11a94aa631683ff032e4aa2369c6d311c949fe316818724fd155e25b860b217e3fac2ab855925821bb2959c6f90a5e4aca96fc52f25bb12cc27652db8a5e12cc84950db84461db486d512d81f6053489652d9a11e04f23f0c77f0fc13fa62fd8fe8a0431c5c352471f8f121c7c31990209b9315046e4529b807600e43464453a536114a96bc18507614b561ff90eca5a70ffc7fd4fe98c3a3fa2968c71f204310043de4e618a8240826aacd551cc6132c73052cf88c2167a966c05b0381444633191109e8b1bd43998f450d1543b60c290eca59710943444fa78dca1d7239dc3351f4d1b4e369873b07494b2625e85f2a58f065c1d952c58c423fa2961c04b009a1ab2415c6eb05a50946128882b10054ade2a092b6a25b44b409d52bb8cc64aea822c02700524112960c2a3053e00aa226c77508994afe2b388a311b54af638487ca8ef71d8c3bd4dc9a556372295dc78111cd1dee331877b252d1f1e41187c6a5731c5c3c386a6a5571e7c45888b711ce3fc436983aaa5431c0411a82d09b9317fc9504dc3a556370c6e452b7895e17a295ac6db0dd60b5a28dc039006a0b3a229c51b0d16128422952b3896613ba881c7752205445e3bf9116a5631e2c81552a397ae198c95152af81da02ca956c6f3118113161458328884f109c26252ab9b9215842b28edc9b87370c2af8dc69cdf39bc6ab83b4a5530edc37186eb0f7a4a9e3a685f6a54b198c3c192a3849e49d2950c541095a17a294fc28b07394a760e580ed20dd4a6e11b802aa5334a4c94c84529e3305a409b4ee38dc217da674c4611e3133966748ce51031382e7778e0b0b3a3b8a6e4ceed1b92158c76f469fa17a1a7c3455299a52601f425082410d15)))) (q (q (q (ReplayFast.packedGroup 6 0x18d47f48b32880b150415b87630efe0cbc3cf85d10bf62d045b490f10dee3d5c854931507720f940d581b7072e2a2c5048389080a0fa41f58a530aae186446c8fd5116210bc45c92ef2115155e0fd80c901822d1c294861d1dd23bbc26ec4a30a7510163b186d30f7e23cc430879b113e1abc2b3842f21150efe29f83bb05261d8c3cf87bf1eaa21844739303080a337a15bc2b724fe04bc1c4833f0ec61dfc197879f077e13741fc87b919ee08247fb8bb9179614fc2e686632576239443088f30f361abc37c930f204e4d941f58a5e89bb0efc15b927f025e131c5ae86f90c2a42a494187a909ba280439f92e126910efe15b87a3025e0e2419f87630aba1dfc197879f0ba217ec2ab83f90f7233dc1048ff70bae1c4437c902d1f7e4c3c5c8873f0c6a2a7c2ac83bf14fa235a1dfc6f90632409c26c83bf25da106a2acc7631dda34bc20692970e6223cc97745578bf617442a0833f0ec615741cb88eb0bae3bb466f861511ce2d5c458861b1fd23bbc31a8b4489834cbc5eb44b786421302226c79b2672299a15bc44d056e04bc1c487630aba1dfc197879f19ee275c4ed8bcf0c16061c0bf90bf0bae174429e855714ce0fac14a84b70772410c7aa8861080a47d225bc187217e15643058209067e4dac97281371456059c1dd8ecc889b0adc5af8b69209e061c3a290be856f04bc1c487630efe0cbc2a085fb089a33dc15b42e98a821d8c330929711b6206447988a3108a1e6c8b08566856f0cbc3bf8763025e0e242a0879f0bf61134263927d096e0c1c18c832114ce28ac1f5829507761b4c36483a5106e218c43088651066239c3e482b70d9a3fa489582e8896f1be42e8876320ae1cc45ce86af1fd2428c3cd444d867e0e5c5b48615203a42a467283b907ca2d8c4229107141104be097844d096e17ec7d544b7a1de04be22684b704120f5438185f90aba195432685fb0ca204bc93f83f90f7226e44db84170bae1c4437c8e7d0a6e4d02097c20907aa1c0c4eb89db179e05fc0c3936b0bae071c0978e7d015e14dc03f8fff26c512de381844d098e17ec351927f16b9113622684b70a7e1d8c197879f0d7a33dc5578fab07f23fdc7df8aab0c6a4aec54988b125891af622687630efe0cbc3cf8a8b151249fc30a901d21524bfc1dc91150e7e218492890431459113625b85910aba1c0c2eb86bd089a0f5454fc5cd0a7e1d8c3bf832f0f3e49fc1fc82091fee10647df83190c3218d453e88db11ae22ac5ca92cf179529f63318d0907d6299246bc53f0ec61dfc197879f0e7a239c46b88551162233c9628b9b14b2179e1f5932e889b1c0c2e6853f0b221d8c2ae877f065e1e7c226871111ce236c45888ab24fe2d7430d92c50bce3d4c5a284a908ba18d444dc52f0a311af626386a307aa1c0c2c8855d0bae17343b1877f065e1e7c1048a7d0d7a2f3c305936b1a5e046444d46bd898e1a8c10483d50e061be44ed89d70b2215742eb853f0ec61dfc197879f0bc649f431b852f20ae13643978a670d5e05045eb86bd1ffe4d049a1812f03e205c253ec53f2346182c5e7861b1a6a3a1c473865d11623c7c962852f173912de7358a9f21de3bc481487630efe0cbc3cf8615215233dc25b8a7d1506445487e50ef955e33dc5454e6b8ec61c0c7358b5717861c445c8927f17712e46197879f0a820fe47fb87bb178218d48778b9121fb22c47f44e6b8e0640843dc8e6a9f2b0a241b14ef18f724082735c7031cd63bc43138bce9de317443b1877f065e1e7c2a08631173a3fa4458889f11ce43bc2b3866117ae10bc5ea86b921f939ae3818ef1179e15447354ef18e0640844eb89db047228ac37c83d50ec61dfc197879f0a82082493e929b1f2a138c29b852f26824d0c5ce841d07d218747f4872d1ffe4aac778816902e607027cac79f065e49f42a082930df21d8c3bf84d90e5e299c357814117ae39b435c8b9d17aa3fa4257870d0cc21bc47ca529b8f3e0cbc381927d20421dfc3b1854104121be44ed89d707aa17442ae91a32536128c29793430bc22e741f481691fd207140b992aaa5371744810877f0ec6150410491a30f3e0cbc93e86f90aba13643978a670d5e48ac1f5814102d22f5c0e28e6d02e62e7495592b6a4fb15043b187130e1e2e745eb93011fd1468e74286491e4940864758b689f573eac67b927f15453eae93f8a82953f2a7c5408cf787ba407259dc3bb14551a8e5b4870316810bc617892e289bb2d6493f8b3a889b1c443d186610cc634bc5b08b650dea1dd43c386b924fa4084353868b089a3ddc26e86a305da028a665c7872176408430c8faa8da30fe47fb467f8cc62f5c35c870f0da21b1c37a8b8b0aba0f543ba867f19ee4b2c34586891456028c21783190ace332c39988a1056214948d14bbb8ec61dfc197879f16f62f0c1ee8f57177e1cee2e886668c13150429f8bba8a571bf494d44b78c1212da260cfc50dc614aa11cc3d50471114e21c9248831b189c104818726ce061c7cf84c10c4e1544735818d0eea4a6c39d8453028e4df2863c077218d49262949248a70b1b6c3d853838c022e2a9c0c3eb14651ee63c483f90f71410e1979042a6ff2aa43338a8ea1e32d8c3338b40a09b4134878537d8252045a7afc0fb1ebd4dee14a83a4a6af1e2c9ab53798c1a05fa933c31724cd4dde18b8732a6eb1fd41ab53738b9e) (ReplayFast.packedGroup 6 0x4860ac80fd02412356259852f09d123067a18745209d22d67969050914718fc765489d8f3a42142a290a68f5f1ac41278d5e831f16b457e818516d216b457e877f0f5e17e4309861516a61d8c2e8897b12fa063c5af85410f3a0f447d68f5715160cac87847af8b5a2bf45b483d10f5e4be41da47af96d216b457e83d10dba1eba0c7c18f0c1a2352448c6f905421d647fc873a91130f2409a8777219921462a28621063d20de2a591ac8ccf407c8e445ad8cce2da22c9c5930f3508fe1ef8135219208fc88184490b591f8e07d85308ef712b446046a79f3642f43534775863a45ca39ec6f126091cee3d38fca8e0b1d9c89446d387e2490a366c6f925bd1b263b38f8c8d7b1bc488c46a38dee443a1aac21b06a9063e30683d1031e0ed43a3938511f11a763a38fe68d130e447ca467f87b20c5420e4667801a1bdc7fa8b528ccb08242f346098d5e1ac43528bd6847f1c041ef8135219208fc16b9103089202a492d45dd862a4d7a2bbc2090825156625685fd09a5155e3789119044a40fa26ac6f90e61130630983e50e0a3cca254c6b920f911be97480e703f911363778452884b212445c834d21b61e6a202c29313b90ade19788512085063620e832120dd05061ec90f68217052400f80ca801b00340858141031a0cc415b43bf894a495a198c3f90c5a3efa15bc55d0efe0adc2e887b90bae1d8c197879f17022ee480d86170a7e34bc473889107f23fdc7df8bcb0c6a23dc5ca418d8282042c00687630efe2d748108b570a7e0cbc3cf862d030e096485d88dd14a22d945a2870b049e41748ad414182161e7c197877f056e2e2c3008405178614fc1988bd50dea06340a0800d179e08240c383bf07d20fac5338319204e136494a86c30d824cda1dfc1410412042c3cf832f0efe0adc5c58601080a2f0c29f833117aa15742eb818d155e0e242e88763077e28ac1ec83210bce4c4c9518a66880b042c0c68aaf071205040068bcf056e1dfc0c38f9f1e7a1b6c3708b9d080a2f541748bd70e12113453383eb084911360c38f9f0dc20fd418c8576884b0cbc826928c880b2e2c30087630dde114c444887b1f1a4254357846f17ad063608582b7171618042e881410ec615743bf832f0f3e0f540c68bc30bae14fc1988bd50dea1dd433f873d11ca236c42a88cb1146159c21782090bce1a2453386b907d61302174c6f50d7211ba0c6c10b001a2f3c2a8814107aa0adc5c586010ec615743bf82090bce061c53391391f3e0fac5ce86db09521c340c684d517a905065b4810b801a042c1ee82e90281042e2e88141056e1574202860d0dee4c541cb8a83071210947ab91f3036e06fc0de88eb0bae38a472b8d651b8e03f4042815502f63f640854425880a183437b931515060e241cb81410e220adc59c85d10aba2d643f184391dba23ac2eb440582820adc20292ff0e7e18b47e84405a15215745ac8b390872180437b8711262a1f8c1cb8a8307123b7a0a0c5d102820f747ab82b70ec61dfc197879f04121bdc93093350bce443c5c18aa5179217e453083890cce0fac7f7860926922f34511846f06421abc34e910482830adc2ae86f7262a0e5c0a085d116be2d0430686011dda4de42eb414187122a2a006c405001a050438884250f7217442f1855d056e185c80d85410ec61dfc197879f0bae1a8c5c844258ec6150415b855d0bc6406c2e886170e220cbc3cf83f90f723fdc7df85d717222e2430c86351e0e168c5b54141801a10142a085e3056e1d8c2ae877f065e1e7c4eb89db171617fc104833117aa1bd430b85d1089a0e0c1c48797155e0f543ba85e7083a299c190935502823ffc5eb86c110d210942ee8f26889b1e7c197800d24fa17442f1855d056e185c3bf8541171617fc1988bd50dea1014104844d07d20fac5338319204e179c20d83d523aa1562226c5d10bc6157415b86170f3e0cbc3bf8541171617fc1988bd50dea11345eb86b9262611bc2eb8f0708123bb2237c78b08dd11363cf832f0efe150415b8b8b0bfe0cc45ea86f50ec6198c3bd927511e6093c22643318ec61cea006c40507ba0034174c3f9251100363bf87630a82101499a85f90ba20f747ab86f7221e0adc197879f26fe0e241748667001a0fac10485e714c5003620283dd1eae15043b1877f0f3e174499a85f9065e0adc37b910f26fe0e2417486670aae2f4c38789c9138a3ef439f855d1b9205dc0ba800d0bae2eec84283bf1162289c45c832125f500361c4877f0ec615042e882b7065e1e7c2c8846f0d5e1e6c47988f1113a4a5c42683310ad219941be800d023646a2237c70f22361cc439786a5064e11bc29d45e787ea22d22abc7630efe0cbc3bd884f119623cc3cd86af2112179c53142e98ba215043b1879f170e1984174929711ce0eec47988b1141e1e6c7f483210d5e41245b644058a82178c15b87630aba1dfc197879f080a155c80d86170ba22cfc81085d716ae1a8e69790a72109155e47586f7262a155c2e883970a820adc3b1855d0efe0cbc3cf85d70d4618647ea88d91162239c8888cdf07124684543878725e51a8e2ae85d70dee4c542ab85d10a821d8c3bf832f0f3e3f4439f92ff0f5606dc35188d91a6a429a351c3970c36192454083891cad155e3bf87630a8217441cb82b70aba0cbc3cf8a7b11d60e242eb8b3719be186c4738eef1162)) (q (ReplayFast.packedGroup 6 0x19b43a1849d22ee11542c493311efa11e495d4c25984a30ea976d2ed1a394ba69748c80a5e7121c2428d38a2ef19a43369176a5db34b43498cb2a5d331c43498c8ca5cb12342498d14850319ac3378280a5c3344433a8c9aa5bf19a43358bb517614b3e92582a093a71b641cb931516d1252e4a589d3049e24728c2d18518414b2e8888c8ca58b04a40628fa0a1df43bc66651f58dce1d648fa52c1a70229e295dc66b0092252c4e9891d2322093c4da8cb5188616646585269a4d231d295bcafd07d62b22955cc9f0cb631ba954c66b0cd20a3c80286c500f60e7425386df0db21cd4208917ca5472b3c5bb800d16094a6e35e93170f7d4a5e253927ea52b0a3c802527f851a3f1288cc6690cd64464513527d8db21b7c397505d8cd219bc82e44cd97e21334689527598ea0ab463c526b8dbe1b642068730a1e343c455752698cb6333248dc91b123a492a92ccbe318ea0abc63749119222243c925435b84860d6c16a524d98b6317c1578be0a4871d5c37387590db219bc33682d3037202a40d39134a483129c7e2523584fe234a90bc7590e860f9c0d78368a3eb492c1da51f380ee01d47e251dd992a33041578beca3ab333c65082af17f146b665f8c93055e2faa8d4c27304ee32428cec66b0cde46728d1c42f0b154676192831904bd46660de8584985b325c66b8347185945ce1e9841ca2c3138422a515b9a42194c68e51398cd619b42d9847aa253492c1db51218afa425288cc6b11451445e32d8c78a22b1ac44e94bb58d622ed2888d19918dd44360d6819920e144163c0889ca20717f45e750fd8eb23cb437386690db219bc3a183d506ca1a1c7cb8fa101520b5287bc6d9258143c65ea822514553f5637286d91fa9428e337866d214543be61385631989438e36c8743036606d43d850db80e201a43a587570eb21d443a181b1033e41da866c1b509d1432614188d2a14f1d2c3ab87590ea21d0c0eb81d120ed428e0c98feaa12b127c22b5087834604ac0dc9070858719a433782c320bb0a14121504b865a1da4149822520d2412c1a6504f994219d468b504d8dca1d5c33486d90cda1d0c24e849f09de162422c466798fe2fc463180d702aa199a81fc003249940de34380a91f41408608691dca0170cac1bd5005894a3f1278ed0050cba196c78e50059d0a195c73f500195521ac45564ffb8dba1b8c3984b3382aa080a262c4ad095e2cca078c0f109893f8e25190049b331b5c93549539e46366427c8f1a929f1c4c026804709663f8a457c8af12a6019403485df0c5e258a457c0650036019c03488af12be1db437e90a90bc215d44a7868d223a1a8c12048af92be22bc4b148d18a8a1f62457c8ab09ea019403380690bc21b1430786f70e223392455c7170f0e4b0a3c9c7130db6141439747918932128c28c459f8a8a232c46888af11562144326859e8b471e443c985a28f231c2423088a90f22168a76ec47b092e438a4b5c19725521d3c3ad8edc92d325a44b5807e9ff318c40fc4fe7809a48d2072c0e516734d4c209433386662ce27b8c3c51ee11136300844c9fbb18440e542e78e160b9a7ecc49708f53f5e1fb90009eeb1e047ba4fa78f4a3e9c2fb45f38c1a17ca10fc783056d05061fa8140821f19ac3c584750e324d5c3ae86ad021e087a7eac0ab09e13f2e1fc93289f8b19ac33486c49f5b19843cf829326493eae1f4932885cf0fac821824f206e0b9a7cdc28f07353e5e14482429f2b0ce415283b69f1b1dc41b58367050e43427c2c225192d3dd63848f9687e706141f94f6f830a3f321e7c185079d3d561f88ffa9e87022c0154f33830e17d2796c771007200dc1b44e6b831e2b22684cac5001a10923bbc70924811dc63bb8d090ee21cfc735902d07fe3b8a5cac61b0c3e2e5244dc4b311353c267b782629de32bcc0068abe8cef19dc56c4ee395f600345634677801a2c7a21bc4370d6a19da76fc7111fad3b7677187bc8eef1dc43bb8b511cd7342439f8b469a131ddc3b88d09176d37263878ffc88a71bbc364860108a5357e37d910c9a6b08641544d2f89d206fc2764d098ee21d1c575800d16621b4c3b88b6899cb1cbc92c873099bf09741c88f84979b2cc40068aea8c131ac45eb870f0c112f2637c84b3019214bc8ce9268856b0ae406c82b49133037c10188990a59201e23885188aef0fd42bb4453900e114a5ddc1a909d12ee614988be97374c444434b918e8e1b4a5b6c4731ff92d8e31a8f74968f0fe48164b3987820ec2597c6f90e752cb657b800d15852c8638a83190e652c762d785d696272b940068b2a961314a425590b491172364459888b095a10e437791211cc12be646c88250e092ace24c847a953f0f641908fc4950f0c849834a7d8b0a06c42c54a758df6402a225c44b0b0d29862708586945b129490b4425965a29842128b2115f226de3069086884b298459689b7163a29d421285cb145929d62fc85fb0f521dbc5894a618dee2cb2212c9b7163a15143ce8b2d0efa2be459783f9221e4a247df8ab314ea0ee431a832b07121d9458488511162445c2128661164d28b67fa8b1293bb152c4e4c187227127160c38fdc936f23ac597468b8ee61a2a47cc6f509661144297861109d111b623684e485db09fc10e82ed04b90c4e4008829062523c604180b691b7127c01d804701ce400a46bc65b1e11) (ReplayFast.packedGroup 6 0x1abc190873090f72cac1f58a62862b00641f48e6b07a61b9c36c887b062a258e1ec82d0926b0e1c519491d8dbe1b9c023804b060921ee36f86e70cd6389c8e282fc87a7031400c83e913a61b9c3ac8f2d07a621ec1f58afd12fa44a243dc3d310f6294a1e9c66f0dbe19a436c891d12c624d41e98f970e6124d643d866b0cde099400c80c5126a0dbc1b88c430092274249ac91d126a258e190905c926b1b7c36c87310cd621ec337826513a632a44a590fc923b274c3ac874307aa0d9243dc01907d21b7c373866b10f6389c17e831720b921ee43d82f9110a497a43dc9d30eb21d0c1b48f2d00320fa436f86e7060a011c962473d9cd61d0c36c86aa882b1b7c37382f906320bf21ebcced06de32f2062cac9123a03141ea8a6e818b0f5c51b8ac9018a0c844fb8291123a0ee4183866b15d219a45729069106221ec39e43d795920c64062c01907d2274c564841507ba2baa00cc0191592006436c8743018a0064575866900322b948f183d7078e27dc53791ff156d24763a186d9018b1eac575401993a600640628e6b080e335c3cb9192910b19ac337827f04c1078e4f0804b03c50f0e4b18c7683c71b7c37383fb20122782062c3c30dbe1b9c062891d05fd031600c83c3110a1d644e981e3126a2a2c06286e70dbe41b496249e18eb24b3a49acf2d126503164e987590e8603141b4488587860fd42f58884923b0be492f43858af21762062c6e70dbe41b43ab87590cd619bc3368e2706be0bfc17e80c503da079c89a41e3870a078c5b4833f0032274c334866f078a0f64595824713fa08941c48c92812300dc337866d0122041c01548858dbe1b9c17e82f91a1d078e44283c303c622141e182f9155922161d0833f0dce1b7c1e1906d070a00644e986d90cd60f9c48e888516ce25ec49a82d3248606e48b68c2d05f207b417f49358dbe1b9c334866b0cde19b47139187048a0bfc17e8cbd00fa450c1ba847903da2f4a48ec6af24bd221637386df20da274c36c8cd719da461c17c82d305fe00d40f692428bd71b6499c43c3803217ac1ec85eb078627843348a6300321b7c36c83c507aa2924519929b0d5e1cc22f5c3c314a50e1e531822513c10e1600c83dd1cd50be6335866f050609820f1c6d9204d00661e1801919de274c66a85eb0eb21d0c17c8c4903c63cb41b3810503ae07b47d08c79181e02040ad80d1123602da0f1c1e314660fd454542f983c6274c66a87590cd219ac337874306ea32ac1308e2705060d948008d0083c7274c66a85eb0cd619bc1c281e31956099417c8f5d1c4e303c6608c9523760e1c630914917da0abc0418884870f021c8cf41e393a633541c383751892078c0eb81ed18c231e460780d123ca246e3f2880f040517ae024804b145100664e986690db2247448d801900ca416449a91bb026e17ac4ed491b923a0f0c37386d90cd6329c87b891b14ce0c541688e271559246e37387591676426c48d83b496772cc459d8aae994f2da48f1897b151628241dd91f515f924761e189d30eb21d0c1b2891d13a239aa5e9cc4318ae1a4c62649d193a21d0c4e9875906ca417488b4aad8dbe1b9c86549d193a61b9c36c832105aa1d647968743206d24763358e270dbe1b9c334866f00ce011c4be891d04860c5417f4963a2de31c2488c9d124950f0e735866b0cde0b6c13289d30dce1d644b183c3155a0f14655841d076a329c36c9063033624441588be6955b258c12783c50cd6274416d894b23e90f0e4b182db0cd62ab44a5824f13a20f0c20391f4955b19ac337826513a62ab4654496399c219ac33782db04ca274c6528ca912c62ab63cb8799197a4a5c65a496385b619ac337826513a6329465489630f2e0e2465e90fd14f128a6624837519550f0e335866917a61b9c3ac866f1f020f0c5568a29048e3e12670cce113a61b64335874321e2093c88c9193080e1eac5eb519399ae343c3cc927f094e342a88cc9d3222e19ac8788669049e2f4c670911914524a6c1ea8aaca23319ac8f18bd6a1e33384335866f05b609944e98743197a32a43cc8389196a129c93f8fc500ce0a2493d866b0cde0b6c13289d319c232f419790f107724dec43188cf20a243f455650f1991e274c37387590cd21b643a182d106ca43c288bc20908393386335866f05b609944e98ce10f2e32a2670c74313a61abc36c86df0e620c8488c905d0e5e0b6c3ac86690cd6252c1278bd313a23384006934909464b7c8008fff02660da2803c3eb194b10941278a4893a7445c0b7926b05160e6c8c992a9200e274c93584091a1e1d6437383af0e861b643d5832120ba0dac6528d0114560acc5fe81a118da0e8c5984bcd979a2eda935d2a924bf1b6436f8730a00f4aa436f86d90e62401c92f51158f061c2c1f5928ca00f0a2c8c9911702de274c95486df0eb219a436c866b0e864bd4397832709463ffc88a9006a4bf0a2c9149116a327274c954926aa22f4aec337866913a64aa436c86df0e620c9419082430eb249ac3738409075e10443a18fbd0e5e4aac8c9911925be445c15992f9162643c41c9925f2556464c33a91110cb6345288bd11719f14be65f1865b17ed4aee3ac92a913a649ac36c86df0e620c8419287430eae19a433792bb0b16059c8a9839aa327464c69c52bba5521b6436f872f0e6203d44e98325204e0a043ab86690cd6))) (q (q (ReplayFast.packedGroup 6 0x204440e87f302ae00bc139834724ca04741c780010012040407f877f0ec61f44113822b10321bc445e843681e30b1c0918cc501e231fc0aa873d1026073c94a8d1a8e7b0374101440f8caa345a0e7c123198a09e40788c7f01ba0554488802f10021f444f08afc81e3048c66280f11452404c08c86e50eae1b643a1819d0336067c6788bf109e2345c2c687b10562036404f8083182207a42f7901a824703c451487f30cd219bc0918bf1006a022c89881a7193233c41a4819b18fe055408e80f901f63e840248c4a824703c45149013081e073c6088083013e0aac82e8c99056633c41ca840f1452404c0e78c110106027c15582c701ea0a2c82e8c99056633c4206832905b61cb468d8275024624443f9802f02aa047407d8c4b13c21f443f488f0839f048c0788a290fe6073c63f8155023a03ec0f08c4a881f03c406b80cf18fe073c6084395833a31fa091c33f22c632641a48a3319e103c62078ac918fe28a48098c630e7a2fc41ca8cc5082203f416387f30dbe1b9408e812300aa05640a6855d2432471c68a8c4b23f6131c15584a3240244e429180c901e1103e514901318c61cf45f88395081e33121cac0d9072a471a207cac918fe0cfc8b18c99069233c4207816b1fc92b26631873d17e203f451487f3202605548e48ce1023a0e54678833f15911cf663180fd12220b1c51487f3185a31fc0aa811d067e458c64c8ca70e7a09c413a8cef998a1cb468d4ca7858e19ac336847f00b24a5468d89e1090e2bf4688880308f21fac27a850d22823042488c043122130b66168cc5194e24d4670c0fd14521fcc08e833f0692458c64c4ca782d60b1c0778035145220740ac814d1a2a312c2518f69201a32bc1438c99036633c415691cc985b0b1c01a80fd14521fcc1458c2d023a05640a68d151896128c8064c2d8cde19a48988c99069224d239ecc6301fa28a43f98c7f02aa047419f916319320d24678873d15933314519c40d072d24461408cae8e7b00bc63f815501ba3cba163c2c70ccf1b7c36c8734872b19a433782ab055e453c64c42c7945220741408caf15d2404c3338c11058e2fc4041839518fe027c155905d159232621cac66718220b1c5f88083145220741408caf15d2010c5198d13202600bc0aa873d193248fc13487d10fd214a405c42c78cce30441458a29103a0a046578ae9008628cc01786690cde44c40768c9904d20e5420682c7034e0ca463182db010e06cc63f81550fa21fa405b43958cde19a48988c9905160a046578a29103a1fcc08c87590e8633c41b58349239a0aac488808b18c603f408e8155029a31fc62584110729244637286d9255e13a40d481b518c631fc3dec0fd0f79199e514881d050232bc57487f3008e30b464c891118fe0554333803501123e8407c89f719e22d9e1a4811c93ef1b9436c82c7037e13a402d4667805e0a046578a29103a2ba46168c9904d228cc021891118fe05548098bf116ce33c420689f70556199c8848ca5899a2ab60d58d1693ef326413480e705160ca489782db1a0627dc1bb8aad189530b6023828b1452404c334866f0072458c1219131067e0aac5f88581238e0534631902118952446514881d050232bc64c891117e22b265648cf116cf0acc8e64ac997e228a440e8281195e2ba4809819d036e318c68b84cd243124460d98911159233c2574cd130cd219bc07080d501b6037c6628c1117e231fc0d99131122233c464c8ac985564732519c47f15d128a614087ff005e32bc0218ac9189605345198afd0f9a2d9c5148d1296cf2b2462580fb16ce1ffc2518497185a3452514c0e101be28a46624b679592312c3ff80fb0e961d643a8866b0e862d9c68a9191085630b631c8d1096cf2b2462587ff02de48e44764afd989619ac336847f15d24a5468d84871a2211ec2c888ec95d319a43358afc95932b246818b6715d233125b3cac91a062d9c06e8b2a96cf32bc1358ac91a0632bc021802f0cd219ac5b387cd08fe27848fe8d1a96cf0554595c1d718fd2bf68fe91b495d310245564ac987d21d2c36f8ab38f6e0062556c28b227528ce135826f198a346c3968a3294c71644335866d0b2e167468a8ab31a2128de021826f0f9928ce8c08a2998fe27f60b58411253d27de0218c99236e084c85049e188fe4b9424389d3a27234424e8c7590e860b0c1b391c492c703ec83c494b90f649fc25387991a2917ae0cc81050bd524d60d98cf092231b9436c90cd00b521ee3cb8d1a8f7b055408e473da0ba0aac04f45eb809241c220ac7bd00310f5e335866f05b60b941328cae87a7034406e8c0a870f00dc88643158dbe1b648ce831521921cc218ac6d9204e1364062c2832009006618a8e6b018a00641f489d3070e092c20a85eb07ad0e1e00c83e9070e221473589d320a50e1e18a8e6b00320fa420a85eb19790c5633783d30cd20c5412380c5003219ac132887b191e1cf41d083eb070e4b0243dc66f07a619a418a8247018a00644e9836f192624d4335894b018a00641f486e70eb2401c1278911076d1cf639e866b0cde09941e98669062a091c73580c50032323c1e292c110f608944fe473d8cd619bc132831507a61cf4062801907d21b9c3ac83af1676329465543159cd60c8400c83d31cd6031418a89d313a219ac337826507ae461c37386d912c5274673586df0db2) (ReplayFast.packedGroup 6 0x461780370db21d0c0c981350256174c7d08fd5093631fc0d681af070e2fc48928cf10f62495c07884cd1419126e0008c2f006e064c0958fa101020c3409f85af189603fc68b8591029e060c6318103101a04f43ff901309362fc406b85fd0141126e186813f0b5e312c0a7859101fe00046178193006e04ac7d0818318c6040c09e88030fd63f542e9917b1a2202246089233229a46cc6894193800230bc186813f0b5e312c07f8d17032605a437286d90b020c3409f85af0936312a1ebc6e50db21d0c1eb458f806e1b647d081371faa014c80d4581a03646e4274449b81fe073a21bcbb30bf62f2a1ebc1ad035e13c43d8901a81ff000461781a501fd064e0008c2f006e19bc33690a3032603fe0d88c6301fe31fa186c001185e041c17cc15f2415041e625810705f2318a083c13f000230bc01b81070122060c0f58fa11822340c025891d195e0f5c1bb891285f30be409f8001185e00dc37287570dce1d6436c874302e60c340d881ad035e07740ef8d1709e233c41da87b11a06406c1d1812b14fa22bc838430f808e43e2186cc7f081e03fe0a78001185e06f40dd8cf117e2035c07f91c92026204410142f9800230bc2f1818718c63fac08181bd036206ec6788c7f17e2035c07f915685c70b8c8cf42f38946470a166c1692409089e0828fa0839f1b648a2413f9a3204fc68b8001185e1b643a18227039e1ec2113c6e50db204fc16684f117e2346468b822718c617943ab85ef000230bc334866f203604d41798247193218f463f81af19e20acc51042f3827e000461781351a2e0b3468c9125039f06bc0e742cd9a3204fc68b8001185e06b40e74227800230bc09f8d171a3206640e7c63d18fd04fe68c8001185e06c43248c7e8123011c04841238cd619b47ec40ff855603c615982b1193241746624001800203c466c811904ee09cc66289d11931000607f8d1301e233640ab8001189603ec09f8bf1039e04743fb812310420bca0e7c0f119b219a4337833f068e0d1464c8cf1059a091a09fc001189603ec02080ff1a2603c466c8157023200bc334866f01b6048c08e833f068e32644e89187048e33148da82ab1f39048e07d80411a2603c466c8157005e19ac33687f10fee1ff43e9847f236a120c688847b0b2204fc1ba82f9195d000607f8d1301e233640ab802f0092048c0e787f7061a0004608803f0f9a404c40e830f19320d1c8f7811d18c603e40048227072a2fc491f82b3099a2ab467843958cde19b401a8f42861f03fc689830d005e048c0788cd902ae0004608803f0f9a404c0e787f7009204643ac866f0cda1d0c01c830f067e0d9c08e80f901fa00ac631808b17e2329491f430f81e204644e88cc5007e33640ab802f0cd219bc1b68247195e0aac187400181fe344c18681cf0fee048c02480f119b2055c01786690cde0e546628001193200e48108c6301fa047419f834506da461c1238cf1195e346c15582cd146e2fc4809822a8003073c3fb8395198a03fc689830d024601240788cd902ae00bc1a391ef023a318c000800920421f3401a881d17e20abc113439581e2336408c89d1193247bc0f08c62861b035406f8c1103aa31fa0e7c0ff1a2620840e782f381c203545748cc5182232bc163c27f05e6234a0e7c0ff1a26048c0788cd902ae00bc36f86d90fa60114021803f1a2232bc60881cf00fa126c46982f30e65073e01780ff1a26048c0788cd902ae1f4c01f8c11008a3444335866d08f244e428b8d150c7e3462091c47f091e120c4e98d1481ff03fc63180fd01e233640ab81cf067e04743fc885b02321d643a18369024619ac2c78e27195e473c1ba8d0318962cac07f8c6301fa03c466c81cf067e04643ac874306d2055c08e87f3102227441ca41cf81fe318c07e80f119b2055c0e7811d0fe620441638c7f061a0e5639e8cc4861b03c44a58cd8858f03c466c894b058e326407f8c6301fa03c466c8157039e04743fb87df198a0c345f882af04550c3666282c7193203fc63180fd01e233640ab81cf023a1fdc410830d072a0ab449a43958cd219ac4f589ed22661ac465782f91a350c3616386e70db206cc16842c781e233648c3887a8457021406c809e839f03fc63180f119b2048c0ab8119005e1d2c3ab87590ea219a4335866f0cda1d0c1a38345193233c401c89d1048a461c82c824706da0b34662807d1a360aac6578bf101b2010c8e387dd0fa2025c4f08d11233641da07fc0f119b203fc63f81cf068a067467841cf81fe31fc07881190dca1d5c3ac86d90cde19b43a181cf17e20b1c64c8369045633c489282b3120a24040cf81931a2e163427889e913ce17fc4f242c781fe31fc0e780f102321b9c33486d90cde27441638247033a0b52163c0f10eb204643a18367045703fc1ca41cf81fe066c63f40ff81e233640ab811901fe037406b80d1198a2fc460889d1006a069c02381e9204246ec68c8c4b14c63d7a07fc0f119b2055c07f8202824709ec13b8cee820300bc157809f0b02240c002869b0f9903fe0788cd902ae04640178bd90cbe19a43358811102620543f9884101fe32644e88cc504ee040419f811d00021e5c3e88d1b08fe3de2080c0f119b204644e88cc504ee055c01786690cd619bc3369187048e0db41228d1b055632bc03e8097061a344417084790a1a304207fc81310b2)) (q (ReplayFast.packedGroup 6 0x192c12287e387be090a325c7570e8616240b680670aba0e74025864b03be315461c8ceb19760dd48b2464b8eb21d2c0ce86df0dce0edc32591e30d371edc5b4465f829a3d7a325c74325fe485a2f5c7570e8602d401d874b0eb21d440e690768a5b12742c0803b23b6012405a803b20e2051c108451397e613f45fd43878002160405a803b0bd60004890866b09ea3e1c2c091770a26103c37287570bde1d2c2e180b50cd219bc1c381af026a019c4d689af224a0914496861d121608946514513a24219ac7c387570e96170c8bb86df0dca06642fa8637092b077c3db40bb8cd613d47c38c8109f213f46418c8b0cd219b424e8455098e16045f1923f0fba1fd422b855d22ee02ec61081c306ae079461f40bb8b022f8c067802d093a115c01d86690cde448409a8c85090a02ec61f927104ce09146378fc504ea323205dc12b016a01248ed9070813f0004334866d0176027c640849508aa131c289858122562f8a289c6690cda125422a90f50cd63cc47c380b50dbe1b94641851f22f616dc6428c3f0a26139c3258c868a27131c2ae86e50db22f8c277923f0b061f749ba8c20813f0004334866d013e12742c08455098e144c8958bf28a2719a4336849d08aa19ac2978f86839b06048ec409f816a000436f86e50eae19a4335866d0e86027c250922708aa07347c385610cbe147a0e6c001013e02d437286df0a3a19a433684a108aa1d64337874310b21584849869b18623e5c0d990e319363d844098cf2813f02d42b081cd016a1f8c692809f036a1cf4263819b18ca124406a852d112e1f948a0409f816a1f8c61886e50dbe14740e680d5007e00ec334866d17e6020c42084550e7a01a403e849f1a3e05640cf81b720e2319407c84590aba184c8b885130fee0aac3ef809e8fc71b7c37287570cd219ac33687431f0e125487a851f08aa197e8bd822c839b02d436f86e50eae19a4335866d0e8634747c384951e6243d428f84550aba45ec2db84c7189e15846198e4706ae2fd43fb87df247d02ee05a80010cbe21ec46980bb039a15860d681b10d35073646980bb1a5a121c372845d0dbe02d428e86e70cd607346838561110a4bb4659830505ca295a2b0c6df0db21cca0e6cc330dca1b7c05a851d0eb219ac3378743039a238c976856119ba274464e8369068e2a422b0c66b131e30cc01d88e1093e349c3f18b8d0ac2205485347e38eae1d0c2c481b5214d07360178d2d007e02d466491c104f21f8c69381590fa21f740e686690cda15742b084591a52131c273923f17e91f8e84a855d039b05840eb8c4e817719a4336849d08aa131c8958581007e2ff424388f117d2034c13c80bb039a127422b855d0b022f7c0cc8bdd02c305343f140bb81a6127422b855d0b0200ec5f080bb17be45043f487f51002240205dcbe1010e09e4069848701e600fc05a8049201a058483880f9020a2f74298815717d63da41438be717ca0b8410980bb0afe20b43f648f18b02127422b855d016a00ec4828be1010e23c402a80b90fd21fd4400890117be012483888e1020a2fac0ab8bdc91e316048bb8bf911e20b6c91a8be705ca2fbc0eb8be1010e2f7c48881df17f524462f2859d101923c624e84570aba160405a803b17c2021c05f87e90fea20044808bdf009241c407c8105023e2f72469c45d11a6033c06988f10b021cb45f448d38cd219b42508455098e117446987dd0fd248fc47885810e5a2fa405e82db05c243245f348f18cd219b42508455016a23c2469c6690cda128422a84c708ba02d436f86e52256234c40087f50cda19a4913855d0e961b7c2c0890517c224045ef81d703b21052480c35702062f7431c8900920b1d2c36f81d383a6240e3da8018920344845fb48f18dbe1b94469c51d17ea139c37287590cd219bc3a1909321c606cc0d68f9706d633d46198813193903ae37286d909de03ac849832890f719a43368c83093a160422a8be3098e44aa32fc0010a4a194432f8c8722fe45f242cc6690cda1284913861108a9197e328865f00011f9e698859918a5197e372845d0dbe02d4292851d01aa00fc01d86e70cd219bc33688150d3645fc0cf81b703620264420845908aa184c034807d0942436c01580f90a260aac0ec865f0106027c3f391f88a2715743ac86690cd619bc121915310b221ec64f8513115f0984819487b902633e468082750a2521665ee8c2b18460acc5094841816a1a6c8bf861108ae436c26381d92256197a40ac6e50eb219a43378743036a438c0d981ad19fa30dc39e909322a219a433782471942204e1a48a928e7b1d5c334866d0e86116422a849f0b111a6e37286690db219b4277845908aa01a4826838782560e1a32fcbf717ea18fc5fd45e38f6e18da2c7c6df0db249fc39a45818cd219b424e9160899b34ec690859d18a5126e69584f91a45103e8ae840f0b2a165c626440f9a3e1674628430d809204341ca419389f613f468e41078fce027a078c499227100060008c2f01e2345408381b10cb631fa083c001185e041c082815f061a03c409f80370eae1d0c68b85852146163a09fc74b0eae03fe024804d0b8503c60788c7f061a04fc2d78c4b01fe103a078c0f1009632bc0338069061a04fc2d78c4b01fe45ec6888001185e1b643358743035e1ec44e786931f8a346a078c30d027e16bc62580ff1a2e) (ReplayFast.packedGroup 6 0x3e8436f87570dce1d6431e8cd103d207cc2888c5f022e0edc66180cb05fa1b9c33486d9037204a4660836d074632441688a73162208944fd4097988a07bc3248cd08003000404f8097014e20542c08160814f027c22a8155014e080a0c9c26704f209ec13a8227197d029e4088001014e42542ae8455013e1fcc047917f22421cf4263819306ae0a042c08457061a313c3298c5288af0004053917f013e319c3298c6885030004053917f013e2fe45f08bdf0c7a07945fd4193a0261fcc81f80a082c3025c04f80df01ba332204bc1610002029c8bf91210e7a131c84a855d013e11542418bf901ae064c690809708ae31a20c9c001014e45fc0b08bf90db2448439e86e509de131c3358f87032613d48958c18812f027c00080a722fe05842418bf901ae1b64890873d0dca13bc3968d3d08aa055401784c7090e14b460c923f0fba404c04b8a3704f632e41408ce68a5b0004053917f0db2448439e86e502c213bc39684831a7a2fe422a90950aba027c01d8047058e408465c856b18a5120e32a809e88af023c893921888ab0004053917f2242027c32a8c3682c30004053917f2242027c2c0845502c2069c0008581014e42542ae917f013e115c2f186530c8e30646348d3b011e45ec3f8915b0fca48ca22bc09f02aa05840d380ed0002160405390950aba45fc24f912100761d5c3ac804701120b1c7d080f9022e059489c807f0c96456c133828d08ae14c424184871a59115e04f81550002029c84a855d008e00ec0448fa101f2047c3fc885b11b619bc33491310b02037c2c78c9d068e33720b0c0ed0cde19a489880010b02029c24f803b08ae14b446d90030dca1b7c026851d009600f4024809f0ac2055400080a722421d0c3ac836b22fe19ac8ad8161193a33d462783491ebe24bc230892482c3000405390950aba45fc04f8653090632846298cb904d20582296c09f08ae055400080a7224219bc33491310a5a42542ae917f237604943fb87f910b6163c2f186530c8e32846738d3b04e645ec690804509061f4a2f1c09f0002029c2c0917f0caa34a22c7c0010b02029c8bf809f00ae037c2b08d2919ba0b1c1c7863d19660dbc6958d0722f60bd40e944578002029c890858122fe027c22acc370ca630ca1adc6690cde334c8989032844f1b9c33486d90cde32441ad9162814f0004053917722f2027a063c049044d029e04f8001014e16048c440a788ae19b400086690942115404f86e50db213bc39680a7199a193c66740a788ae000425086d90cd219b422a86e509de1d5c91387430b1204ac098803b018e000401d8457094219a433684550eae1d0c91385890262435c8c386d90dca13bc3f3858f013e1cb440a84c70cd646443f68f310bc6327c15787db014d1f9e39691a904e209ac64992eb191d178e2f182af0c9e32822f1d1951e5612143f3458f9002027a22bc00100761d5c3a185e3093a160422b8589026204ac063858e8fcf193c69040c78cda19bc024802b23b6052483880c703de491a2c7c0010bc6127422b87570e86162486b86690cda11542c0803b0dce19bc3f380b50b1e091c82c90871f49163e04f866b000212748c88f310fea1fb48ca8581100200042c0858f013e0344334866d093a1154263866b0cde48fc3ee87d104ce22ba3f3c0010bc6127422b87570e86162409581310fcd204e89282468fcf027c0008581093a19ac8c88f310fea20043f3809f01ae00b43358001093a464479891950cd219b422a84c70b0200ec337804701d200ac03f808104ce204a40ac0dd01ae2fa2409c7ed0f9a404c050880197ee193c5fc47f5a5e6347c2498d248fdb05740a78c508fcf305c3278c188c9701140218cb08bd71f9c69045e3a312027a2c7c031005a2f922b0c0df23ad14b601780311845074e36f86e501c607cc28c40bb9a72477c692409f813e000405d8c0503a616048bb8047007614b489081cd038514b60e9917708b3321c3268c8483a7320c8be917f0ca2321a080c4bf1f4102ee00080bb08b204020c9c50d1f0d040693e849f0b1e4a548bf91210e7a127c3968581212a15743a587570dce1d6433486d90cd61d0c90986c5245a14bc133836905a604047c381928177000429680bb0cda19a4250845500761d2c36f866b0d8a14bc0338f8703a6240a05dc4a1017514b6296927c81771b943ab86690db219b43a1845708aa08b430880ba8a5b000424e917700761b7c36c87310a5a011c470918c8a5b305c3268c1882032ffc5ed8c0d1816301c0ab9265068e036489381008937019c7e24459893a3dcc90988eb04122da20eac74b0eae064e0ee81d50b8d03ae2c7927c817706b4277409f8002027c05d800101d6115c24e866b09ea3e1c0c9849b0cda19a4034909508b200ec0e9c74b0dbe1d5c0e681d903be42fc29640eb800202d40e9856101d514b62e185e281d719ac27a8f870326126c05a87570cd219b43a180eb0b1218440da845503b2436a1c3c74b0dbe102c3db40eb8cd613d47c3819309361d5c36c86690cda127c22a86e522fe13bc0cd875903b2045c01d866f269600ac033804b0dbe1b9c334866b041246fc36280eb0e6d074e00083870eae45dc3a185890a5a127427a816d0cd63e1c3a581d30c32171c2ef41d38eae45dc3a185890a5a16043a586df0bd6082432581d30391192e03386690cde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2460278be3000210845ef805500b202445ed80d317d21cb45fe819917c2040c09e880310ea119c349888517cd02460278be30002108422e8bdf0e961d5c3ac874301222f84081809f09ea07745fd85c71f4e06c4000842f0dca1d5c36c874309e22fe490085e517ee16142af8b9e809f0164066800101ae034404b804f23622f6c39682c717fa2f9c09d8bf308421a4c0938bdf04022f84081817703da119c285919683db04ec5f98001085e1b942c8859d0b322fec5fb8511094605a41c291e682ef013c06b812717be01648d880d117b6025c1638be70e5a2ff409d8bf30d2605dc0008421008e03343ac866b0e862f740f6859917ee128c80189d117d60da45f2834706ea29aa100c00102762fcc210809103d22f745fd859d03db397c4764177800219a43358039137a19d45f2412781ae013c0688bdb0e961b7c0f681ef0829013e04b80df00aa0334000842f0cd219ac3378743006a44c4027856113ee32740238089058e33d47d08cb301f205dc33a8d2d0452094c09380c703da08046198d070ff20d2442d91cf03de337429391aa84a719bc3349131193a000421786e50db2452461991cd05562eec059412781be013c04b80010cde19a48988c9d02ee19d4696828d0ac2011c01a80891f4203343ab8759022e049c0dd807f094e46220e9c28d006a1d2c3ab866b0cda0bd40e981f3244a3d8c0b485c08453037c02780010cde025c3349131193a15841638cb3008e00d40448fa101f210bc4fb8055019a1d2c3738759103620843fb8201189e15b411483751a0e337417a840903ce032c5b183b52285080667a803504a505de06f866f012e19a4898804f193a15841638cb3008e00d40448fa101f2000421789f719ea0154373875902ee341c1d78201103620843fb8229189e094e0638b67186508a602a83770ad908061098057019a19a43a191e904520aac1dd80b3205e2ca20bbc09702ee0a2c06f866f0cd244c40278c9d0ac20b1c6598213008e00d40448fa101f2015402b80cd0eae1d6417a81ed081244bc0f381d3189e045c15581f31efa08a469584991036349c3fe8597027905de02780df012e15841638cb3000210bc4fb8cf50cde19a48988c9d00aa015c3ac866b0e8633741b28343154e47a440e8857071e473c1278d0705ea28ba027c0d1009e05dc60b80970e5a1e5460e417781a2013c0bb8c130002025c3968c1d0cde19a48988c070cea00d4066866b09460804600888518121a4c4df9003181a0dd4570420189460004068804f02ee304c21080970e5a307433786692262301c33a803500b203343a5804902ca400c03f8c0d04fe3024349820110f210fc2ae91fb1fa20062100c21300ae20b44118255071247a204fc05500b2027a0bbc04f009a0c34284817701a2013c24b830d0a12306c89c8643182d05de10081f703020e5209dc50d0619013e09d804e82c30d247af413b808e00d404481811f41013e023803501123e8404b82c70e5a19bc3349131009e03343a587590276058406582db11ea0a04186825301f2000437287570eb219ac61e81171882310c6268bd30376084c210857f084a17d40bb8826861b19ac33692448503025c04480cd02c2032c09d872d0e96315c129c1ef04a34b4400c41618276025c396874b0dbe14440b0825118ad058609d851102c21d2c36f8c3d04a307b420a41618cde025c33491310e5a022402380351f4203e409d84f50a2214340b087590e861d2c3ab8fa7058e094c0f6825084a700043ab87590cd219ac08b8c4117a606ec33a8b731789094628881798e961b7c20a4177800200cc334866b042619d43e08177178905863ac87430e961d5c7d38097058e013c00080330dce19a43358cbb194631ac62a8d231a7e084c21086750d2611945e2887f03da1f041db8177164d04ee04b8089008e00d47d087570eb204e408b866f0cd244c407c81bb02c20b1c02a8059019a00040bc80cb09ea1444286813b197632c4210859d013f027c09e413b8eae1d6409c811701f2025c02a80cd04a2465c09d840f06ea48dc1458ceb0b3a336a128c09700b2200c43a82510c7a348a128c0010842118c232859d0e5a34fa0bec42108c505e633780970cd244c40448047006a3e8407c87570eb204e408b81bb02c20b1c02b82db05ea05f44028179105a317462d8253247505f607c8097058e011c02a80cd232e04ec2c8812302fa0ddc1ba8d0519ae18e414581671fc6342a0bec0f9195a32c41b88639195232d4145923682f3025c17a82db011206e402380351f4203e4163866f0cd244c402c8057000220143ff882d101621cc1288253195a32ac1d1817d02f217f42fd80070875094e3378669226200d402b80cd06ee0dd464b8cd704260a2c396816704a601fc68784970d263412128c86d105a0a041288c97247632b2140ccab24763252128c3a307d9058604b82c700aa015c0668ca11972084c0b080cb05b60bd46868377044f094409d41618272015402c800109ea144428684cd1a4204f4210809f900621d4231409781ba1d5c3ac83d3102a011c04480351f42025c09c809f199e06a4053c1bb022d027e06e80df1992000404f855f199a128c2b28c2702d248c204fc81507a6011c2fc803501123e84000842f0eae1d0c04f812b0b19027e06e881507a6037c66480cd012e04e402380350112) (ReplayFast.packedGroup 6 0x326a04ec00118be333c61381030aca45a202bc757036a000421787430b1a05b402c86690cde2ffc60c856500ae44c460591c1094617642c8805c80af000402c81b5183215940d98c0f21c61d643a18f61013a301a00cc009000210bc3ab87590cd219bc3a1858b003244c404880bf0366438c7b08057182e2ffc6078c070ac602761a48a9a80af1d6400480190122027405f81b30eae06d43a1866f0cd244c47b090e3000210bc2c580d5013e1cb402b8d39186a327c67c8d310cea0d248c7409f8eae1b942fa8001085e1b64274901b1a51015e33780090cd244c43ab8001085e1d0c2c5809f02461cb402b8c371846469c61d855f0229015e000842f0cd2158c02b8d2519e6326c97091bc80af166402b40bf809e01540008c85184230142b180fb01aa047c64187f1013e048c3fe863919010276337866922621d5c000842f0e86162c02787590336069c6428c2118de301463c836b0ac6025e1a480d51532320c39692ca8123002401a87570eb2011c02c81cd022d00663ab8001085e1d0c2c58009009e1d6436c801918ea321461080d301c23014641813b00b2027c64081170b3206a40d387b100ad006600487570eb2066c871811700b200640488c170b32025a048c59101aa034c6648ccd0246166466340198122025c06a80d31992027c00c40979816304c05f91c081231d5c000842f0e86162c3a5845d0b8600640698bff00ae305a02cc0350cde19b418740578002158c5d140198eae000421787430b1643bc5d14009809e0154000842f0eae1b9c36c8743012203640808019013e048c0048cc718ea3114666859914fa015c0d881b7184e43bc16a80fb0442027450a4057800210bc37286d909e2025c66740098032040404f81230122033c0278001085e19a4335872d027a002444289fd187e30146428c8d18e24ba464083770b3231ec5de911103ce0b0c8d781c0801304f40808091019e013c000842f0dca1d5c37386d90e8600241638c051802305c53e805717fe46bc0d781b1180e0b5c60784f118321ec41598a1880af158c8b24009827a00643968101013e048c027805500b2015c000817713fa321463892e9190210842cc8467245e220c00491ec82ef00643968101013e048c04880cf009e19ac61f8c0117a607742078ad6827b006408081278e5a463204fc74b0eae027c2e140198202024406c80cf01b6013c6418c4f182a33241638cb3027a33741ba8127070e0062093cd27189e1d2c3ab81dd024d04f61638cb31a4e313c3a587570822076c68381dd06ee049e69585c10b2e2afa080c1270932024406d810101b2332436f86d924fe1cba093c1270122033c06d8101182a013c64186df0dca077428c41278202024406d80d91992033c60a82c71966011c0278c83189e03343a586df0eae1d643358743024e01c4253849925da076c0e68d0703ba3e9c1bb8d2b0b8e1ed45c98ada824f0b1c659804702da313c00086690cd619b423c8127200601fc66e8285051a0dd464e8d2d25da19d457041278e961b7c373800f019646fc1284101819a000421786e509460404093920123ce05b430885e0824f0004093809101b2033c605813b198e1084622810102da128c02c874b0eae13d428885c719a217642ce855d08c647dc43f84cf0fe6333c1ab8579184d049e04880cf020204f409d872d183a128c026812322f6306c6008177181a22146048375024e164402a874b0eae1d643a88743039a300c83b8085101a06c42f28c18824f00043348039024e24fa0bbc59102da0154066828b08223df45ff90351ebd04f609e872d110a05dc60e8c130d26302209ec72d094622144fe813d02ef128c0ea8210827b0004334866b180230746048c0d06ea250c57089410cea40441428c06824f19d460341018946024406c80cf009e0334000842f0cd219ac6028c75008e04ec39682c725d204048018039259626f2080cc8d0f2e31da04bc4cf0abe2dba048c09117e6013c5f1809722f607745ed80d517ea02fe091809f892e464204bc09117e601345ef804f17c60334000874b0dbe1b943ab866b0cde19b404f85910b82025c24c8bdd08f223b427a88051006208c3f5810117b6147c0698be90e5a2ff40bc90a703a2102c471806f00722f845f38be5010e49bc05f82ab05b60ca2080c04f17c61d2c36f8126813f2fec3a587590ea219ac3a1812308562fd424c863f17ed025e0278be3000210bc3a587570eb21d0c04b81991f4e06c41eb8bf8812f19ac0488bf30cda1d2c3ab85c1093211e40278be3009a00dc373819902560402048cbdf01222f7407d80970b3a1864000842108ba013c5f1874b0dbe027c2898bdb024f076c20a4097809e2f8c5fd809703ba2f6a04bc09117ba00042108bdf00b210bc37287570db21d0c06a80d317ea2fa43968bfd012e049c2c684f117f204f433a8be520ba0b0c8f1901b030e072209ec0010aca10fc43787fb06ad049e0278be301a62fa45ee8055036e2fb47af833f069247145f2409781aa2fd40698be90e5a2ff40278be317ba03ec000842100aa016421787570e8616442cc859b17ee05b425185d90aba16342fc819f17c2021c1ab82210fe21fdc404887702f610fc33988fe81232f7c04885910b3a16645fd8bf7012e2f6c06a82cd17e9025e02781dd17c502460488bf5009e2f8c0d8865117f1)) (q (ReplayFast.packedGroup 6 0x2434173824f0f5e0acc746403b80220c1c4bb8015806a00ec00880610ee2094436686f913ae1c4419f8129006e004c00a806f00e209544ae84d50e6a2514362812f0f0e372485d89a308ee16d42d5858a80c300444bb806b078a027c0088129122e018403583b90022275c3bf8389002225741f582b70da22732035c011126201ac03681d3168d01b609e806d00e21784037839b002200dc0bb89a3045217441a48dc6827b01bc036839b002201c42f08177002200dc01d8ec91b823b342b189a2813f00444a2406b8022275a030c931002304f4182801100d6248c86c892100c23ef2035c771060a4bd43a7813d0f561b5c3db87b5006e00d418740618ede247c006892680af015c32b865b1b5d015e6ed865d1b6100461828fbd00ae004409e806d00d600e401d806f00e21dbc2f0809f00c20d2474b8e930ac6195c4b48e950b9e33dc4ca90290a75027e19f806d00de0e6a030c06d00e2178402b801100d600dc01a803900de371c6db8d47056617444b480611211015e008830500da00dc01c807106860d1437b87ab0ede17843cc8dbc80230c147e1801100ae0d1c182806d007201c42f087991d3d015e008830500da00dc03886f70f561dbc2f087991ba1004619f830500da00dc037801107363702008c33f00da01bc1cd8039060a3a441a5834100763b241b6809f00da00dc03883610bc23b342b18795002226742ab80571211004632b87951d961cb4008436d867e0c1404f806d006e00d401c803b00de25bc1cf8d611d923a4433a82250022241c37b851b256a1cb42768ecb09962592187c1eb03be0702186c129002601bc12e92b8860b04f40948013002a01c418287170f0e3ff47e88b630c6611da182c3d100de0f741dc813d013e01c436286f70e221cc41838129122a25cc4a6893705cf0a5417342f58ed2441a13fc77d113900460088ed30692372a09ec97b027a24cc04f89c700da00e401d807100c2243c1128cf706c2269c2f0827f0ba23a8a09ec6a302790b0e22688ad1fd10a0637b87110e6109fe4c38439134d08862ff8870822b1bc408a40618642015e1ed851a80230d0c02b400f80c20044007801504424a9a12ac03700721dc41e08f4c84a70cac0f64251807200ec37f868c845301b401b803900e217842e88dbd1d3e0d1474b41d580824242094c12903aa08a43b789d6845304a40ea89d700da00dc01d8071045215242ef86130b0d08a601b803b0c261632110c03900761dcc100c6f50d1907b6330901683a701b401b803b00e21cfc0e941d583aa07b40368037007601c42c5871f0bbd07b639f925083ab1d3492841d38e9a1e242ef858a834338bc1a48e4c831f1d6c2c641798e7e1d342c641618eb6162a094c16102f204a20bdc61f19d105e60b0806d002a01c40bc895512761e7c19785e10e3e100412c862d132a3fdc30c86351332173c4d0847b131a151423085a31e0105e60bd81a103a6003449c817912821e1c0c741798c3e14fc2e8817883a714fc2e889510c3e25341fb8ff712b605e63bb8178834306844ab87891eb225320d0c00d127a1e240c7cf59126d05ee0c7817b1299063e006893702f718d4841417982f200344ac809f12b905e649f809f128905860b0818507f905de4a28389126105864a489a7027a43a4499838900de01b41cd8037007601c40b085e11b85058609e8fcd078a01bc03690e907360fbc860413d831e2522094c949134e00344b041158cc21f2c41790688203061c7cf40cd8ece420205fc6bd077640ea04fc76d0a55027602580470dd61b84182409781d2125c28691eb08f102462d8845f23dd015e1a38dd280331bbc40f4009809e000421787570eb219a433787430012006461f81b5035a066c0d98c53183e163408b8c490aca016460080d300ae311462b913118823d8433a91bc80af006406a80d3189e1cb462240558a120c3200cc009009e0334000842f0dca1b9c3ac86690db219bc3a18019035a06840dd81b918b2321c3d88c79076a015c8988055190613a406a84c9180a2c0c5c283a32596074c63d4055809e002400c81ad0cde19a402b9131034231640dc86d90e8606ec3d88c87000210bc39692cb0122301404380550cd219ac3378bd103ea238c9744055809e0154091830d0a1216447bf8c8a812319bc3349131000210bc0d6872d259606e436c874303761ec433582c702764ba45e84057801200640d0804f035a06e43ab86e5037617d463a80d3180a0164095812900ae461c92f40578db21d0c3d88c870dce0b4463792750cf900660048035009e000421787570e8600640cd81a703523084643858d0aca015c63a80d3180a011c0e64057809e31e46108009000210bc3ac86690cde1d0c898809118de0dac04b8c0480330064004804f00aa000421787570eb219a4337811700b2015c6108c0501f603540698c8318ea128c898872d110a31bc9658c71013a06fc63c8349023a117c8f4409d819a002401a8885009e3084000842f0eae19a43a18c870b1a15944cf916520060f0a02bc7570eb2045c00c8009006a0154000842f0dca19a4337874302da06d40d990e30b1a17d402b80d501a6027c25185d90b220274898872d110a3d8405f8c3719fa058465040bf800210bc3a187570b1a19ac21b901b098e3f547d0804d184a013400080fb0aca08844958cf30692) (ReplayFast.packedGroup 6 0x1ebe18183ec8ef71a4c52b412582aa04923bbc285051604a21cec0d701a2350a0b5c16b04120e7238bc1550e2d1dbe01f8d748e7b034c06c8d40820f041c908473983ca070238bc159029a37ca05cc91b01711c160a7815d1b411c0633786d90eb243ec09446cb821a0522092d22102491b261bb912c8d3b1be446a44f389f248cc279817c84e31a7476182711d311a7613982771d1d1a36137827b1c7118e6722826d1cb9142e0f285bc88d3166431c850b08d11a1e3fe86388cf31b3c01540bf865a0eec05f9321056d000e1708002892b12543da4445888a00aa339c7090fb118262a2909d10a118162a485d30b15090610c82408a3b1b9436f851c8bdf03bc24e921e8a97152c25e86070bdd17d6012801f0551179e2f681f48bc7118447288a51f211766196832f14dd171e3028f8f0db64742105c20b02e117162e28e570cae39522e2c65d0cb63b9a2dac04b050601fa2acc88d0ab116c60f5841687570a4c1d545ab8ece1dac55445a38cba196c78f45a185ea230c79c42b3856619d42b6459f81920cf2036ca9d143601b458b4031806600c40168d5c8b3719243208e708b1f2e4c5cb458da072196c32e8f028b032adc1958a788afb0fa420c4573866a090a2b6ca270ae6277c2b687891eb2280a2b6ca1d0ada15f43168a1e8afb15142b686190afa289431a8a110e1204bc23085cf14161334454857f8a4a1abc76f457393e615b430c86330c5a18d450e8a1f142215cc512857d9fee0fe450145738f0a093c230859f1ee915c62e784cc8adb280c2b5c3f91f7d0f1e3ae8585085e00021d8c3c70ad5064619d8191076115ae5c88fbc8ac3150425684390e0a2be428088c50c7e22342684557967202ca280c43920fe1c1211bcf7b0882389a11ac289051e04a20f6c56d0ac215c42b9874d0eb61d1430886130c0e2e2c5e78b3116d2421445988b1204a229c0f68aaf07aa2bac1a0830f065e3d4c111838308ba15ac33c820917aa179c11b8a671b920fac8798bd683db184c29e85570ac2181c5e786111716421445890670ada2cc419681ed17aa0cfc45b8ff11166224c30d89db0ae215242b98aeb041208d48218a6707ea15f428086370192442c0fa8a2b02e62ee22bed0851162229c30d81390b9e1682280d04314ce07e40fe8173016a032445f8501173908d63a283b916761c043468235075e02a40c181c08adb1d6c30986d316d115ae357860926122f522b0c5490c262f0a2abc5490c261df45e144a9865a07b2220c6b926110c4e9b48588850f0a2c14382ce84d71bdc388872e844f183486140b7830e3cf2002d21b09961102001c26b06261fa405b8003000a089a174c4a905d1154e10484168a9f0f4430b452d9e8e4842046c08d016514ae3b088c90f35149e37a87348a371e743bd4513896a10b2286c32b21e513be38e83ff264d08ae06c826b203e08aa266c78108c21c2431084af0a8a3cec27f400f801e421a0e6c00f0399031e00780c683c7003c0f144b7801e47d2250c00f2145121e00792808907003c7f34477801e3dc2232c00f2171118e007873888bf003c448418d801e063211fc00f047d115e007910088ab003c25b4239801e08e2226c00f1e6d10fe0078e6e8877003c9a04435801e1712215c00f253906260078188882b003c9274411801e496a207c00f2005102e00790b68467003c11943fd801e3d421f7c00f20e90fb6007906e87b7003c83b43d3801e41c218dc00f06350f0e00788e08783003c7ff43b7801e3eca1dac00f1f450ebe007854e8747003c7d0439f801e1b2a015c00f005501fe007807e872b0ac47ce438f8eae4d840004387828a07f21c2c00f09463fca072c0e701c908863b3822086db17ec44542138086084a05fc293017d0dae1dd904a843f0fac10f425f8776097a08ec14d023905f6240817c806f126401b436987fe25aa1b3c553267d0d963b8868686971dc41b243418ee20daa187c77106cd084e10987c6861b1e0c7f743058ee23d8215bc7690aad097e3b48fd284ab1d943f0411d81f60472128c9b90bf62692114c065009a0124034873f0e8a1dbc99e421b8dae1b6c28e41d38e7e1d142e141778caa1944740415789421144362413d91b22094364412fa10a40c447b409184260242094c77106d103f635f9046817b0ac4115409f801e28b2038c57d02d23e2a037c4611ea501b65d882250ed21bc419f82ab13520cb414983bb00da1af405f931f0aae22f4463815704ee2d4c42e883507520ad415c80fd22e214c43fb847f0fbe4864263843508b601bc1ee8bb680df3a6c3f78ef680db2edc35783bb17622ed437b870f0e620c1c3cb904a80d70cac1c482f480c30b3c16a8219048900ee0078049204500e606a84f9017900de2d98429004e11ea01ac02309724d2c8b584f0802b1dc4204836306ce0a1410d82428027003c30881350ee20d9c343875b0d390046007929d0831003e0308771006e00e482080110252245c4ae8945002a410c43188cf0026275c030800f138200d43c39155139900d600889d7168e25da00ac01112ee275c030877107724bd43a78b46802700444eb80610ee20944037807100261b147fb897700c200dc01c8015080e10241b140138022275c030877104a21be401d8711138204a448b8035002600e40378731061a097c4e686b112ee0954190895d128a))) (q (q (ReplayFast.packedGroup 6 0x1d0c3ac8757078d0c6e1ca85a306350e562d18e870c8a39f213bc2770729193e06c827701790b8e36186c100fd021e04382e2817b0ac43ed80bc8a0b4bfc5b444458b4e0ecc153844485df41ec7bb82ee873f269430089828637195c3208e808407195c6f841238e4e0c6a083c7a5097a0e7c46140b981da203404640838106041a045c08b0cea1d0c36c87b1039a07140e38123017223243278001085e1a7431b40b98eb21d0c3ab87510e960f1c80d805b190e34c463485051832013c0ae8637010e13d405c41238eb21d0c3ab87510e960f1c48080a9190e34c41d180c7009e46240ae820301f2314c091880f0d0e3482327cd3b1916193c69b46758942022a287c3af219e00aa282c2f903ed0b2e143841c857b3c4479486751d51022e98c82bd01160be40e242bd91a6022c4828637057a07d42888650857b194448286370a5e241431b850f0a0a23941f8808b038e0af41658f6506371cac19088d88597022c0e288e5083a059c0e380ef013e24141f886370a1e0fd4299854300fe0e4459d8890857b071c0e2901b118e3d04098880312260c6c15e82cb093a1bb43a087530b09244e077841d013e150a401c8031055243e29985351ef9022e46989050116194429786368117234c487890501161942401c9130776200c5464913964617f45814911829e080a2d8c29f0e420c02045c1eb0116072c48880f50c6e16c414585331ef9244620c88e48b6323942d888d2921f243c469428786421bec47482d5050e0a64122490f91ca07ac98748c5918e2312486c1eb11a5242e9c18bb6811703bc045490591ca102c482931917990bfe12d82fe9213003457349078e5a1072482c9050ca2061c8e884db038d24164e288e506421a04328841d0eea20dc2d2839a9203229480d48f58cb634c2254c79f095123c62e785d1169123b6541908514f5239698c8b6891ab17442e78ba48ca3194478e48d391a62352470c187259114e629c853700fd169603d85a48433086414290fa91ab235432086491d09236e14c802a8ca3194432a864d1cf9234e31d88d291b303bc04648d59e4a196c74448d38c9a195474348c99786186c5e748c78c9a195473248c59dfa196c73343479bb23b6c1a38ea081d303a426e48c38df63ed245fca67202a2cc2118c335046122be028873490f3192443c48ad87e207e2454c001099e13245fa48a5800210bc05887fa913b1c5417d87308d7f129c25187328d4b1c3c35f86a48a471c4c291489b8946495a44bc4a709461cda42bc49f10ad224e000848d090234922d6cb310b5a2baa448cb3114562abc5338aeb07120fac10f91ff17ae4c4c5ea488d82064b62445c047009a139218ec31d064601fa441cb7f08722f1242fc6f910bd21fe25c80ca90f7197473b48798c8a39fa43bcf9f1e7a130c065487587ba185a439d2b714a521c643e846690df15d47c545d98206465a01ac0ab0069005620380148b0317642c041778c7605da134c26922b11c160aa870489771c4c44d43698c5a0da21b3c4bb06cd043e318810e824300bc090443b8df210ea22ac3d908a906263758188846b01fc2088234900307d42d781fa8a5b360c6d98df51ab614b447646d78c6213921b8c707100213c21b7c37106de380217ec6d70dba0bf22bdc23b0af521b61dd8b0290b3216478b485b89a60b7616e8b9a81bb0fe420d40d581ba035242cc4fd1b25215e25184ea90a318442eb468584821a14376473d8e861d643ab83da81bb037439e4841838a070c05883e6906b260c2fe89b8905728342fe8a20900b201459f482780d201942ef482581c6070a411c4bd0966185a059ca7114fe0034534400382a2000a045c08b016517b62f686168ab700a42ad48219b7e35c41728dd6903f1b6437284e88ff71b6437284f08ae715cc1874445876a11143fd4679a0aa064433c45738ae60d8a40ecee316a11f9e3ac87570fcd0e7e14c839e9037104418748159a122d3a001c37500051dbe020876e8d970cd409442c982ca1b2a15dc2c9057510c603e843085af1b6437382d6901b0af416586ec90171b6c86f44998dae4c2a23ec49908f9202610c82468af71dcc2bd48058bfa2d72401c5fd1545200636d882a8ff700ac1d7842c834306846d18da7068636a2047cb331f06023a1a2c3450ff6373c1a38e9c868b1fec1a283431b751ffe52c8a5d14ca133452f47fd884a2c7c58584cd16451fee74a8dc506923b2a3e3c045008600fc6c2402d805e00cc0168d4886b3444c1ac87c68edf01143b747f9829e056c6a78dfb1c0a38441598e028feb1264807438f8e860e3a3f5c7eb1daa38541ba8eb48fd71fac704836f1bfd1fae1b883771d591fa61b883771d610e761b883771c71084e73c8d7f1be239547118e631d0638d473d8e3f010e040c1a186750842084a139c2731e5d063e3a3818e84e70e7477582731d491f9e08b83a28fc319b4822447b8a3e139425d847a8c73010431c47df89fa3b823ecc36f1bc9001e01987d10fba133c901800721551f1e337875c8f830ab42b6468d831600aa31cc045008637f20d0c1a1068a0d1c71841958146065466f45a38c92168a285c50b0b850e7613a826f1d15065619a834081bf1a3431c40db876e065206ac39d1af2033c6a940d181a2037c06d80d51a81037e6ac80cf1afd034606b80df01a23512118c2310251) (ReplayFast.packedGroup 6 0x10340db91af0376069447a804f062a40cc04c81531e5d026637286e7013106de03a819f04d210340ae872d00aa224c11582d50e5a19a43379131062a40cc0db8c850f2a32320cfc07505160abc8d7819e855f0a2c15782d5839a0702157c075051619a43379131033d0a2e03a81bd037e06ac14583e3072d0a2e3a586df072e0f7c1cf869a84d30a2c0d8c1b1055d007e00f92ae82ab00240aa8268851701d493e929722f9057607a815c833f0a2c3ac8743227d0576251840e82432c741ed407580ea06f487b8075036201d436f86d902421afc8e1412180ea048425b925f0dce1b640dd82d5034a1d64334866f1f2e199c94a80c5120e0d2c8a3815c8133031c0f78098824306f403ac0750db21d0c32587aa80eb04843a586df0eae1d643a886d90e8601d40cf81b50d7e1f3c18782d880eb497c32581210cd219ac2538fc523fa01d421890e10c221074416902916d1192e92f81210e961b7c3ab87590ea21b643a184a71f8a1f3c87081bf03560c3e30883db11361cd20dbc95b000200cc0278f2e82431b7c36c8731024212dc0db82af833e06d439e41b78cd249ac36f86d90e6a401414491bb0eb20c3c3a187ab0b46000448382af09c64682090c6df0db21cc436f86d90e6a01540df81ab036e25a44ad86df0db21cd4802828904ce03149358001006624d432587cd02421fcc8c192691f3a46b4926865b23de327a1cfc28b0e961d5c3ac87510e8644ec89783da82431d64094915f02410ab609f804d009225841cf85ea812333f46678ce71972328461b8c69055a02423f3cd310fa7195c694473d8e961d4439e42d38dce19a436c82d323aa15b239ec1dd03b21cf2365cccf19720b8460c455f8abe0002134c89304da1b2c63b826918dd09b6136827b04de32a2136cced04da32f23dec4b713a246ec3ac8129000200cc00486cb0fce22140549033228e1f4c63c8c2b18c21fdc3de47c18dce1b641688001085e19a467e8ccf1a7a328482787c082ab000401981548fdb0ab41588be481d3128c000842f0dca479c0748063001d1f8e415865524b10d661af8246858f0004217874b0eae1d44334866f0e861f8c1ac41559e5e05540ad8c28855f1b9c36c82d10fda47744f1422b92ba0b1c32541218b4632146108c5912b224a4090415d800200cc67c8c6102ba2fb464a8cc11956122c1578043045523d616b80010cd2255222cc4590caa23d24b5c65b19f125a60278c7501b22f8a2afc55f0aca30d24b2c1cf203503860278c8301c231d24b0c0010cd225fc4cb8439135d24d649a800082bb31e40ae8cf88fdb1d641a086e70db20b448a341538fda054a4aec045007e304a4add1cb23a52566000842f2309255e69d8d290c8e321a4aacc6f18f22f8c1598c8c92a31b7c36c937682a732140a98c3e89e735ec72984f31ca122ee16288ba929b175c045493f92e21ac44ba489d8d2626c2416c6df0db21cc499587348f9f1b7c36c893e893701a424d426998e230fc0048001006646543e7882d25d209a2365c6cb18ee054461f46cb829e056c623425d81461b2c12e433d867a2272290c7110a41200e0b292051005252e0068aee92930c6445f45278e22149a07bc6f50df203dc8ba8736843b34d436582a881fb1b7410e80fc928b15e42eb493f8b5e24fa4a1c3af0b1122be38888ae92831bd4949493f8d7e483a49ed33b25fd008672783751c75005e0108017003e0a7422b4937892e24da49dd2910e6e1c3c8fe493980f601f41cd493789c6459a290c7370a421cd249ac4810916347a48ac4f914a9216621892288d071cfc48a42cf859e1a0c16a44799eda11e23f4c8590f321fa2346c68d0cf1245e48b8b2490b3371c3ca8dca8c0b2a241c48ac68b7b152424b849d0b7a1cfc30247e98f2e378207ec0fd04b91c5e3898d990e691c1639a87370e1e355a07ec0fd04c90dbe3f4836f1c19082e2ea820a8d0f0b8c83e465982ce3e6a321cef90c861962248c7050921170639f87450b81124e42c84f709f63642248c7170d0e054c6cd448f891e124c790848d1e15123e247849090ff4b7443f84ec892312242488f128927122c2498f0c8fb31f646f3493387122ac2321c6430c7e398a498d3331fa10186383806091473b444518ecc925f089437882b8925b0a4c3cf92bc92570cbc1bd46599df61964734488f911e23da05fc0bf2535249e3b0827e832f18ac0cb49258a8a15045a449239f761cba28dc6630e16146a490ca8307122b0248fc78504a510fe1278eb2832f065c21f491d9de22d2248dcac1001a2d2a05fc3e9017d245e0068ade8cef2a5c1f08a1685ff19dc5d1429f853e0bfa48ac74d0b15244e5b7800d1595241659a800d157123be0b181108ed71e7c196876b11dd2396183854291b31c6c12d86ac91930cbc87948c787fe481a448c6cd1e6212ea407c7732611117e1ff902c83c715143be862108c20c7c30488b3119e1e5447e409d83c60fec597809d08bd113637882252662415c3578307207a1af20ffc19703fe11322cfc0c90b3e227217ec3191eea23f412586af05fa409a1cac74b0729200e911872e89d31b0c27447f582d21fd23edc3f106651d0638a8317251d000e069800288c71c4c44586c30f22118a361c6db0dc21cba360c79326e11a1e38287171b6119d619085428b471d0c3ab91a300010f1e2e89372872b)) (q (ReplayFast.packedGroup 6 0x34c40028007035e06640d68c6917f21f4c02a8cfd0e5a4014667826701b202f2003c0551a62000461b856302b2010c5fc800100aa34c42458751072a073c0038b74808700140cd81b30086011602a872d252a401406282890121010e02a87e6801f015469887951a79001e2658d290e5a40140628ccf04ce0a2406c805e800b000421786690cd619bc00280670096013424d800725d232344df91110486478c4e740078caa001409380070b22209a003c49b009a224c0248009009600f402a80010066314c65c8d211a7a053c13784210d2621c43e2400580aa000421786690db219bc09f8005000e207c25188a51faa0e8c021838f001e43842f08c21248243ec0b78565191a1c04888915f1531010e0b4923c801f19540024007800a0154334866f000e1abc021838f026a013c02c800f102623d2007c001000a013c02c8be3099e04fc02a800700860e3c02282cd0b221574074800f09ea04ec8fb8c8080b3013c0228055094200140038043071e04fc00086d90e8618f403a84cf00b22fec3d8889b001d01d6002863d009e0114003804300aa04fc03a81cd038d01d602a838f059a16442ae800101d2003c27a8511027647dc691404f827e0154002800700860e3c02282cd0b22128c337866d025600ac09a84a10aba1b643a19167037202a427a87b1096e20ac02c8a8d009e21b431e8c7880b319a433585fd02aa2f2a027c74300aa1b643d8800123ee2a344368cf322f633fa022c0070d5e49f2021c0550cd219ac04c86010bfa12840904007800a001c32a8c8c800f04fc02a8045071e001c1668005252e47cc920932b0512073c79f880500ea0f640dc87e2800f04fc02a8045071e05a42ae8005000219a4335866f0cda013c6468c83252e47cc25392410b6a122426480e123fa099c1448c7118ee31bc021812b0056020402c8be324b2001c1c680a480b3015436c8743037202a43d892751419013e07586531a590116002813f00aa175c86390e1248232343298d2d09ba3cfc4b24005827e01540008033085e321c02780450aba0e3c0b4817d1a7a123400284c7103e1fec25182cd01de45242c8807f18d2099c02c8c530082053c84785d880b3164402a80010b5e03c40638d3b1a4202248fb84fd1831001602a813f008a0e3c0b4817d0cd219bc3368005059a04b402c812b026a06e401587c10152091a096c4a300aa1b7c36c874307823394814850480b301545fc8001027e01141c7816902fa34f42468c87009e00cc334866f199e064c02c91af19ce056c096827d1972010c7ce827705560d6467e412d80aa0e3c33486d90cde19b41228243025a0d7c119405980aa0004217904f05a500160008055027e01141c7816902fa34f4246855d085e19a436c866f0cda1d0c694812b026a00ac040895722f63484210800517f206e402c80a90f62147460c824709f2413c5cc417d80aa321c0278001006610bc334866b252e47cc2539241199e47f42da82670512339c65c815b008605f47ce909700be475416d86cb033f1a74071417d80aa000424084891a4234a409d80f11832000c629405f80aa32e40218ccf000200cc7ce90970556475402d86ca808b0154643804f027e000421785d7218e43842c89241033e01fc24184a31a4234a44ab804508422c74629814f02fa207c02f417d808a000402a8d3d091a00cc335866f0a52132c0be8bf910fa1f14130835a80bf000402a8d3d091a321c027842f0dbe19a436c866f0e66017c87d927303620aac4a88bf9235e48d41368f2a80bf00042468055006610bc8278ca1087a09d402f41b180aa19a416392730395067e0008055248234f424680330cd619bc0a5816902de059461b8ce718a603ec13d81d506ea098465c41558d622f1a0a9c6b1175d04865d386b11751026602a80010cd219ac04c85fb0942048209fc05508b1049e09f849b009a012c02480550cd634f465c8d210bd6227205dc04d0092126c3a88055072a04fc4b080bb009619ac4c080990b9a44f2090c8830d622df2075c6df0db24a5c39a40998cd219ac5b84075a52a241a02ac05500ca01a403a80990c26178204cc05500ea1b643a187ab07ba026203ac05500ca01a403a85df0bc21844031806901d614ec81489da81d701a40754099827e126c02680490cd219ac4b6893f017501d602a874b13b62d1c02a80750936019494f918c80eb015424d925e80ab015436f874b120501560d8807504d20264090805505e606ec0de81a50e5a105c09391c506ca07cc1e94127800219a416b88f512d6196c69c8bf70566327a02ac09900ea048413481270e5a19bc335841711c609b44e88055112608ac0f88154824f01d4090874b0dbe101c5594121813201d4134872d0eb21b643a1812105e606ec0de81a5096e1eac093905d069623d48a3896a824f1b643a187ab0e961b7c892836507a62da40f987b68243026403a89d10eb204a4134872d0db21d0c09084b70f56049c16b91471a021e5c66a4127813201d436c874302421eac134872d00aa224c11586df0352138c3de81270b5e200a093c9d123761d6409480010cd2168c8d04121813209a403a874b0eae1d643a88743037e06ac0a986150c26049c44d812082a71d2c36f869b037e06ac3a587570eb21d443a181f303e20f6a04cc07504d21cb402a889304560004019815d033e) (ReplayFast.packedGroup 6 0x1d341f489c9016a0ee457d881d16ca2944063838321a61812063c32f222a09f487940b596ae02d452840238046009e7e5863521760b32011cfcb018e008c2778afa80473f2c06380270c6a1c740118fb915d9008e31a825900463f2c0aa86350e3a231c079413ba10a1e742568291268d03ce4fc8af514721bcc3ce84ad052242ec3dd842507d23ea2011c63506d240a412c8022818f18d412c80c7074240a40798023897a18d438e802321761eec46e81e71dba4292079c3a1055d031e814863504b218d4063802702aa04ec079935b123504ee525893121760ee41738b3c81e712b431a81550e3a3f4449886f721761eec39f83b90f520fa42fc80f310ca1f2446f8b5505ce293a079c32f208610141d240c7804e2cfc5ae8fab0c6a031c12c8a50818f1e7c50382930de612b431a81551f5242ec5b240278c6a481c20082d509de18d42b583070e3a1e8c01383b9228e25e45288a07103a2bec59f82af05620a4437981350f3e20145ae84ad021e0b5c5ab8789018e03cc20a8b650a3e04ec292855885af186c2a288ff0a4a1c5a087c05b03b6079c0e040f38ee2031c2a4810e804f100416a86350ad6009c52840b595f62cfc5ae904310ce4212013c3e905aa13bc31a856b02aa1c7485d8afb060e410c14a88631072233c5b287830e16414412786af0d320bac22e80b52429008e00e8023004e00a415480f285ab18d47e8873f0dee1ea438e87bb07fe24c4814856b02aa0b5430983e30bae24740ac83970c3623c405983891ddd055631a825902a90b5630688e0859b417c259871d0f464cc43dd905720520a3489781211121055631a856b16c61de43c482cd12621c743dd83e907fe4d6c1dc928b1562055455f8ac5157a198c29f876b07c629a2169c4ad0a8a186c1d342cd8c6a15ac56342c78c6a0962083c4312419000637d87a50002041a15dcb69055f20740d7c6070c5a06ba156c61125b50a7e2a084ad21650a2e54283891585043e0878fb122360cd485640f38f421bdc079427d8d5e239200bc70b002d09ee3b9802b0892250213bc1670c2204da13ac71322cd09b604686f524f109a61348d8f1dd213e4772426984d2362427b8d8a84d313ec3ef419b8336382a0c4c3cd031206142d341899f8e02c41e6829b1f4a447c0c48f6b0e222da2130c3ff01650946303840a848f1c244684245931626ac4dd813d139503b607688ba8487090c32e8e5b1bee0dd472142439c363ba41ba8ebc8333066418d42338cba37ca115cb2314420eec551420b87fe23ea0eac6b9205642f45d041cf966e2de45bd90d906c2244c57f41cd830a1f6a0dcc70f0d721a9a0dbc6f7063242241fb908309b20efc19e41b18c3615142ed85cb0bf644b42b441af830e48220aac155149906b614e88da833b137c26b80bc833716642cb8ee48333129c36187908327225c290417d8e2611ea003c461000d05c656e800d1645056e1db88070055056648d8af482ab28e40068a3482a70f6424c413f920a2bb209dc6630e16205a099c32122e5005e3318295116900060008016825b00044574127800223ba05cc0010171041e000810682470004091412180022032089c0011185044600082ba8213000434240fd80020442046c001011903ce000845681e3000439d409580020252075c00124a903a6000850681c3000408940cf80023d9a063c0011c6501460008050818b000408440bd80021bb205dc0010eb902961c4850c8133252c55d40918e2a499a044c4490485020e82a868c810304cc0b840759a9a37c42658dec80bf051410540598d82139202ad2b305dd003e2fd800e809f0bb407e4045894616f2021c0cf010500f631d887880671c6c14f400f8ece1582004c48508d1001e3108608800b1d9c28040018e861b643728001085e0154002800700d2019400785e1071e00240d78199035a1ec47f584f11069002602a800700d2019400785e1071e209c2c8849b009a224c0248009009600f40008033085e19a43358c531972348469e826f08421a4c4df8467209e21f48d787c502a2339a007c007000a0154000842f0dca1d4436c8743072a049c00787b121c606bc0ce84f10abe3fac05d85fd1335003e00381270ea201541ca8005000210bc15682510ff6066c7f5400780aa0014007816d000210bc37286e70cde19b400380f3094617841c7812b033206b401584bf23cd001e93e8005001e05b40038055000210bc37286690cd647cc94b84a7248248ac91191fd05120e3c09a81af035a449402184cf11522fac5f28be917da479c3f68343205227ba021c055000210bc37286d9001e00140b6922b071e06b427881af096e1d0c3d88135224a49041449297151a283443691dc801f01540e78043001e001c2af805509421d441ca8005000210bc37286690db219ac336901b086e131c3fd869d033611e40a980011a7230ec6368d2502b247c2021c05509421d441ca8007000a000421783d6801f01540e780070abe01542508751072a0014000842f0eb219a4337901b1202207c3fd8f97252a06cc18291bb1535001e0038055001e00140b6874b0dbe1b640e7872f0e62128c1e0849516d1003e002816d00aa19a43359297094e48ac66791fd071e339c0d78199035a33f4634864f17f1001e0028055000210bc003881f0ff606b40cd81b3008a003a003c00f00aa)))) (q (q (q (ReplayFast.packedGroup 6 0xec41638bb7001f0894377800e858f17f450d80e181c219141b6425596820ec45c5413d96a61bbc0258a09044a003a00cc019176e006433880cd858e04fc036401980321504025879d171604fc50786bd117a198412a8ace803315040258769095a17fc09e80cd0c7e0062025ca9d05e62a3c33885ab0bfe3984322804a85e7190454e836d151d0bbe2a08293065a097c1d4886310ca40943e48f390aca17a2163c20b07622d4a0dbc4c705e6096420082c71fee0bbc21282f708023fdc0db42f78c5a2bd40978aee85df0b1c17782f38e3e2c7c1798b0d05ee0f7457942f79eae2c6c98c8fbd0c1a1cfc1108b1885e74d6c58f42ef96162bec1fb8ff7084a0bf4161c8cd11ed0a1e51c8287148649845234287948e0a1c520861b147233dc1b083dd1eae28ec51f90af14890a1e5248789148e3f4431286f70c5e290c7fa8a3d147e28e467b86ab14761db41618a4484ff14fc33187810bc5098638c8b6c828308240a040e186da190402540c5818a03840e042278cea129494841598c1a4bf209fc13f07ca4c641f091231eae056473587450e7e0824190841d0eea4d4c9148939050e00ec2e085c3127618c449b4159879e0f94891875f263218342fc8f57203a0f8409f84c11cd60824190841d0eea24e4143839b1276026c29285a50e2619d43578159122e0b8a0acc159039e12b45df8019174905662a2861b2546160447f86c704fd04fe26083e525a6089c94482d507c24a0c7ab893111d640741fc87b30bf20564130813f123a1e7449284c511be22c4177822116590bbe5a6891f1579089e113860d030e18b43a285f085db2cd45ba83dd1f7a1cfc5a38b7685c72eac16c83dd16950b665d682d796962eac16b8b0f1eae2e9c56982d90d464a2454b83e926910b665a58bab142e447439f8f5914b60b5c5878677065a3d5c5d38ad307120fac18686d117510b5e5a583b1175500ce23a8032859b059410b42b1889200aa00dc32f0749000600d80008313006c0c442518036094213dc01b04f506b600d81ac82b7006c0ad40838036020a0aec01b02b90abe00d894c853f006c4a1428380361a1a0cbc01b032d09f600d844484e3006c171425b80364d12122c01b121d08fe00d850e8117006c0454239803614e211ac01b063908ce00d82348453006c40d421b803619e206dc01b01b5085e00d83848027006c009409f8036027a101c01b090d079e00d847683a7006c23241af803608fa0b6c01b08a9055600d823881ff006c21d40f3803610d2074c01b0821035600d840a8187006c7ef40bd80360ff205bc01b07dd01fe00d83c280d3006c1e0406780360ed2032c01b075d018e00d8f7c8057006c015404d803601fa010c04d073a0082026c7d91bd50126024865b040501261198e18803b1c4405e401b8036007402485c9009a4d6c074404d8f12035200ec01b003a4d6c4ed935b035e26e2024d35b13b5007600d8049009a018c00e935b13050076455801d0a4a183c4e784cd129e2642031c01d00c601a403290290f1214ec061902d07f225e2032c1cf0c1e26ca026c98b0c1e276a024c01b003a018c03484c70a764d6c4ed88ab0169006e00e8525009226ac4ed87630ba225f437b89b719ee4cd400d89bb131617e44e5804b8dde0a7a024c06500d2178400e80b700ce1bfc00d89a511560134025852f009217444e789911d72118447589b280cf01a445580670d8a02dc03285e1003a012c29780c31386269402489cf0ba21ac476040c38c2a030a05bc8ab00d2007403180b50a7501264558979016e0122074c5cf1365030e00e806300d21c4429d88ab00ce33dc94190a9127a1b1426a84010651012648c8155139d0076024801d01fe019403380c30dee0f74887839b0aa5030e4c8888b0c6a276a024c0ff003a03a402489db01862464026804b1156494c4e789b3128e118421f40e981fe030c0248919128e0fac074404989ea4d6c37b83dd19ee012400d8fbd045203ca00ec01d01ff25f44bc8049a6b61bdc00d80fe803b0fe400e84f500ca0134024806913b64d6c37b83dd19ee006c2f087ab03a603ca074c0e912bd05561278946808f0a4428d401d803a0134023815500b2086c4a793710d5e12f40b6935b003603fc122416d92f20fe44ed415593224d6c37b801b132603fe033806911561b14135401d809a011c30c84e51322259c4c983dd1261006e98a801b003a3d5c854876d07ca185494c40f3932626d44d5898b1612272a074c047009208241f8818503e903562a480fe8187012c023930c816f1c44455804700ce0c641fb909e80e7187418f404f8926254a019d11b094e3ec4141878b0e324b0c019935702ca01fc061803326ae059488d878b0e324b0c2538fb1050614d403f4033a236152491585a90a9215543ad87452236129c7d882830f161c6496180b700e605bc0b4816d0066146487f86db076e096c10b825d0f6a1c140278b6923c24b8a027c3210d56185c1f686d3080e2abc45f803d068d00ce0a585490aaa1d4c3a2911b1f621e2c38c92c3016e13d42c88e6d25e21ca4396845b0f6a013c291876f076e00cc10b8db901d2241c43a92ff203609c40fb81a701aa14b43248f2f1e36120478a40e996d21eac3d4854f080606ac7fc404f81d20bdc02740b585aa13bc013863500463f2c0aa871d0f6a1eec81482590e9e) (ReplayFast.packedGroup 6 0x89474b402384d60cfc3b2800f07420cb413982ab05260eec011827501320a043be85cf04be09dc3c38ff7037242ec1f4862d074a03d44308545114e22e42548ccb05164bba140c00f26b6247204cc00f01324d6c5a14277801e4d6c40a425f8c3e173c37b832d0f3e1d94037827f1fea09ac007825f123501be2a2877d0cc642c4037427591d609aa139c00f04e604fc9ad89fe84e7003409f800f13e109ae0078e6a84c3061c2e3425f801e04fc30692f713fe24f48548af107d24d6207ac00f01ea04fc50040f5801e2d7c0078b5905562484560832b0efe097c35880f50f0e2d6a12fc2250de20adc29583b90ba23f0c16b40f5801e2d6435786b116b60a04816826b205603d4178425783f207ec7c48824800f1e0400342558c5a061c2f9425381322d0a124c1f71e96025210cc13521d607b42c341b7836e0a1a09cc1391c16383c2ca8e0681db0b1407684db0246033c39584e10431051e1ef83d5065102ee3b88353017500663f78fed0e61003e9ad82490d46003c1d8813f07ba49847ab806d028e2c4c00c8439154a2c9419683bb0b420e0c8ff83e90aa5051e2b680191445003e1d8800f19ee0d841ee82ed1eae2c040068252801f33dc93082490ce22e0c351935b001d001629f800481b7051c39080db060216cc2dd82a30179094e5718ae51586092637b8b470e7e1aaa11ec23d042f0384026402f829a00ba109cf230cba3a220f9c1a50ca107760e683cb25aa2da206cc39307220132020c0d9062100be020802f12c506ee0dd87990f2a35a20ddcd650f2e35b20d0ce290f2a38aa0a8c185038d03e675383491bbd037e37c849f094e13a2018c32502d201a410b849f094e06842bc81a503761b0c4a28f9f03ba185c351893902d201a424f8327064206842bc81bb094e0c9410b86c3034a25147cf81dd0c2e422c3518fed006204dc07c8f89257e16440de820901a211fc24185531eba1f1c06f865d0ff209ca06fc7c70062034410980df03e64b640a884f31c3d07ce6f48d4d1bda37e41598de283bb1be427641a3a2062e2a0d0c169064a085c03484a70d8606847c985d70ade3cca0d0c32502d2085c193848300d2129c99a81a30bae23ac104805903ba06820d1c19b064a05a410b8327090601a42538059266a08240d186370341077631b819b0412077440083f1179907760c28bcc834305dc0d041a382d201a410483f90f720be42eb81f5026a068c0dac9390aa506860278b9c803b1e8c00e419b8baa174c03441918df221fa0c4c86b0779003e0078b8682eb18c4019c475006649b20b0cb630f0e02d2077c1ab11a5027e077809e82b721ec78241398272066a070c77301c104f625a86ba823f00cc63e41098212092208dc1c10bda072a078cbd500322f3a075c9f5156a0eec53640e1889e09c4984408986de0222066c74702c102760b882d881133adc1b78e1706ea3b62041c11f1f062cca001cebf1b2e387476380031ddd00a6014808880f3138424e80ef04ea09b2039c28d0185012e2f282e2806f06440414019801e01cc29780190bf61be4338809d00960624053803725ba10bc03c40b7838209dc20b40798a8219c42d58aaf00f2159c2e58bc280f322848128f39145500de338800f00e6012c05381890df212cc078852f015e00dc27390f509764dc40ee81f300f20f1405b4079830a071404581911e3100de00780af00e6012c0c486f9096603c42978fe1036a06ec07080cd0096003c039852f09661be46978671014e1e9c07582a501e206143a3874f0eb60cec1d680830a260984235851703ea03f401b812700f2052c00780730a5e12cc37c8d2f0ce2012c3d380eb0312202400c85fb013a13d426386c5091e2abc1a2889903410386025800f00e614bc25986f91a5e19c405387a701d606244048185003217ec04e84bb01c21d1c3a7833b075a020c0fc847308d603f401b811b11aa0af430d8bc2823701e433886c481c301cc007804b0df212cc0788189019b1b4c05bc52f0e261be44919056814f1e9c07582a5054e061429787130df218c405b84bb02b643d419d81471fc2029c366404b8ce2003c00c85fb00e60274066804b26462cea025c00f00e619c400c85fb013a2abc00780730ce200642fd809d1662003c0398671003217ec04e80cd01c202c402540cd8ce2003c00c85fb019a01ca070ca2b05261132066cb69013b14bc2598615266a2f2434e90f509764dc431881e903e6175c46a8f4910e63c1a039c00f00e6185499a8e6a80e72e7425780190bf61504338800f0cc21e745578073116622c445b88491fe2033451586f11e6a299c575825301c2061404e40e1955e0cac5158b3b16620bd41b987be819b02c40258b6881430c84165404b86420f6410482ca801f0064025800f01421da42ff80e0803319c400c40a1827e2e2a00cc0cd176d003e00c804b0ed219c4330879d027a01b42a0800f131226145078b050de2089419683bb05261ad41779069056a0ae413c82c704aa028408d87dd06a2097c414884b108a05d4812885d103219ec3df84330f861f541bc82df04ad0bbe1dd832d044a15043b482ee858f0a4c1dd832d044a1bc42a087690fa21f7416382b905df20c442484a90f1e0d3212bc69104ad0b1e05082558776021425882ee801f19c409e806d00961da400782c6827b012c3b48255027a)) (q (ReplayFast.packedGroup 6 0xae438684af022a0d4403682e9073901b617682cb00a70b9c17a40218f720fcc1ea80450c5a0d847e584071fee00841a2828d05ee0d0c1ad833d017e0d22010c7b907e60f542038ff7041210347eb8f5b168e0c940228fcb060e035c0108389077201b414082e706dd00863d187111fee3d6c01081ef05f218b41b0874d0e7e023c0df80ef01ce0b0417181b1041606e40298765065601ba073c0e70bad035e0d581e50779023e7fb8f5b0e2218b43d1802103de03bc17c808f038617e406b40ef8aba174400685d71b1a3abc14382e51dad035e7278d7b1c720b9418a831d063e078c177408f811e17142e4865d06f20dd41f58ed4811f0b3439681bb0342035c04787e8804300840fa865d012a1cac3f540e785f20da205fc76500dd02263a6873f23321a0a022c56b017e0824203808903f205cc02283d907720c640d585d705b20af4176846f007a20dc14883c50a5e0b541cf82b905a60b12044c0450412022416480ee807b00f40bb40898112059405fc209080e03f41e283ae8113082420381fb01ce0114104831900d2042c02cc7130a660662027c04f06d60d42027c797017e0d42022c059080e082402781ab037a06fc0fc81fb028a039c18c8069008a0c6c437819b032221d2022c537008a21d2027c3d50412234c203820906320c94027819b03f2095c0a282cd2456118a027c1a700b21034203804f03560c64104846f00663d6c46992b303360db404482f4809f069c02c810d0356013a02cc551030e17dc2618f3d080e08240fd80e70632032a027c1e103ca101c1048d7d0796234c21484a710ae128c2e9805906da013c16343cb828a01a20b5c16b0412099a1e4c2cb05ea0bb488a82d482d710c40b5400b80160cfc1ae802f1b55084e106820f00990186058806082ef05dc10943c78a6611b2191c32314e908fe9a6823e83b307647c481c109ce07121e1c1c109c607121e0c55307f20a2a048c0910bde357a093c7a70da60f143a3874f024e154a0eac77303a90efe35c80a2877b008432a808882e305c417143b7851e43421dac34906860bdc2a2812f099a19cc2bf826a86d30c4c907427f876e09fa09dc6f3027509fe1ff874f25ae1e1c17e8347076a0f2413f876506560da427782a505e21e7403743b78e9e1b4a1dac7890e9e1b4c16b42c385863dd21d8c4af095609cc162833106950e6e106820f01c209c42bd804c81471c3c37a877326121a2c05192b1269d096e12d832107d907de3d3818501ea07da0b7c4a702de0132133c8eb1cd5021e0a283b10ca2234c0f281f10c6607bc73583b50cb63c1c7168d951a660e6c1338325010e3b121cdc39b1cd50ed67358c891c4a39cc6c183b5073708e41cd83af02460f140e3439b8832106c1ea839a876b099c19280871c950ec610481d9108639aa159c7a50c4e049a078cefd1e1e35ac79382b31d4d003e00780f0875f003c4a4411b801e046a04ec00f013903ae00780ea8577003c15d43ad801e208a115c00f04550ea6007860482e3003c0b843a7801e16b21d2c00f17290bfe00782fe8747003c40e43a1801e0f1a1cfc00f117d0e760078bcc872b003c485438f801e451a0d1c00f03450e3600785ec870b003c4204379801e1ff21bac00f0ffd0dce0078b3a86df003c518436d801e406a1b2c00f0cf90d86007906a86bf003c833435b801e40621acc00f16c10d4e00789d886a3003c5ea434d801e27521a5c00f167d0d260078ae6868f003c5634345801e2ad21a1c00f15b90cf60078ad8863f003c52f431d801e299218ac00f14b90c3e0078b0a860b003c58f4301801e2eda17ec00f16c90bde0078ad085eb003c57542f3801e2bea178c00f16890bbe0078a5885db003c53342df801e2f0216cc00f17850b5e0078b5685ab003c59842cb801e2f5a163c00f17390b160078b8a857b003c51542b9801e2f3a152c00f16b90a8e00783e6851b003c536428b801e2aba140c00f155509fe0078a8884ef003c30b4275801e2daa139c00f170109ae0078acc84c3003c546425f801e2c0a12ac00f171108860078ad48417003c5d941b9801e2e8a0dbc00f162906c60078b8e82b3179c0fe409f9abe452c04f87408167003c029806d001a29b2036c00f14ed014e0078a9a8047003c48484248033032436b400f8032008c007935b263629fa011c0230e0600642ae806c8047014c98d8023001e00645414053a63605642ae8053001e006454081b90f12088454280b300463d5c2a790a882b3006498d800f14f5011e84288b30de6109402381b6827f19844934053a6b64c6c029801900db003c7e080b280a7008c007801926362a0c30d935b14fe172c53d88ed1cc222c4542889f114e1bf43b687ab07a229c43be8763001a06c2011c2610c1a061c460860d04aa056401186f700a6006454a4023a6f2183412a80230dee014c00c8aa080474bdc12a87ad00da4c740118529095642d400c8aa880472c140118a8e80db1eb430692f7027e0954854806c8373003c00c8a8a81fb166c46b8e7481eb059407e40998cc6441200cc26b11d6008c00780990032082c579409985aa003c1058aee8033003c2e78019067e09ac1cb88eb00461d9430f820b12662ac49ad832b15e2175c671827e803309ac105800f067e09ac1cb88eb0e221bdc0118933084a04fc9ad8787037227e42eb8af70032) (ReplayFast.packedGroup 6 0x154c017805903fe03641b9402f8042002410485d7005a0abc3158276805b00240108327002a08242b585530c5209dc328853304b5007e00482090bae007c3d183a1005e19443968123005900be1988276805b0824004856b0042046c00a8553064a0c9c03181b506ba40b439f8ba10642194424e80f106620db200fc021002a154c0048209055e09dc2eb8321030e00b40ac81630292007c06b402d804200543d28319064e082404980cb258e130c067803e804b009401080090632005410485530bae0e8446290731dfe33ec13b872b0e4e0e34091809503820564082932c804b1c4c0108009064a005410485530bae23148398277075a1cac12287a50172002e0c381c080130084016801500120c64104800b005e01a40a28ff901c6154c19283270412018c0e0400b805a0054004800b041207d40a28024805b00240cd800b002a082401680330c620e1c1e38068806700549298321063208240f081e924da00cc04b8471006e00e2016c319064e4b9c1048327064a00240cd804700a6017c00a925300160c840c2802c80bf1cb43958727092e3394031861114c23f72023c0150412002402384170e4e1cac396819b00160c9419385490a161cfc49c8ce500c608b2023c2090012066c0f9800903361524285805f0012066c005855d0f1616e416081850352082424883250632098c1908015008d017e004819b00160c9400a85bf250e154a02bc1e9038d014e00a855280930054104815d082d00461928327002a05bc2a94009802a0c9400580092452154a004c00b0aba0c8418c8325064e005410480110c2200243d1902d0e2215ac1f98ff7036a154c39f874d21ba01a4031803b0b16052c13681c103d23fdc05a853b008f034402490730b1a015c07d80eb00ba020c1bb85cf1c810026008806d005e01a409880110c22002c1908319064a0c9c00a8209060e011c20b853b007613d41cf80fd0a120bb41b980531c26373477a8ef301f60022023c319002a082401fc39f0b1900e61b98642805f002c00a81b4805b0dcc8394011801600541048011026200960da806880230b04816808a80170c9c00a855301b2002c0ae849d026a0202005c327002a154c06c82090642009409a802d00160042016c61101bd002e10481dd004a066c3038851002a154c193832502de0e4c2418319026a06549a880d9093e038423f833f0aba017c816856b0e9e0d0493981c1005a1ce40f48639016a0344017803f001600e432e8dbf1b3e37746a5814f04de4dba01ccda51b6a36b482d877a8017034419f8125008e04743f887e5001638fc6bb80391c79002e19f86c90015011e6f880751bde24546b9403f867e00fc0928047011a002e0ad8deb04de002a046c3eb05ca45946b940479c7637941f5912c807f011c046803f0cba36fa01fc2e502b63674137803e811b19746b8402f81a2097c143802f008e197441040479b5636941728d6e805f10940928d5500ea197c07d802f029a0624126804705862c1a02fc0150aa60c9c192816f0726120c1048319032a4d440ee82d5002a154c1c18319060e0bb417a91150595009609a8209063200540ee858d073e082400a8321064e154c06c805f063616343088319032a0e4c070833f0aba40b4929874f0682454c9398025038205240f4804901a2015c896812506ee38fc32b8e4081031a0c816821880bf04d42258010802b0fe407380ef00be0fe418c80e5080e08241908325064e1dc4204813521a6181c3088363002a097417a87550e9e043c11e86f500f6020440780cd0882241c39280f5011a07040f5817d0b1e090a040c0e5080e102409a8363064e0c8400a823d21a61d54077805f041211242ba82290102060c0f880d7017a0c6a077c05f07f20c8419380e5080e102410482af026a434c00a818d08a2063a02fc0ef06420c9c0728407081204d41b1801500be08f2077c3f901cf03940ee839c81cb0fd41f883f9080e10241f4830706420bb407382cb01ca0dcc1e082bd05aa0a443df8863106641a41a840e787e20fe41fa82ed06420c1c029c37300a60b52072c3f107f20fd4190832510d20e7435c870f0dea0efc0ea880f24ba1d2434f81090a061aa206bc2f9038102f60af82090786048a01fc03f029e24447978811091a1fcc1ab8dd4816f184496640a384fe3eda04cc0b90aad01b60c2808f04120fc436983c504360ecc03681970dd60cec3ad81cd1eaa026445681f50a2e10b405186110b064b32051c3c504ee139c05b4099830a023c10483f10da61d3c19c83c504360ecc153806d024e3fe40a280bd10de0d9a036c08f07e206141e283b3054e1bac10d86d306760ce43ad874f0e8e0fcc10481cd1eaa01b404c81fb03ea028c2db80f3028a10b406b861103b1035e13b827b0b06110c0e0927900d22ce2051c63705660be43058413255e070204cc0e50195023e735806f84fe117a036c71507f60614150874f0f6e3dbc735404f86a20af4112828a808b0b5c1a58359027e0a92010c32506320c84010804504120c1c1dc82bd078a0f5416a828b0f3e0cb4036839d009e0a2c3b282ed057a1dcc03782cb0d721c3c0ea844124ba028c3a48793021101be16c82910cc61c2c037862b0c060b1c16283b10de6223a037c2b90c6e026447c82c480db0b543cf828b06420af418c82ed05220c1c3188627058e))) (q (q (ReplayFast.packedGroup 6 0x16c406d409780520232017c271101d000e001802e80bf000c02f409580060f22027c003009d024e0018218801f000c007408f80060e9a046c003073d022e001839c8113000c04540878006068a040c00303d901fe001837280fb000c1af407b80062e4a03cc00306a501de001835080eb000c1a6407380061e32038c003060101be00182f480cf000c176405780060b6202ac00305a9014e00182ca80a3000c163404b80060af2022c003057100f638a8009052e0f6487385430e820c8c995403587b204cc1c9809e8067014c7fd402d80060a2a013c3f50b3d008e1ec90e48003061c3158000803f000c735400d912a2812001c00307f2003200ac3890029007609a86890ae500360019253001900563bf824f2015000e133800305ad004e299853501b1001e2928f448007164400680870b2200341a385cf000e1c44040806f02c20bcc178832f003a0bf43c38ff724a212541df80450c22004c0018135002900762a2861b025e1334339857f00b90036003871100123f2c02b8b4704120fe43c380dd08324d4c49c88590112003429d84d508a247f2006c009005a47f439b4007803a02041f9817106c23f2c02b8b4711d602cc3c383a105fe007c006822105ee17ec003400d8656008c2fd80070019008e05f81b0803b023c1d14015875201c2001c02707fe1c4404087a3002a008c83d803d03be075c102820703a2080c0ed804b00a2000c03f8073050a00741d4838f0065007637c877102522e8419b8fc9006a0072019c1390066072403c88a2800741ec02886f90006072403c873480071be400183b70e61000e151823104ca0b5c1d285cf0005014605881c907be0ea41cb81390065012e3c386a480670ee4019403d80461944270890d038500ce18282df067a087c18a402387fe1c4404087a30b0e008c01987b303d619441c281c503860f7c05580510bea0874154855b017500ce01188d2803b1be4118821d00ce0072011c587002a009c1ff86f903be081410381d10406008c0e4805509d6479c25a84b9006608d41b8822f250a01d2019c711054603a411987770e61008e37c8081013602c405581b300463e3419b833500ce0aa400e40238b0e0ea41cb838f1b863544767804b1da1005637c871100ee01f429b801509d602c41948734802b01dc29b807d00f6030c76f401390a210c418181070bae0ffc3d180330422483c2ef816900260e140f58fd1004600f40bc80b100f1004e1ff8015030607ac00981a7004500560e281c307be051c055821d0029021e04082a48107145408940698c46152a023c603035e011a02ec34b058a0fcc12f879f010209cc135832f00ba073c1fc816100ae3fdc13a8261017e095202ec8eb0589015e10483f907aa015a021c3d9014100be15c861d058d002e1ec800a80533dbc01740238e223ebc0b090bb08fa3f443a6874f0e7e10c418185d704b2028c2b587a30086070c0e58179062606040c18029054601740118157035a067476f405d81021c443d184dd084e01a40c9402982520f7c0a3922d0052135407b8ce480871c447d785d70aba058485d847d08620c0c12c856b0f46184426e819306520aac37d872f012a09248c581ab0d1e0ea4134805d0106010c6b186471acd020e6c586471b1d017672d8de71ca6167402e40818c5a0202038c39700e1020619880a3057501d64788253123a05ec40a407180e2395c3268e5880e3195432d8eec80d3002403482a3085501a60888121039501766d3805d1bcd018e9698f551cd5017e2fc81d3034501666c08e4105c2392202bc0090831014e38380b10c220b3c40584f080931abc39b404787aa1a04303813504121eba01fc0310dea09c4026868b050a1cca01cc29f00ca04ac1588584805f06143d3808f00120fc436983c506663d3c104806d1f2a1d1c3a7833b00720ecc0e2815108261b7437186eb02ce04dc04c80af0cb208fc42f827d019600bc3fa81f68073062c36740178f3e005a00ac7a3002900de3b990988067128c06f403180f60382016c0090a4d0096147816e8047153409e402187d6031a00ac6f902590046318811e8017154c00a841c8013004403680090016182c2fc80211f960e72010c009004218642b5839c804300240108015073a3fdc929809d07420bfc1da801f000e06c4006c00d061d007e011820a80230084008800b00120c8418c8015041200942eb82af0f461c441988553003e231432880ff005a0e84115872d0166072c07680f906ca17ec1dd81b6805f01c40cf8800805b0c941938209003e018a012c01524a60024008839c803f14dc06f86508023002c37c800906420c6400a82090f4e0f1482a83f321da0614369803724ee0ecc0e28747088e0abc3718f89014e02540fa400b86320c9c00a820900161864008801f030e21dc0fd401f802a186401083210412061c0fd81f900b6035a008c00b0c3215ac01080090412009413b82ae8017007c01080250016004402486c30201002e0128319064e00b4005818710ed00b601282090c4e0c6a005c02502fe1e9401082090246002c00a8209034a189c0fd4025804200542a9800924a60e541048277005a05744698087004a07d40c2839c804b00841908209004900b61048021064210ac328803d0062009602d8056803f009400f8009041200842eb802d055e09dc1908327002a) (ReplayFast.packedGroup 6 0x400380530012001402580010dea04bc09d805100ce1c4c06483f505f62c82001c00d00a6002c02b800111f2180c83e80510006011435785cf048d004602a800d00a6002c02b80010a4a004402e88f90c0601442b88044802314940298057000a012c0008011000f011402389dd000d00460298009000a012c2b8813b00a2009c033400780a2001c016400b8016003e014808a801b002498980008017000437a8773001600dc22886110baa3f6c1418239015e13aa005c00d0b220064037877f000a012c000807900ea017437980130016019c04b801100a6198c127870b1f52003c36a839906160c2401688cb03ba1a5c02a86b3065e21547f8892b07560e041c5888c801f198c385801510aa1b52005c0090002003c217800b2626014a007c0010ee600240028201046e003c0008773000a080411b86f51fb6002412080930baa00bc0609262801701bc3bf80010dea4ce438a805d0026001402586f3001a000400c800b00a24af4443801b002e1bac002804b00ba1bcc92485f91f26021a00dc20d041e00c429d803e8033001402582910526019c7b78054802f0174009800500961bcc331800d001201bc00580510e124ab41cc886311961a5c828824b00ce3f3c9ae8f6f07d2016c02a87bf0756006c0168173077204d405b81c280170174009800d001201a404380170e16002a00bc00500961bcc331806f0f960e6444388cb09a21a54828852508ba00640334013895612b40288069008900363cf807d04a20152005c09900cd001600086f5000a002c00980170a921dcc006800907b24a84543832305a202a411d82170baa04c48308039089206a40158143022e1d543a791370b86020c7c34013802e000435c800b25e20efc00686f5211a0f64048400b8002002c38786b900c6004a005c00b002f018c045400b80ae001400086f500160c5c031808f07b21774713800f87ea3f3a005c05300ce1c2c037824f000206bc016832b0aba1e1400286f500f2018c047876507120154046800907b20254464892b0f3e0a54168832304f21acc429884f254a088c11d82171072211c2a3814b05d60d3c0698530800b000403786e90dc61bac14d8297053a0a64033808d000a00b40458773001e002c032801700a6007c1cd8073014a1f84357802b057e031200bc0010dc60a6c35c80138cea023a005c29b052e022c000800b00234bc41df400f85360f64047400b80de0a5c03380530dc60a6c002802d00aa0e240104005800206bc0454001800a00441ec8009000205540b68a9f0066003a000c0110412004c033807700ba1bbc000800500220f6400486fb0cc201bc005801700a214a400e86e30e1e054c784832300a6026c071824f00461cdc26e84ab0a52009402c8eab196e361c32a885a804b12ac294864d0cb6134c71b8c7305ba35da011c723004a38fc32d8eba803b00140088001002e01441ec800b0eea017400480770cea089c94786af2656459c229832311d2010c03886e906aa1a8200bc3d900161dd400486fb0e26412483282270d8a00ec0ba40138002001400883d90df61c5401185dd1ede452c01e8227015a0a2404586c50426013409885490f1611d433f803511b2107a000c005002205040088209000a0f64004800b0eea00040aa80608003004400280670026023403b805704120004028806f00aa0cbc0058383061a014c38786750d5e1d8438682950f3e1e14330805d07621bbc36a8399107e2154479859306f900060028001008a0014037801300aa0cbc02b8077011604fc04f401380c60012008c005001b018c0474005800a00340ee808e801b01dc002804b00de00241ea8013002e0e0c0ee805501160cbc09a86110102181c02e8045027e12b402b8209083219941f48067032a0c34029870f0f160044356805100061174386800c802f001402080130096001403b83d500121bc403781351112434c00e86110c0e0d8c02a874f00ba01147bd84ad2056014c2bb86b1002e019a009c04b000a01dc3b083d500de1bc4009804f026a434c024801d0ae60d8c0c7843104463dec21792b10cf6014c45e888122aa1994033404f80820012009c01300830774045401387220e4c1ea806f0ee204d40ee8055009205ac02081cb0026128c11c9166809304d41ea877121aa082404440418cc21dfc3b0800907061e7c197804110c205ac0e281730afa0eaa020c8b911ce14f42c485c900921e6a002c00500ae013c03b8041003e00a403f404180de1dfc01683890ed20cac02586f10cc201e403a806b0b420adc42588450d5e1adc3588833109a217402992b104960dfc1bd801f0052025c02a809d05b61e7c149836b0206206449782b5042a0c4421180851079001602780770142001400f806f009600b4035884510ba212c419832b07120adc35b80450ed2198402f8055013a1e7c149904306d6388449780410a8e021490e883a80bf01b406a4005814201141dc807f003e09440f3805f00e201742e58004814301bc0168769009619843ce85451c42211400f876906560e24035834f077201fc08c8185041201b40e2400789561dcc23087090cc6181c196879f05260eec379892d234a205c3eb882f02e622547cc936d23a223f430c86e10d5e001c27f409f855a017204ec02d00aa012c03f90c4801b00347d6409984120fd4064863103fa)) (q (ReplayFast.packedGroup 1 0x15c000800304a201142a2800500ba23e483e807b00a21abc2e78672800b3dbc03380050276012a001c00d00160154008800300ba014c02b80050096) (ReplayFast.packedGroup 0 0x3e003c00680530016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29122 : (runProg 6 (evenMask 217) (s29122,get4 s29122 0) p29122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h112 h120 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u48 Z3270 48) 60) 64)
  have u62 := (R u64 (R u60 (R u48 Z3276 48) 60) 64)
  have u32 := (R u64 (R u60 (R u48 Z3283 48) 60) 64)
  have good : Claims4 f s29122 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R Z5119 u32 32),Z758,Z758⟩,⟨(R u79 Z1599 79),Z6034,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u48 Z2359 48),Z7223,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z175,Z3647,Z175,Z175⟩,⟨(R u68 Z1004 68),(R Z5343 u32 32),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6322,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z7476,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z396 1),Z4126,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1179,Z5526,Z1179,Z1179⟩,⟨Z2001,Z6562,Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z7777,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4496,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1367,(R Z5685 u62 62),Z1367,Z1367⟩,⟨Z2179,Z6941,Z2179,Z2179⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5170 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z6110,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z7298,Z2412,Z2412⟩⟩,⟨⟨(R Z250 u14 14),Z3712,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1064 117),(R Z5389 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),Z6386,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,Z7536,Z2649,Z2649⟩⟩,⟨⟨Z464,Z4258,Z464,Z464⟩,⟨(R u120 Z1223 120),Z5561,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2028,Z6638,Z2028,Z2028⟩,⟨(R u117 Z2848 117),Z7835,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4570,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5755,Z1447,Z1447⟩,⟨Z2212,Z7048,Z2212,Z2212⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3548,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z911,Z5226,Z911,Z911⟩,⟨Z1737,Z6178,Z1737,Z1737⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7418,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3778,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1110,(R (R Z5435 u32 32) u91 91),Z1110,Z1110⟩,⟨(R u117 Z1914 117),Z6454,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2704 120),Z7625,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4350 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1296,(R (R Z5597 u32 32) u63 63),Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z699 78),(R Z4686 u62 62),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1527,(R Z5809 u62 62),Z1527,Z1527⟩,⟨Z2238,Z7118,Z2238,Z2238⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3593,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z967 u91 91),(R Z5291 u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,Z6254,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7445,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1135,(R Z5494 u91 91),Z1135,Z1135⟩,⟨Z1963,Z6514,Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z7712,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4418 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1334,(R (R Z5641 u32 32) u62 62),Z1334,Z1334⟩,⟨Z2149,Z6829,Z2149,Z2149⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u79 Z742 79),(R Z5072 u63 63),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1544,Z5966,Z1544,Z1544⟩,⟨(R (R Z2294 u112 112) u124 124),Z7165,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 (R u78 Z787 78) 79),(R (R Z5126 u32 32) u63 63),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1637,Z6050,Z1637,Z1637⟩,⟨Z2382,Z7242,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z202 65),Z3674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),(R (R Z5350 u32 32) u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z6336,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z7483,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z421 65),Z4150,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1183,Z5537,Z1183,Z1183⟩,⟨Z2008,Z6581,Z2008,Z2008⟩,⟨(R u53 Z2818 53),Z7788,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4511 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u60 Z1398 60),(R Z5700 u62 62),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2185,Z6985,Z2185,Z2185⟩,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R Z5186 u63 63),Z887,Z887⟩,⟨(R u65 Z1698 65),Z6126,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z7348,Z2441,Z2441⟩⟩,⟨⟨(R u78 Z262 78),Z3721,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1070,(R Z5407 u63 63),Z1070,Z1070⟩,⟨Z1871,Z6406,Z1871,Z1871⟩,⟨Z2662,Z7558,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z472 78),Z4275,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1229,(R Z5575 u62 62),Z1229,Z1229⟩,⟨(R u48 Z2032 48),Z6658,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 Z2897 120),Z7846,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4587 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1472,Z5763,Z1472,Z1472⟩,⟨Z2219,Z7072,Z2219,Z2219⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z916,(R Z5234 u63 63),Z916,Z916⟩,⟨Z1746,Z6194,Z1746,Z1746⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7429,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u79 Z327 79),Z3784,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1117,(R (R (R Z5442 u32 32) u63 63) u91 91),Z1117,Z1117⟩,⟨Z1935,Z6470,Z1935,Z1935⟩,⟨(R u53 Z2723 53),Z7689,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4366 u63 63) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1305,(R Z5608 u32 32),Z1305,Z1305⟩,⟨(R u121 Z2112 121),Z6740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z703 78),(R Z4691 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1532 78),(R Z5827 u63 63),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2242,Z7124,Z2242,Z2242⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3599,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R (R Z5314 u32 32) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,Z6278,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3839,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1153,(R (R Z5502 u63 63) u91 91),Z1153,Z1153⟩,⟨Z1971,Z6519,Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z7720,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4430 u32 32),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,(R (R (R Z5652 u32 32) u62 62) u63 63),Z1338,Z1338⟩,⟨Z2159,Z6837,Z2159,Z2159⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 Z746 79),Z5080,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨Z2320,Z7192,Z2320,Z2320⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5142,Z811,Z811⟩,⟨Z1649,Z6070,Z1649,Z1649⟩,⟨(R u78 Z2392 78),Z7246,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u65 Z212 65),Z3683,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1027 53),Z5368,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6354,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2622,Z7512,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z428 65),(R Z4188 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5545,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2012,Z6602,Z2012,Z2012⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7809,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4548 u62 62),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1431,(R Z5723 u62 62),Z1431,Z1431⟩,⟨Z2189,Z7018,Z2189,Z2189⟩,(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3530,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z892,(R Z5206 u62 62),Z892,Z892⟩,⟨Z1715,Z6142,Z1715,Z1715⟩,⟨(R u79 Z2445 79),Z7401,(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R u78 Z274 78),Z3737,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1090,(R (R Z5418 u32 32) u91 91),Z1090,Z1090⟩,⟨(R u53 Z1891 53),Z6422,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u60 Z2668 60),Z7584,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4306 u62 62),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1250 57),(R (R Z5586 u62 62) u63 63),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2060,Z6674,Z2060,Z2060⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u78 Z691 78),Z4604,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1496,(R Z5778 u63 63),Z1496,Z1496⟩,⟨Z2223,Z7077,Z2223,Z2223⟩,Z3209⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3575,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z938,(R (R Z5245 u32 32) u62 62),Z938,Z938⟩,⟨Z1755,Z6214,Z1755,Z1755⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7436,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3791,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1124,(R (R Z5462 u62 62) u91 91),Z1124,Z1124⟩,⟨Z1945,Z6482,Z1945,Z1945⟩,⟨(R u53 Z2731 53),Z7694,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4378,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z5615 u32 32) u62 62),Z1313,Z1313⟩,⟨(R u121 Z2121 121),Z6768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z734 79),(R Z4706 u63 63),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u78 Z1536 78),(R Z5855 u62 62),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u60 (R u48 Z2254 48) 60),Z7132,(R u60 (R u48 Z2254 48) 60),(R u60 (R u48 Z2254 48) 60)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R Z5327 u32 32),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z6298,Z1802,Z1802⟩,⟨Z2560,Z7456,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z377 68),Z3858,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1160,(R Z5511 u32 32),Z1160,Z1160⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨(R u53 Z2760 53),Z7730,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,(R Z4448 u32 32),Z595,Z595⟩,⟨Z1347,Z5666,Z1347,Z1347⟩,⟨Z2167,Z6895,Z2167,Z2167⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z750 79),(R (R Z5089 u32 32) u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u79 Z1582 79),Z5998,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2344,Z7196,Z2344,Z2344⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3483,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z5155 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1656 u128 128),Z6086,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2401,Z7278,Z2401,Z2401⟩⟩,⟨⟨Z225,Z3692,Z225,Z225⟩,⟨(R u117 Z1056 117),Z5376,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),Z6370,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z7518,Z2639,Z2639⟩⟩,⟨⟨Z440,(R Z4248 u62 62),Z440,Z440⟩,⟨(R u120 Z1217 120),Z5551,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2024,Z6618,Z2024,Z2024⟩,⟨(R u117 Z2844 117),Z7824,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4558,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1443 u91 91) u124 124),(R Z5741 u62 62),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2198,Z7031,Z2198,Z2198⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R Z5222 u32 32),Z901,Z901⟩,⟨Z1729,Z6158,Z1729,Z1729⟩,⟨(R u48 Z2455 48),Z7412,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R Z303 u15 15),Z3756,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1101,(R (R Z5431 u32 32) u91 91),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6434,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2693 120),Z7613,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z493,(R Z4326 u91 91),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5590 u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),Z6682,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u78 Z695 78),(R Z4644 u62 62),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,(R Z5794 u62 62),Z1500,Z1500⟩,⟨Z2234,Z7087,Z2234,Z2234⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3583,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z950,(R Z5266 u62 62),Z950,Z950⟩,⟨Z1763,Z6234,Z1763,Z1763⟩,⟨(R u48 Z2472 48),Z7440,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1128,(R (R Z5479 u62 62) u91 91),Z1128,Z1128⟩,⟨Z1952,Z6502,Z1952,Z1952⟩,⟨(R u117 Z2738 117),Z7701,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1322,(R Z5626 u32 32),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z738 79),(R (R Z4731 u62 62) u63 63),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u78 Z1540 78),Z5923,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2290 u112 112),Z7142,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3639,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R Z5339 u63 63),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z6310,Z1814,Z1814⟩,⟨Z2582,Z7462,Z2582,Z2582⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1172,(R Z5516 u32 32),Z1172,Z1172⟩,⟨Z1984,Z6550,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7754,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4464 u32 32) u62 62),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1359,(R Z5678 u62 62),Z1359,Z1359⟩,⟨Z2175,Z6934,Z2175,Z2175⟩,Z2999⟩,⟨⟨(R u79 Z754 79),(R Z5102 u32 32),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u79 Z1589 79),Z6014,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2348,Z7200,Z2348,Z2348⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5121 u32 32),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1601 u91 91),Z6038,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2379,Z7238,Z2379,Z2379⟩⟩,⟨⟨(R u1 Z176 1),Z3649,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),(R Z5344 u32 32),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z6326,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z7477,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),Z4127,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1180,(R Z5530 u62 62),Z1180,Z1180⟩,⟨Z2004,Z6570,Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z7782,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4508 u62 62),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1394,(R Z5686 u63 63),Z1394,Z1394⟩,⟨Z2180,Z6942,Z2180,Z2180⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5171 u63 63),Z864,Z864⟩,⟨(R u1 Z1668 1),Z6114,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2438,Z7301,Z2438,Z2438⟩⟩,⟨⟨Z251,Z3713,Z251,Z251⟩,⟨(R u117 Z1065 117),(R Z5395 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),Z6390,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,Z7541,Z2658,Z2658⟩⟩,⟨⟨(R Z465 u14 14),(R Z4262 u32 32),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u120 Z1224 120),(R Z5564 u62 62),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2029,Z6642,Z2029,Z2029⟩,⟨(R u120 Z2891 120),Z7837,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4582 u62 62),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1450,(R Z5759 u62 62),Z1450,Z1450⟩,⟨Z2215,Z7068,Z2215,Z2215⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z913,Z5227,Z913,Z913⟩,⟨Z1740,Z6182,Z1740,Z1740⟩,⟨(R u48 Z2461 48),Z7420,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u79 Z316 79),Z3780,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1113,(R (R Z5437 u32 32) u91 91),Z1113,Z1113⟩,⟨(R u117 Z1917 117),Z6458,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2705 120),Z7639,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z523,(R Z4352 u91 91),Z523,Z523⟩,⟨Z1299,(R Z5598 u32 32),Z1299,Z1299⟩,⟨(R u57 Z2093 57),Z6719,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z700 78),(R Z4688 u62 62),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1528,(R (R Z5816 u62 62) u63 63),Z1528,Z1528⟩,⟨Z2239,Z7120,Z2239,Z2239⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z968 u91 91),(R Z5302 u63 63),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,Z6262,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7447,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1137,(R (R Z5497 u62 62) u91 91),Z1137,Z1137⟩,⟨Z1965,Z6515,Z1965,Z1965⟩,⟨(R u117 Z2745 117),Z7713,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4420 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1335,(R (R Z5642 u32 32) u63 63),Z1335,Z1335⟩,⟨Z2151,Z6833,Z2151,Z2151⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u79 Z743 79),(R Z5075 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u78 Z1545 78),Z5970,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2295,Z7188,Z2295,Z2295⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u79 Z790 79),Z5132,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1640,Z6054,Z1640,Z1640⟩,⟨(R u78 Z2383 78),Z7243,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z206 65),Z3675,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),(R (R Z5351 u32 32) u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z6338,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z7495,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z422 65),Z4156,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1185,(R Z5540 u62 62),Z1185,Z1185⟩,⟨Z2009,Z6582,Z2009,Z2009⟩,⟨(R u53 Z2819 53),Z7803,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4512 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u60 Z1404 60),(R (R Z5707 u62 62) u63 63),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2186,Z6986,Z2186,Z2186⟩,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,(R (R Z5192 u62 62) u63 63),Z888,Z888⟩,⟨(R u65 Z1700 65),Z6130,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2442 79),Z7351,(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨(R u78 Z263 78),Z3722,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1076,(R Z5410 u62 62),Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z6410,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2663,Z7573,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z473 78),Z4276,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1239 57),(R Z5576 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2034,Z6662,Z2034,Z2034⟩,(R u120 Z2901 120)⟩,⟨⟨(R u78 Z688 78),(R Z4588 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1473,(R Z5766 u62 62),Z1473,Z1473⟩,⟨Z2220,Z7073,Z2220,Z2220⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3568,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,(R Z5235 u32 32),Z917,Z917⟩,⟨Z1749,Z6202,Z1749,Z1749⟩,⟨(R u48 Z2465 48),Z7430,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z330,Z3786,Z330,Z330⟩,⟨Z1118,(R Z5445 u91 91),Z1118,Z1118⟩,⟨Z1937,Z6473,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z7691,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z546,(R (R Z4368 u63 63) u91 91),Z546,Z546⟩,⟨Z1308,(R Z5609 u32 32),Z1308,Z1308⟩,⟨(R u121 Z2115 121),Z6742,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z704 78),(R Z4692 u63 63),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1533,(R Z5830 u62 62),Z1533,Z1533⟩,⟨(R u48 Z2243 48),Z7126,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3601,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R Z5322 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1792,Z6282,Z1792,Z1792⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7453,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3840,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,(R (R (R Z5508 u62 62) u63 63) u91 91),Z1155,Z1155⟩,⟨Z1972,Z6522,Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z7721,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4432 u32 32),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R Z5661 u62 62),Z1339,Z1339⟩,⟨Z2163,Z6874,Z2163,Z2163⟩,(R u57 Z2956 57)⟩,⟨⟨(R u79 Z747 79),Z5082,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1564,Z5986,Z1564,Z1564⟩,⟨Z2321,Z7193,Z2321,Z2321⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5146 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,Z6074,Z1653,Z1653⟩,⟨(R u78 Z2393 78),Z7248,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1032 53),(R Z5371 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6358,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z7514,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),(R Z4196 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5546,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2013,Z6606,Z2013,Z2013⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7810,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4552 u63 63),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1432,(R Z5724 u63 63),Z1432,Z1432⟩,⟨Z2193,Z7023,Z2193,Z2193⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3531,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z5207 u63 63),Z895,Z895⟩,⟨Z1720,Z6146,Z1720,Z1720⟩,⟨(R u79 Z2446 79),Z7402,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨Z277,Z3738,Z277,Z277⟩,⟨Z1093,(R Z5426 u91 91),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z6426,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u60 Z2674 60),Z7598,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z482,(R Z4310 u63 63),Z482,Z482⟩,⟨(R u121 Z1268 121),(R Z5587 u32 32),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2062 120),Z6676,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u78 Z692 78),(R Z4616 u62 62),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1497,(R Z5781 u62 62),Z1497,Z1497⟩,⟨Z2224,Z7078,Z2224,Z2224⟩,Z3256⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3577,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z940,(R (R Z5246 u32 32) u63 63),Z940,Z940⟩,⟨Z1760,Z6218,Z1760,Z1760⟩,⟨(R u48 Z2469 48),Z7437,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1125,(R Z5465 u91 91),Z1125,Z1125⟩,⟨Z1948,Z6486,Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z7695,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4380,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,(R (R Z5616 u32 32) u63 63),Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z6781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z735 79),(R Z4708 u63 63),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1537,(R Z5856 u63 63),Z1537,Z1537⟩,⟨Z2270,Z7135,Z2270,Z2270⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3633,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),Z5330,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,Z6299,Z1803,Z1803⟩,⟨Z2572,Z7457,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1161,(R Z5512 u32 32),Z1161,Z1161⟩,⟨Z1976,Z6542,Z1976,Z1976⟩,⟨(R u53 Z2763 53),Z7734,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z599,(R Z4450 u32 32),Z599,Z599⟩,⟨Z1348,Z5667,Z1348,Z1348⟩,⟨Z2169,Z6902,Z2169,Z2169⟩,(R u121 Z2980 121)⟩,⟨⟨(R u79 Z751 79),(R Z5096 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1583,Z6002,Z1583,Z1583⟩,⟨Z2345,Z7197,Z2345,Z2345⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5156 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1657 u128 128),Z6090,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u48 Z2402 48),Z7280,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z228,Z3707,Z228,Z228⟩,⟨(R u117 Z1058 117),(R Z5380 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),Z6374,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,Z7523,Z2645,Z2645⟩⟩,⟨⟨Z456,(R Z4250 u63 63),Z456,Z456⟩,⟨Z1219,Z5553,Z1219,Z1219⟩,⟨Z2025,Z6622,Z2025,Z2025⟩,⟨(R u117 Z2845 117),Z7827,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4560,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5745 u62 62),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2204,Z7038,Z2204,Z2204⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3545,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z903,Z5223,Z903,Z903⟩,⟨Z1734,Z6162,Z1734,Z1734⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7414,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z304,Z3763,Z304,Z304⟩,⟨Z1104,(R (R Z5432 u32 32) u91 91),Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z6438,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2696,Z7618,Z2696,Z2696⟩⟩,⟨⟨(R Z514 u15 15),(R Z4330 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5592 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u112 112),Z6690,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z696 78),(R Z4648 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1505,(R Z5795 u63 63),Z1505,Z1505⟩,⟨Z2235,Z7089,Z2235,Z2235⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3586,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z956,Z5269,Z956,Z956⟩,⟨Z1764,Z6238,Z1764,Z1764⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7441,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1129,(R Z5483 u91 91),Z1129,Z1129⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z7702,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4402,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1325,(R Z5627 u32 32),Z1325,Z1325⟩,⟨Z2131,Z6789,Z2131,Z2131⟩,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z739 79),(R (R Z4732 u62 62) u63 63),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1541,Z5954,Z1541,Z1541⟩,⟨(R (R Z2291 u112 112) u124 124),Z7158,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3641,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R Z5340 u32 32),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z6314,Z1815,Z1815⟩,⟨Z2585,Z7468,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1176,(R (R Z5519 u32 32) u62 62),Z1176,Z1176⟩,⟨Z1986,Z6552,Z1986,Z1986⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7756,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4466 u32 32) u63 63),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1363,(R Z5679 u63 63),Z1363,Z1363⟩,⟨Z2176,Z6935,Z2176,Z2176⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u79 Z755 79),Z5105,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u79 Z1593 79),Z6018,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u48 Z2349 48),Z7204,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3428,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u79 (R u78 Z785 78) 79),(R Z5122 u32 32),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1633,Z6042,Z1633,Z1633⟩,⟨Z2380,Z7240,Z2380,Z2380⟩⟩,⟨⟨(R u1 Z180 1),Z3651,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R Z5346 u32 32),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z6330,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2605,Z7479,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z415 65),Z4128,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1181,(R Z5531 u63 63),Z1181,Z1181⟩,⟨Z2005,Z6574,Z2005,Z2005⟩,⟨(R u117 Z2788 117),Z7785,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4509 u63 63),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1396,(R Z5696 u62 62),Z1396,Z1396⟩,⟨Z2183,Z6964,Z2183,Z2183⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5178,Z882,Z882⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z7303,Z2439,Z2439⟩⟩,⟨⟨(R Z253 u14 14),Z3718,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1067 117),(R Z5396 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),Z6394,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,Z7555,Z2660,Z2660⟩⟩,⟨⟨(R Z466 u14 14),Z4272,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u120 Z1226 120),(R Z5565 u63 63),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z2030,Z6646,Z2030,Z2030⟩,⟨(R u120 Z2892 120),Z7843,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4584 u62 62),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1469,(R Z5760 u63 63),Z1469,Z1469⟩,⟨Z2216,Z7069,Z2216,Z2216⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3563,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z914,Z5229,Z914,Z914⟩,⟨Z1743,Z6186,Z1743,Z1743⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7421,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u79 Z321 79),Z3782,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1114,(R (R Z5438 u32 32) u91 91),Z1114,Z1114⟩,⟨Z1919,Z6462,Z1919,Z1919⟩,⟨(R Z2716 u124 124),Z7678,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4362 u62 62) u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1300,(R (R Z5606 u32 32) u62 62),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z701 78),(R Z4689 u63 63),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1529 78),Z5823,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2240,Z7122,Z2240,Z2240⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3595,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z969 u91 91),(R Z5305 u62 62),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,Z6266,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7448,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1146,(R (R Z5498 u63 63) u91 91),Z1146,Z1146⟩,⟨Z1966,Z6517,Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z7715,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4422 u32 32),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,(R (R Z5645 u32 32) u62 62),Z1336,Z1336⟩,⟨Z2154,Z6834,Z2154,Z2154⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u79 Z744 79),Z5076,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u78 Z1546 78),Z5974,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2299,Z7189,Z2299,Z2299⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z796 78),(R Z5136 u62 62),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1643,Z6058,Z1643,Z1643⟩,⟨(R u78 Z2384 78),Z7244,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3677,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),(R Z5361 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z6342,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2611,Z7499,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z424 65),(R Z4182 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),Z5542,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2010,Z6586,Z2010,Z2010⟩,⟨(R u53 Z2822 53),Z7806,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4514,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u60 Z1410 60),Z5712,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2187,Z6987,Z2187,Z2187⟩,(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z890,(R Z5195 u32 32),Z890,Z890⟩,⟨Z1706,Z6134,Z1706,Z1706⟩,⟨(R u79 Z2443 79),Z7388,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u78 Z268 78),Z3733,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1087,(R Z5411 u63 63),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z6414,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2665,Z7582,Z2665,Z2665⟩⟩,⟨⟨Z476,Z4280,Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5579 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u56 56),Z6666,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u120 Z2904 120)⟩,⟨⟨(R u78 Z689 78),Z4592,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1484,(R Z5767 u63 63),Z1484,Z1484⟩,⟨Z2221,Z7075,Z2221,Z2221⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3572,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z924,(R Z5237 u32 32),Z924,Z924⟩,⟨Z1750,Z6206,Z1750,Z1750⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7434,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z334,Z3787,Z334,Z334⟩,⟨Z1119,(R (R Z5452 u62 62) u91 91),Z1119,Z1119⟩,⟨Z1939,Z6474,Z1939,Z1939⟩,⟨(R u53 Z2726 53),Z7692,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4370 u32 32),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,(R Z5611 u32 32),Z1310,Z1310⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z732 79),(R Z4702 u62 62),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u78 Z1534 78),(R Z5831 u63 63),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u60 Z2245 60),Z7128,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3611,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R (R Z5325 u62 62) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1796,Z6286,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7454,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1156,(R Z5509 u32 32),Z1156,Z1156⟩,⟨Z1973,Z6526,Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z7723,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4436 u32 32),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R Z5662 u63 63),Z1340,Z1340⟩,⟨Z2164,Z6876,Z2164,Z2164⟩,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z748 79),Z5083,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5990,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2325,Z7194,Z2325,Z2325⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z833,Z5148,Z833,Z833⟩,⟨(R Z1654 u128 128),Z6078,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u78 Z2394 78),Z7259,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z214 65),Z3686,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),(R Z5372 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z6362,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z7516,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z431 65),(R Z4202 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5549 u62 62),Z1210,Z1210⟩,⟨Z2014,Z6610,Z2014,Z2014⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7812,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u79 Z640 79),Z4554,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1441 u91 91),(R Z5730 u62 62),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2194,Z7027,Z2194,Z2194⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,(R (R Z5209 u32 32) u91 91),Z897,Z897⟩,⟨Z1724,Z6150,Z1724,Z1724⟩,⟨(R u79 Z2447 79),Z7405,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨Z281,Z3739,Z281,Z281⟩,⟨Z1098,(R (R Z5429 u62 62) u91 91),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6430,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u60 Z2680 60),Z7599,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4312 u63 63),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1270 121),(R Z5588 u32 32),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2066 120),Z6677,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u78 Z693 78),(R Z4620 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1498,(R Z5782 u63 63),Z1498,Z1498⟩,⟨Z2226,Z7080,Z2226,Z2226⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3579,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z941,Z5247,Z941,Z941⟩,⟨Z1761,Z6222,Z1761,Z1761⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7438,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1126,(R (R Z5471 u62 62) u91 91),Z1126,Z1126⟩,⟨Z1949,Z6494,Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z7699,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4382,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,(R Z5620 u32 32),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6783,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z736 79),(R (R Z4729 u62 62) u63 63),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u78 Z1538 78),(R (R Z5862 u62 62) u63 63),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2272,Z7137,Z2272,Z2272⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3635,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),Z5335,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z6302,Z1808,Z1808⟩,⟨Z2576,Z7458,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1163,(R Z5513 u32 32),Z1163,Z1163⟩,⟨Z1977,Z6546,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7736,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z618,(R Z4452 u32 32),Z618,Z618⟩,⟨Z1349,(R Z5670 u62 62),Z1349,Z1349⟩,⟨Z2173,Z6910,Z2173,Z2173⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z752 79),(R (R Z5100 u62 62) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1587 79),Z6006,(R u79 Z1587 79),(R u79 Z1587 79)⟩,⟨Z2346,Z7198,Z2346,Z2346⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5159,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1658 u128 128),Z6094,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u48 Z2403 48),Z7284,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R u117 Z1059 117),(R Z5381 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),Z6378,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2647,Z7525,Z2647,Z2647⟩⟩,⟨⟨(R Z461 u14 14),(R Z4252 u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u120 Z1221 120),Z5554,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2026,Z6630,Z2026,Z2026⟩,⟨(R u117 Z2846 117),Z7833,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4566,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z5752 u62 62) u63 63),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2207,Z7044,Z2207,Z2207⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨Z905,Z5224,Z905,Z905⟩,⟨Z1735,Z6170,Z1735,Z1735⟩,⟨(R u48 Z2458 48),Z7416,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z306 u15 15),Z3775,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1105,(R (R Z5433 u32 32) u91 91),Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z6442,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2698 120),Z7620,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4334 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1282 u91 91),(R Z5593 u32 32),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2083,Z6694,Z2083,Z2083⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z697 78),Z4674,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5802,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2236,Z7090,Z2236,Z2236⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z964 u91 91),(R Z5283 u62 62),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7442,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3809,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1132,(R (R Z5486 u62 62) u91 91),Z1132,Z1132⟩,⟨Z1961,Z6510,Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z7707,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4414 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,(R (R Z5630 u32 32) u62 62),Z1328,Z1328⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z740 79),(R Z5060 u32 32),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u78 Z1542 78),Z5958,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2292 u124 124),Z7161,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3642,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R Z5341 u32 32),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z6316,Z1816,Z1816⟩,⟨Z2598,Z7474,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R (R Z5520 u32 32) u63 63),Z1177,Z1177⟩,⟨Z1995,Z6554,Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z7759,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4468 u32 32) u63 63),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1364,Z5681,Z1364,Z1364⟩,⟨Z2177,Z6937,Z2177,Z2177⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u79 Z756 79),(R Z5114 u63 63),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1594,Z6022,Z1594,Z1594⟩,⟨(R u48 Z2350 48),Z7220,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3430,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 (R u78 Z786 78) 79),(R (R Z5125 u32 32) u62 62),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1634,Z6046,Z1634,Z1634⟩,⟨(R u78 Z2381 78),Z7241,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u1 Z186 1),Z3671,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),(R Z5347 u32 32),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6334,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,Z7480,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z418 65),(R Z4138 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5534,Z1182,Z1182⟩,⟨Z2007,Z6578,Z2007,Z2007⟩,⟨(R u117 Z2789 117),Z7787,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4510 u63 63),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1397,(R Z5697 u63 63),Z1397,Z1397⟩,⟨Z2184,Z6966,Z2184,Z2184⟩,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R Z5182 u63 63),Z885,Z885⟩,⟨(R u65 Z1692 65),Z6122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2440 79),Z7343,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R Z254 u14 14),Z3719,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1069 117),Z5403,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z6402,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z7557,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z467 78),Z4274,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u120 Z1228 120),Z5572,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2031,Z6654,Z2031,Z2031⟩,⟨(R u120 Z2895 120),Z7844,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4586 u63 63),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1471,Z5762,Z1471,Z1471⟩,⟨Z2217,Z7071,Z2217,Z2217⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3564,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z915,(R Z5233 u62 62),Z915,Z915⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨(R u48 Z2463 48),Z7425,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u79 Z322 79),Z3783,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1116,(R (R (R Z5441 u32 32) u62 62) u91 91),Z1116,Z1116⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z7679,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4364 u62 62) u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1302,(R (R Z5607 u32 32) u63 63),Z1302,Z1302⟩,⟨(R u57 Z2099 57),Z6737,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z702 78),(R Z4690 u63 63),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1530,(R Z5826 u62 62),Z1530,Z1530⟩,⟨Z2241,Z7123,Z2241,Z2241⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3596,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z970,(R (R Z5312 u62 62) u63 63),Z970,Z970⟩,⟨Z1789,Z6270,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7449,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1151,(R (R Z5501 u62 62) u91 91),Z1151,Z1151⟩,⟨Z1968,Z6518,Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z7718,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4428 u32 32),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R (R Z5646 u32 32) u63 63),Z1337,Z1337⟩,⟨Z2157,Z6836,Z2157,Z2157⟩,(R u57 Z2954 57)⟩,⟨⟨(R u79 Z745 79),Z5078,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1548,Z5978,Z1548,Z1548⟩,⟨Z2316,Z7191,Z2316,Z2316⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z798 78),(R Z5137 u63 63),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1644,Z6062,Z1644,Z1644⟩,⟨Z2391,Z7245,Z2391,Z2391⟩⟩,⟨⟨(R u65 Z208 65),Z3682,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),(R Z5362 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z6350,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z7508,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),(R Z4186 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),Z5543,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2011,Z6594,Z2011,Z2011⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7808,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z635 78),Z4536,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R Z5715 u62 62),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2188,Z6989,Z2188,Z2188⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3527,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z891,Z5202,Z891,Z891⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨Z2444,Z7400,Z2444,Z2444⟩⟩,⟨⟨(R u78 Z269 78),Z3735,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1088,(R (R Z5417 u62 62) u63 63),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z6418,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z7583,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z478 78),Z4296,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1248 57),(R Z5580 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2059 120),Z6673,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u78 Z690 78),Z4600,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1495,(R Z5777 u62 62),Z1495,Z1495⟩,⟨Z2222,Z7076,Z2222,Z2222⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3574,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z935,(R Z5238 u32 32),Z935,Z935⟩,⟨Z1752,Z6210,Z1752,Z1752⟩,⟨(R u48 Z2467 48),Z7435,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3789,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1123,(R (R Z5453 u63 63) u91 91),Z1123,Z1123⟩,⟨Z1942,Z6478,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z7693,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4372 u32 32),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1312,(R Z5612 u32 32),Z1312,Z1312⟩,⟨(R u121 Z2119 121),Z6753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z733 79),(R Z4704 u62 62),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1535,(R (R Z5837 u62 62) u63 63),Z1535,Z1535⟩,⟨(R u60 (R u48 Z2248 48) 60),Z7131,(R u60 (R u48 Z2248 48) 60),(R u60 (R u48 Z2248 48) 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R (R Z5326 u63 63) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,Z6294,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7455,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1158,(R Z5510 u32 32),Z1158,Z1158⟩,⟨Z1974,Z6534,Z1974,Z1974⟩,⟨(R u53 Z2759 53),Z7724,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4446 u32 32),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1346,Z5663,Z1346,Z1346⟩,⟨Z2166,Z6886,Z2166,Z2166⟩,(R u121 Z2978 121)⟩,⟨⟨(R u79 Z749 79),(R Z5087 u63 63),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1581,Z5994,Z1581,Z1581⟩,⟨Z2342,Z7195,Z2342,Z2342⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3477,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z5149,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1655 u128 128),Z6082,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2395 u112 112),Z7261,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3689,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),Z5374,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),Z6366,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,Z7517,Z2635,Z2635⟩⟩,⟨⟨Z436,(R Z4246 u62 62),Z436,Z436⟩,⟨(R u120 Z1212 120),(R Z5550 u63 63),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2021,Z6614,Z2021,Z2021⟩,⟨(R u117 Z2843 117),Z7819,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4556,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1442 u91 91) u124 124),(R Z5731 u63 63),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨Z2196,Z7028,Z2196,Z2196⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,(R (R Z5221 u63 63) u91 91),Z899,Z899⟩,⟨Z1726,Z6154,Z1726,Z1726⟩,⟨(R Z2448 u112 112),Z7411,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z302 u15 15),Z3741,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1100,(R (R Z5430 u63 63) u91 91),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z6431,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u60 Z2681 60),Z7601,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z490,(R (R Z4318 u32 32) u91 91),Z490,Z490⟩,⟨(R u121 Z1271 121),(R Z5589 u32 32),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2068 120),Z6678,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u78 Z694 78),(R Z4642 u62 62),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1499,(R (R Z5788 u62 62) u63 63),Z1499,Z1499⟩,⟨Z2233,Z7084,Z2233,Z2233⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3582,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z942,Z5263,Z942,Z942⟩,⟨Z1762,Z6226,Z1762,Z1762⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7439,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3805,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1127,(R Z5476 u91 91),Z1127,Z1127⟩,⟨Z1951,Z6498,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z7700,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4386,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z5623 u32 32) u62 62),Z1319,Z1319⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z737 79),(R (R Z4730 u62 62) u63 63),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1539,(R (R Z5868 u62 62) u63 63),Z1539,Z1539⟩,⟨(R (R Z2289 u112 112) u124 124),Z7139,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3637,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R Z5338 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z6306,Z1813,Z1813⟩,⟨Z2581,Z7459,Z2581,Z2581⟩⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨Z1167,(R Z5515 u32 32),Z1167,Z1167⟩,⟨Z1982,Z6549,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7746,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z619,(R (R Z4462 u32 32) u62 62),Z619,Z619⟩,⟨Z1358,(R Z5671 u63 63),Z1358,Z1358⟩,⟨Z2174,Z6933,Z2174,Z2174⟩,(R u121 Z2982 121)⟩,⟨⟨(R u79 Z753 79),(R (R Z5101 u63 63) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1588,Z6010,Z1588,Z1588⟩,⟨Z2347,Z7199,Z2347,Z2347⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z5166,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6102,Z1659,Z1659⟩,⟨(R u48 Z2406 48),Z7296,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3710,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1062 117),(R Z5388 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),Z6382,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2648,Z7526,Z2648,Z2648⟩⟩,⟨⟨(R Z462 u14 14),(R Z4254 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1222,(R Z5557 u62 62),Z1222,Z1222⟩,⟨Z2027,Z6634,Z2027,Z2027⟩,⟨(R u117 Z2847 117),Z7834,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4568,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1446 u124 124),Z5753,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2210,Z7047,Z2210,Z2210⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3547,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z908,Z5225,Z908,Z908⟩,⟨Z1736,Z6174,Z1736,Z1736⟩,⟨(R u48 Z2459 48),Z7417,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z307 u15 15),Z3776,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1108,(R (R Z5434 u32 32) u91 91),Z1108,Z1108⟩,⟨(R u117 Z1913 117),Z6450,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2699 120),Z7624,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z517,(R Z4346 u91 91),Z517,Z517⟩,⟨Z1288,(R (R Z5596 u32 32) u62 62),Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z6702,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z698 78),Z4676,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5806 u63 63),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2237,Z7101,Z2237,Z2237⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z966,(R Z5290 u62 62),Z966,Z966⟩,⟨Z1771,Z6246,Z1771,Z1771⟩,⟨Z2507,Z7444,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1134,(R (R Z5487 u63 63) u91 91),Z1134,Z1134⟩,⟨Z1962,Z6513,Z1962,Z1962⟩,⟨(R u117 Z2742 117),Z7708,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4416 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,(R (R Z5631 u32 32) u63 63),Z1331,Z1331⟩,⟨Z2147,Z6816,Z2147,Z2147⟩,Z2946⟩,⟨⟨(R u79 Z741 79),Z5067,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u78 Z1543 78),Z5962,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7163,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3644,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),(R Z5342 u32 32),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6318,Z1818,Z1818⟩,⟨Z2600,Z7475,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z395 1),Z3881,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1178,Z5523,Z1178,Z1178⟩,⟨Z1998,Z6558,Z1998,Z1998⟩,⟨(R u117 Z2785 117),Z7760,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4480,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1365,Z5682,Z1365,Z1365⟩,⟨Z2178,Z6940,Z2178,Z2178⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u79 Z757 79),(R Z5117 u32 32),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u79 Z1595 79),Z6030,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2353,Z7221,Z2353,Z2353⟩,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29122 ok29122)
