import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s34924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 8560081975002093977638) (lf 90117)) (node (lf 3288670247) (lf 138547525812324) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 9372063008604333998182) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 7010456380421731205134) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1384581) (lf 3375457) (lf 122060286918716) (lf 1384581)) (node (lf 97318524510351) (lf 918833291707645998) (lf 97318524510351) (lf 97318524510351)) (node (lf 16175079569) (lf 1022435872735952918) (lf 16175079569) (lf 16175079569)) (node (lf 2089199) (lf 999887088138846228) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 1080958477629521964) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 1117010367412633686) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 138003608895536) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 1153022669743390742) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832328845) (lf 1135009369605242938) (lf 14832328845) (lf 14832328845)) (node (lf 2089151) (lf 9371927886321861476428) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (node (lf 1720444884832141422) (lf 828750296393383968) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335429) (lf 3178809) (lf 828759092486406192) (lf 1335429)) (node (lf 12416589993) (lf 1135043454599921784) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1022425976460066828) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 1153011674090078222) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3285391) (lf 1153042463637340222) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9150503890549486485550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 140752723329050) (lf 14564352149) (lf 14564352149)) (node (lf 141303419347121) (lf 999900282278576148) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220755) (lf 102266662068282) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 126455917625444) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 124809334456380) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543862660726840) (lf 1153040261929697302) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228128783) (lf 1117004866700378188) (lf 4228128783) (lf 4228128783)) (node (lf 104465954111648) (lf 9371927891819419615318) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101304993) (lf 7010501415318493364236) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969585) (lf 8560145022098342395936) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1155205) (lf 3178821) (lf 1153029268558086192) (lf 1155205)) (node (lf 12550758539) (lf 981883686356729900) (lf 12550758539) (lf 12550758539)) (node (lf 15906611405) (lf 1022424877082640398) (lf 15906611405) (lf 15906611405)) (node (lf 9224444023323630321834) (lf 972855590743670798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112711552835723) (lf 3187075) (lf 140752388145222) (lf 112711552835723)) (node (lf 11879686289) (lf 1144009971320258606) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070428668052) (lf 140754333990944) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023669) (lf 6789095455934860443670) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 12080701540) (lf 3825410071) (lf 3825410071)) (node (lf 16711622837) (lf 9371864826031473524794) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 124809469526084) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 792718200839471130) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 1117010364392734806) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 1008926170010091610) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 855760899175579660) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 1153049058693939232) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335879) (lf 3424599) (lf 1153030368606601272) (lf 335879)) (node (lf 792728653582860428) (lf 9371909854331165917228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040648847) (lf 1022421578950361108) (lf 16040648847) (lf 16040648847)) (node (lf 16980484269) (lf 999920073085517838) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 98967590314028) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1116994974249844794) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1022424878693253158) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 999887088273063958) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 963872580610506757) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078618) (lf 1135009369001066554) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843421) (lf 1044959922884509788) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 1153042461221421082) (lf 2072701) (lf 2072701))) (node (node (lf 810742502202318980) (lf 1144034160575987719) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023044291) (lf 1144037459110953056) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 5682272792713718054926) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 990882084149493796) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 1153022670817132582) (lf 155655)) (node (lf 3825541157) (lf 139647037456484) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1022395190134030348) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803241) (lf 6493974567954688507918) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646737) (lf 3514795) (lf 140752253059132) (lf 1646737)) (node (lf 105015240155279) (lf 1035926882019491886) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 1044959918186889238) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913457) (lf 738671706776043540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1144008872278605868) (lf 14161191059) (lf 14161191059)) (node (lf 12819259543) (lf 119858847842394) (lf 12819259543) (lf 12819259543)) (node (lf 12691792317210438467608) (lf 124806918275128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 122055857504278) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832279693) (lf 1144016568994218042) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866543) (lf 1035940071327170636) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556802080) (lf 6051207673089068548108) (lf 193520556802080) (lf 193520556802080)) (node (lf 14093884496544902529086) (lf 999900283083882528) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3309881) (lf 855780690384879664) (lf 1597575)) (node (lf 1400875) (lf 1144052852273938437) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 1044959917515800588) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056429) (lf 792711603769704462) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3457393) (lf 1153030369411907652) (lf 11476885643)) (node (lf 62125695688721) (lf 8855401021365870575662) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482329) (lf 1022413883174158368) (lf 16443482329) (lf 16443482329)) (node (lf 16175145137) (lf 122055723286548) (lf 16175145137) (lf 16175145137))) (node (node (lf 1482901) (lf 112162266734668) (lf 1482901) (lf 1482901)) (node (lf 1405189058262794264) (lf 139650057355364) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1794139) (lf 17181925436) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 1044957169407819798) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228046863) (lf 1144026464464650316) (lf 4228046863) (lf 4228046863)) (node (lf 1153025970560958624) (lf 9298167937122211463254) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 17248821409) (lf 1153011673955860492) (lf 17248821409) (lf 17248821409)) (node (lf 141304224751857) (lf 7969885240535582031904) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1105927) (lf 3293509) (lf 999920075367219248) (lf 1105927)) (node (lf 33538124898341) (lf 1080962878159061036) (lf 33538124898341) (lf 33538124898341)) (node (lf 1827019) (lf 124809469083662) (lf 1827019) (lf 1827019)) (node (lf 7584194637) (lf 7969849201842958352398) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 1153042465382170712) (lf 7527046280383705464964)) (node (lf 8855234388183685070992) (lf 9298239972726016966702) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 124805576097828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 999883789738131478) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 131953476034672) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399027) (lf 9150548933142830039098) (lf 34638710399027) (lf 34638710399027)) (node (lf 68725987057755) (lf 1022438074980466758) (lf 68725987057755) (lf 68725987057755)) (node (lf 9187586568371679461560) (lf 999900282681229338) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013887651) (lf 1008926172358901850) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 1135026961187111002) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 140746884087820) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 792723698397610020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598033) (lf 3227993) (lf 1153042463234687032) (lf 598033)) (node (lf 1062944631225090188) (lf 9298140892434703007788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843405) (lf 138003608666132) (lf 1843405) (lf 1843405)) (node (lf 8523751535) (lf 140752387686414) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 837764092583575559) (lf 10805715087) (lf 10805715087)) (node (lf 134702322458773) (lf 981896881033134156) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 138003608813606) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980582645) (lf 999889287296352278) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107389979) (lf 981886982274367546) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 9372026955618059157562) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072797) (lf 127558584352872) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347516) (lf 999889287967440928) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811084653856798556166) (lf 1035951068523839584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 9298240000213807661152) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 6789077437138304417806) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195157) (lf 1153025969217847332) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 999903582021468198) (lf 286731)) (node (lf 7046897705) (lf 1117019160485757030) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 1022405085738827788) (lf 1679563) (lf 1679563)) (node (lf 1117020816129196200) (lf 7969714093854136991758) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 999906882167013438) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 1144013273076580398) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1022413882771505178) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138928) (lf 999890386673778708) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013756563) (lf 963865986829303854) (lf 12013756563) (lf 12013756563)) (node (lf 16577454231) (lf 1135026964945403994) (lf 16577454231) (lf 16577454231)) (node (lf 16711885015) (lf 1022435875017654328) (lf 16711885015) (lf 16711885015)) (node (lf 2023655) (lf 999903580947726358) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735308) (lf 1008918475643289676) (lf 120957017735308) (lf 120957017735308)) (node (lf 17248542905) (lf 8855473095452583051340) (lf 17248542905) (lf 17248542905)) (node (lf 141302345490653) (lf 1153006176397639692) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204310257855) (lf 990879885126238240) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3506491) (lf 990888681219260464) (lf 1335443)) (node (lf 11745468587) (lf 810743601981407276) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 1022399588314824718) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 999895883829346318) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 1153042464039993412) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 981880382990008366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443449493) (lf 1022424878290599968) (lf 16443449493) (lf 16443449493)) (node (lf 958547) (lf 1153029266679037972) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 119858848112730) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1144040761269928038) (lf 12416622745) (lf 12416622745)) (node (lf 104576584816600607743361050) (lf 124809469476926) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956283609) (lf 720660606801412122) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6509830169) (lf 1008923973201428566) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 8855473100950141190230) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 7010555458514021908492) (lf 843875) (lf 843875)) (node (lf 17249050849) (lf 999917875270189088) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 581639) (lf 3227975) (lf 855785088431390776) (lf 581639)) (node (lf 33538124849165) (lf 9150422824656682041388) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958111) (lf 140754333843470) (lf 1958111) (lf 1958111)) (node (lf 7315693613) (lf 999906878945787918) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 3539325) (lf 1044957174105440348) (lf 96216999387275)) (node (lf 1482931) (lf 9372080992216517935150) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1022438072698765348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 6125039690877872898070) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 138550545784956) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 981886980059775034) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 140752723689542) (lf 15101305051) (lf 15101305051)) (node (lf 1024123) (lf 1044919782925107226) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 1035947770123173978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9371981937213971415130) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 999917873928011788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 999895885305741348) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 990896377800671292) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1144008871808630828) (lf 34637904994343) (lf 34637904994343)) (node (lf 1974473) (lf 1022401787874983958) (lf 1974473) (lf 1974473)) (node (lf 8523735087) (lf 675621311992741908) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1080976072835465292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1022418282294476848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 7010555464011580047382) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 1008908577555300359) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 8855401037858544992332) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 5534662810227242549260) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719085) (lf 999890387479085088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745435815) (lf 1135030260326170720) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 1144040757645852772) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 7969669057857863204878) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326229) (lf 1153040262869221412) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 999920074696130598) (lf 548899)) (node (lf 15637749927) (lf 1135039056419192944) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 1022418279878557708) (lf 1663171) (lf 1663171)) (node (lf 893003) (lf 1153009475066789902) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3309929) (lf 999917877283455038) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 9297996778346138517550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1022438072027676698) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 999895884231999508) (lf 16175194289) (lf 16175194289))) (node (node (lf 1243006692703223812) (lf 1035923580867362862) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107989974287270038) (lf 1080987067951743072) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136903762043081) (lf 140752723574840) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 999907978994302998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214813711) (lf 1035940073407561804) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 9298276018015710412876) (lf 12416589985) (lf 12416589985)) (node (lf 17248821471) (lf 7010483400919983849484) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 7305766425083811184672) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 106501) (lf 3309885) (lf 7969849220534656024624) (lf 106501)) (node (lf 11745452195) (lf 9297942734051098345516) (lf 11745452195) (lf 11745452195)) (node (lf 13758980237) (lf 1022408384407977998) (lf 13758980237) (lf 13758980237)) (node (lf 1859755) (lf 8117396132835138928654) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 1153040265150922822) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 9371927869829187059758) (lf 11879702673) (lf 11879702673)) (node (lf 16443285653) (lf 124809469231136) (lf 16443285653) (lf 16443285653)) (node (lf 811091) (lf 1153042460818767892) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 123157382996064) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2039993) (lf 1135043457619820664) (lf 2039993) (lf 2039993)) (node (lf 122610245001371) (lf 140754334236734) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641107641) (lf 1153009475872096282) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319057) (lf 1035945571099918422) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 9372026971011221946454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 8560081960708442816524) (lf 57731139018789) (lf 57731139018789)) (node (lf 9482770506747171700960) (lf 8560280130087163756576) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1630343) (lf 3375437) (lf 999903583229427768) (lf 1630343)) (node (lf 97318390243469) (lf 8486421102795223040044) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624729743) (lf 1022407285298987028) (lf 13624729743) (lf 13624729743)) (node (lf 16980517101) (lf 8117540248023215046670) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 1008908583192756282) (lf 1532083) (lf 1532083)) (node (lf 135804653084887) (lf 140754334023716) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 7010483406417541988374) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 139650057355271) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 8855446063959214129210) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 1044959922616074328) (lf 1810651) (lf 1810651)) (node (lf 2072827) (lf 1153025968546758682) (lf 2072827) (lf 2072827))) (node (node (lf 6641602578041397330052) (lf 1117012563415990362) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 9372081016405773746266) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 140752387670028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260685) (lf 8560118002699601379364) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3490139) (lf 122058944577596) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 9371981911925203976236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174915785) (lf 1022418280549646358) (lf 16174915785) (lf 16174915785)) (node (lf 16175194287) (lf 999883789603913748) (lf 16175194287) (lf 16175194287))) (node (node (lf 1450129) (lf 94566926286892) (lf 1450129) (lf 1450129)) (node (lf 12416606359) (lf 981902378591273046) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061472918) (lf 1022424879364341808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 828744798835245078) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797005) (lf 1080966174076698682) (lf 10805797005) (lf 10805797005)) (node (lf 1564859) (lf 981896875664425036) (lf 1564859) (lf 1564859)) (node (lf 140202699612375) (lf 639588116927201292) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606975708) (lf 7969786161343779700768) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15503581351) (lf 126452897726564) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 9150666050922397696102) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 1153003977508569102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277079) (lf 1153049058962374692) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1153018272770555942) (lf 155653)) (node (lf 3825541159) (lf 139646433263621) (lf 3825541159) (lf 3825541159)) (node (lf 1777865) (lf 9372081023002843512934) (lf 1777865) (lf 1777865)) (node (lf 136904835915977) (lf 7969687072256372719630) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646725) (lf 3408225) (lf 140751984590908) (lf 1646725)) (node (lf 105015240155303) (lf 981883686490947630) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069563076752) (lf 1022438071759241238) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17114718383) (lf 8560009907512451268628) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 1116987274514333740) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 1135024765922148438) (lf 16577405095) (lf 16577405095)) (node (lf 66526426882121) (lf 1044959919931719728) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 855766396733718550) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 1135009369000722439) (lf 10805747853) (lf 10805747853)) (node (lf 17114325167) (lf 1008918473428697164) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800609) (lf 666609714691473420) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902529086) (lf 7010591498306157215776) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1138823) (lf 3211577) (lf 999900284157624368) (lf 1138823)) (node (lf 15637815465) (lf 1144050653250650117) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 7305658328797149446158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3375473) (lf 1044957172092174398) (lf 10403045515)) (node (lf 1450033) (lf 9298077843139431333934) (lf 1450033) (lf 1450033)) (node (lf 14832787605) (lf 140754333941786) (lf 14832787605) (lf 14832787605)) (node (lf 16175177905) (lf 8560117993903508357140) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147925139) (lf 112162266251269) (lf 12147925139) (lf 12147925139)) (node (lf 171527639466008) (lf 131953475846244) (lf 171527639466008) (lf 171527639466008)) (node (lf 16711885001) (lf 15235530812) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300009) (lf 999920073622388758) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1812127759) (lf 1117004866834595916) (lf 1812127759) (lf 1812127759)) (node (lf 140750240546992) (lf 1008923970986836054) (lf 140750240546992) (lf 140750240546992)) (node (lf 17248821465) (lf 7305649320498383061004) (lf 17248821465) (lf 17248821465)) (node (lf 17249067257) (lf 1153025968949411872) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1220741) (lf 3195205) (lf 1153030368069730352) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1008905284121002028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738445) (lf 1022425976594284558) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 122055320633358) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 3219847) (lf 1153049061244076102) (lf 11611021453)) (node (lf 16174686381) (lf 8855473078959908634670) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269451923604) (lf 1022408385884373028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056437) (lf 693636810013884438) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 126455917879398) (lf 5972893719) (lf 5972893719)) (node (lf 16711622825) (lf 8043744288718243676218) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 1044959921273897028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360920) (lf 999895884634652698) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11476967587) (lf 1135024762902249558) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 8486511200076538052698) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 972854491232043020) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335877) (lf 3490135) (lf 8117540271112959230008) (lf 335877)) (node (lf 1062946280693907620) (lf 8265123224305089069100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845455) (lf 1022424877485293588) (lf 16040845455) (lf 16040845455)) (node (lf 15906480301) (lf 8560280120191559106574) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 98967589584903) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 1135009372759359546) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 1022425978204897318) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 8560009908611962896406) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 963872583764852794) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998013082) (lf 1144016568390025274) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 140752253116508) (lf 15101305037) (lf 15101305037)) (node (lf 68727329235005) (lf 140752387784730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1368103) (lf 1144034161180262490) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 8855473106447699329120) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498697) (lf 5903633721598635327502) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244303) (lf 122056797028388) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 990883183661121574) (lf 286727)) (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 1022398488668962828) (lf 5167996939) (lf 5167996939)) (node (lf 1117024664621465800) (lf 6789122473134578204686) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1384601) (lf 3375461) (lf 127558247841852) (lf 1384601)) (node (lf 131403519221903) (lf 1080962878293278766) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 140752723296278) (lf 1761491) (lf 1761491)) (node (lf 1657386792662171752) (lf 999889287162134548) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403111059) (lf 1144008872412823596) (lf 10403111059) (lf 10403111059)) (node (lf 12013854871) (lf 1035947773143072858) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 1022421581366280248) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 140747555176470) (lf 17114783959) (lf 17114783959))) (node (node (lf 87971266199692) (lf 963882479369502796) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325167) (lf 1080976068271964236) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769312) (lf 7010438364923710062604) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304358953183) (lf 1153022670414479392) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1204363) (lf 3326265) (lf 882802288551755824) (lf 1204363)) (node (lf 3154485291) (lf 1144052852743716988) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 140752723214348) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 7010555459613533536270) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3482023) (lf 999917877686108228) (lf 13624369291)) (node (lf 62125695672337) (lf 9298122879135705120814) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832836757) (lf 1022418281220735008) (lf 14832836757) (lf 14832836757)) (node (lf 17248952497) (lf 140747420958740) (lf 17248952497) (lf 17248952497))) (node (node (lf 1237015) (lf 117659824472069) (lf 1237015) (lf 1237015)) (node (lf 1405189058262794264) (lf 1080990366486626406) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388745191374922) (lf 1022424880303865918) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905775456441) (lf 140752387751958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288063580436119574) (lf 1144026464598868044) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 140749837828256) (lf 9371954913417183887446) (lf 140749837828256) (lf 140749837828256)) (node (lf 9445746397716005191840) (lf 999890386136907788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050873) (lf 999907979665391648) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 122887) (lf 3342661) (lf 1153042462697816112) (lf 122887)) (node (lf 33538393350181) (lf 1116991675178090540) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663119) (lf 138003608616974) (lf 1663119) (lf 1663119)) (node (lf 7584194605) (lf 8117423154432903200782) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 3441021) (lf 1044957173837004888) (lf 1171471)) (node (lf 1466419) (lf 9372026949020989390894) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1022424878559035428) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 8559982887014198624278) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 136351522529400) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 9298122885732774887482) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 124809469542470) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302006923448) (lf 1153022670011826202) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8338730055520019054755) (lf 119855693725786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1144034160576069722) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 999903580276637708) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335897) (lf 3277145) (lf 140752388030520) (lf 335897)) (node (lf 1062946280693858444) (lf 9371927868729675431980) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1974477) (lf 1044959918052671508) (lf 1974477) (lf 1974477)) (node (lf 7584210991) (lf 1153049057485979662) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 918828890909671468) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 1008918478797406284) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 1044959919260631078) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 1153011674626949142) (lf 2040053) (lf 2040053))) (node (node (lf 12550627475) (lf 981886979388424199) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114732) (lf 9298276008120105762874) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980353229) (lf 17181728990) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 1153011675298037792) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144904496058220550) (lf 1035951068658057312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 9372081019704308629600) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 675618013457858574) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227925) (lf 1153029267752779812) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 1153025969352065062) (lf 548875)) (node (lf 11342766245) (lf 1135033558861054054) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022407284762116108) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579047833768) (lf 8117288046444081840142) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3359079) (lf 999907981678657598) (lf 1138699)) (node (lf 131403384938639) (lf 837765194913890350) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 1022424877887946778) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792527921200) (lf 1153012774004375572) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14161240211) (lf 981880382318559239) (lf 14161240211) (lf 14161240211)) (node (lf 16577257623) (lf 1144034164200161370) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1022438074040942648) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 8560145016600784257046) (lf 2023639) (lf 2023639))) (node (node (lf 120956615032972) (lf 1008918475777507404) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819243169) (lf 9150621000632472748108) (lf 12819243169) (lf 12819243169)) (node (lf 15101321433) (lf 6051252709085342334988) (lf 15101321433) (lf 15101321433)) (node (lf 140203773386943) (lf 122056528592928) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3522875) (lf 122057602334768) (lf 1597587)) (node (lf 11611234467) (lf 7527055302971760164908) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285601153036) (lf 1022401787338113038) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958091) (lf 1153018271159943182) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 140752388128836) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 8486484154289517969454) (lf 11879702701) (lf 11879702701)) (node (lf 16443482309) (lf 1022425977802244128) (lf 16443482309) (lf 16443482309)) (node (lf 958515) (lf 999907978860085268) (lf 958515) (lf 958515))) (node (node (lf 10268893331) (lf 119858847760391) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 1117024661063794800) (lf 16711622837) (lf 16711622837)) (node (lf 12765696388194831515674) (lf 138003609010238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956283577) (lf 7010483408616565243930) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6509830161) (lf 1008923973335646294) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 9298194958719975735382) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 7969786150348663422988) (lf 1892579) (lf 1892579)) (node (lf 17249018097) (lf 8560262115688654241824) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1171591) (lf 3260743) (lf 990893079265771576) (lf 1171591)) (node (lf 97318390292645) (lf 9297996777246626889772) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826959) (lf 1022399588717477908) (lf 1826959) (lf 1826959)) (node (lf 8389501005) (lf 1153029266276384782) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745239183) (lf 3359103) (lf 140752388325468) (lf 11745239183)) (node (lf 12550840499) (lf 918836590645182522) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 124809469263908) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 6493974572352735019030) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 138550545711111) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 9150566947541339553850) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 140754334302278) (lf 15101305051) (lf 15101305051)) (node (lf 1040507) (lf 140747823611930) (lf 1040507) (lf 1040507))) (node (node (lf 10773348921001831055364) (lf 1080983766262743130) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736550504451858438) (lf 9298239996915272777818) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394310) (lf 1153040261258608652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1106053) (lf 3391835) (lf 122058541875260) (lf 1106053)) (node (lf 26941189316623) (lf 8855473077860397006892) (lf 26941189316623) (lf 26941189316623)) (node (lf 1974497) (lf 1022405086409916438) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 7969669061156398088212) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187981) (lf 981879285827190828) (lf 1187981) (lf 1187981)) (node (lf 1098977826827436180) (lf 1117004869854494796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 124806381404208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 8117360108436166410262) (lf 2007221) (lf 2007221))) (node (node (lf 14698373275) (lf 1008908580172857402) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705583) (lf 9150548943038434689100) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 5903597691702104670220) (lf 15101321431) (lf 15101321431)) (node (lf 141304224653533) (lf 1153012774809681952) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503532199) (lf 1135030260460388448) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 1135043453861691492) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 8117243010447808053262) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162391) (lf 999920074561912868) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 1153042462026727462) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1135039056553410672) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 124803965485068) (lf 1794251) (lf 1794251)) (node (lf 892971) (lf 738668408241160206) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3359083) (lf 8560262132181328658494) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 8043699246124900122670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 124809469181978) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 8560081965106489327636) (lf 16175177961) (lf 16175177961))) (node (node (lf 151734014066692) (lf 1080959577006932014) (lf 151734014066692) (lf 151734014066692)) (node (lf 1107986675349635222) (lf 1117015864970772576) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043033) (lf 140754334187576) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228128795) (lf 1035940073541779532) (lf 4228128795) (lf 4228128795)) (node (lf 17248493745) (lf 9372062994310682837068) (lf 17248493745) (lf 17248493745)) (node (lf 15101305049) (lf 8117288045344570212364) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099197104318) (lf 7969849211738563002400) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 172037) (lf 3326269) (lf 999903582692556848) (lf 172037)) (node (lf 12550791339) (lf 837768498280611884) (lf 12550791339) (lf 12550791339)) (node (lf 14832738501) (lf 1022413881966198798) (lf 14832738501) (lf 14832738501)) (node (lf 2056395) (lf 999900281875922958) (lf 2056395) (lf 2056395))) (node (node (lf 9731940491) (lf 3449251) (lf 999920076843614278) (lf 9731940491)) (node (lf 16174686383) (lf 9298167915131978907694) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854691524) (lf 138003608764448) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 811059) (lf 140752387735572) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 123157383012448) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 1144050656874578040) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 1022425980218163268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 1153011674895384602) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1843361) (lf 1080981567239487574) (lf 1843361) (lf 1843361)) (node (lf 1613893) (lf 9298276023513268551766) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1153018271025725452) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162371) (lf 1153042461624074272) (lf 3162371) (lf 3162371)))) (node (node (node (lf 57349) (lf 3457357) (lf 1153025970560024632) (lf 57349)) (node (lf 130304007577765) (lf 8855355984270085161004) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966939791) (lf 1022408384810631188) (lf 14966939791) (lf 14966939791)) (node (lf 16175177933) (lf 999917874062229518) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 3473791) (lf 1140973581) (lf 1140973581)) (node (lf 1466531) (lf 102266661797946) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 1022413883576811558) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 139650057429118) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 9298167921729048674362) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 140752723837016) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 999907979262738458) (lf 2089211) (lf 2089211))) (node (node (lf 774711505958748292) (lf 1135026961791287386) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023060679) (lf 1035951066443448416) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 1153049057351761932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 1153022670682914852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646727) (lf 3539291) (lf 140750642249788) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 9372062976718496792620) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16175079629) (lf 1022421579084578838) (lf 16175079629) (lf 16175079629)) (node (lf 17114718439) (lf 1153006176934510612) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 94567060504620) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 1008923976355545174) (lf 12819308711) (lf 12819308711)) (node (lf 9076798001593970114710) (lf 1022435874480783408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832378011) (lf 1080966174210916410) (lf 14832378011) (lf 14832378011)) (node (lf 12819325103) (lf 8855419052257054507084) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 7010402336126691033100) (lf 17114587355) (lf 17114587355)) (node (lf 1153060609606910172) (lf 8117360113933724549152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8486285992611741450374) (lf 131950321729636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 9298240003512342544486) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 5903651735997144842254) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490079) (lf 6789194543922755797030) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 999900283486535718) (lf 548869)) (node (lf 7046766631) (lf 139646903238756) (lf 7046766631) (lf 7046766631)) (node (lf 1908937) (lf 9372081028500401651824) (lf 1908937) (lf 1908937)) (node (lf 136904835915945) (lf 999883789201260558) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1253521) (lf 3473761) (lf 122060555386940) (lf 1253521)) (node (lf 97318524477583) (lf 1008905284255219758) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 124809469149206) (lf 1728595) (lf 1728595)) (node (lf 1958063) (lf 1153009475469443092) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 16577405079) (lf 1144031965176905814) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769417) (lf 140752723509296) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 972859988790181910) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832378005) (lf 1135009369739460666) (lf 14832378005) (lf 14832378005)) (node (lf 12819325103) (lf 9298167931624653324364) (lf 12819325103) (lf 12819325103)) (node (lf 193520556802136) (lf 999880490532110348) (lf 193520556802136) (lf 193520556802136)) (node (lf 1720444884832141374) (lf 7305739403486046912544) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204359) (lf 3227961) (lf 8560118009296671146032) (lf 1204359)) (node (lf 15637881001) (lf 1144050653250650119) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688581) (lf 1022438071088152588) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958125) (lf 999890386271125518) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3408241) (lf 140752388079678) (lf 11476787339)) (node (lf 62125695688749) (lf 9371864819434403758126) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 1022407286104293408) (lf 14161584277) (lf 14161584277)) (node (lf 17248952553) (lf 1153022669609173012) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147957909) (lf 112162266718284) (lf 12147957909) (lf 12147957909)) (node (lf 171531867463720) (lf 136351522422884) (lf 171531867463720) (lf 171531867463720)) (node (lf 16711884953) (lf 127558583386172) (lf 16711884953) (lf 16711884953)) (node (lf 141303956299993) (lf 8560280124589605617686) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 4228079639) (lf 1135019265209892940) (lf 4228079639) (lf 4228079639)) (node (lf 140750240546976) (lf 8486511197877514797142) (lf 140750240546976) (lf 140750240546976)) (node (lf 15101272225) (lf 7969732107153134878732) (lf 15101272225) (lf 15101272225)) (node (lf 17249067249) (lf 999906880153747488) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1351813) (lf 3227973) (lf 999917876343930928) (lf 1351813)) (node (lf 1417261) (lf 98967590043692) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 1022435872199081998) (lf 15906480269) (lf 15906480269)) (node (lf 7584194661) (lf 1044913185855340558) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758505101) (lf 3375485) (lf 999920078051573848) (lf 13758505101)) (node (lf 16174686377) (lf 9298194936729743179822) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854576788) (lf 1022413883442593828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007267) (lf 7010456384819777716246) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 126455917895782) (lf 2214797333) (lf 2214797333)) (node (lf 16711622809) (lf 8265105217603160948794) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 140752723673156) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 1153018271965249562) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013838499) (lf 1144031962157006934) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 9298167939321234718810) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 990868890009960460) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 1153012775078117412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204817) (lf 3178841) (lf 1153040264211398712) (lf 204817)) (node (lf 8707655931444491223180) (lf 8486484153190006341676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770662473870) (lf 1022425976996937748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 1153042460416114702) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 98967590330412) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1144016572014116922) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 1022435873809694758) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 1153009475603660822) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 963872580610506759) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 8855473085556978401338) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 140752723869788) (lf 16980353229) (lf 16980353229)) (node (lf 68726792364093) (lf 1153049058291286042) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 56628003282983) (lf 123154228609120) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 9298194964217533874272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 6051207674188580175886) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293455) (lf 140748494700580) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 122056931246118) (lf 548871)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 1022399588180606988) (lf 6107521091) (lf 6107521091)) (node (lf 1117024664621465768) (lf 720654009731645454) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1646745) (lf 3391845) (lf 17181687868) (lf 1646745)) (node (lf 105015105904807) (lf 1116991675312308270) (lf 105015105904807) (lf 105015105904807)) (node (lf 1794259) (lf 140754333909014) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992432) (lf 8560027921910960783380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 98967724531758) (lf 12013723795) (lf 12013723795)) (node (lf 12819161239) (lf 1080983769416859738) (lf 12819161239) (lf 12819161239)) (node (lf 15101272279) (lf 1022424879901212728) (lf 15101272279) (lf 15101272279)) (node (lf 2089207) (lf 7969849206241004863510) (lf 2089207) (lf 2089207))) (node (node (lf 990879889287708812) (lf 981896877879017548) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819308721) (lf 1117004865827799116) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401323098144) (lf 999881590043754508) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 141304358953151) (lf 855771894291857440) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335435) (lf 3359035) (lf 891809487940714544) (lf 1335435)) (node (lf 3959791659) (lf 1144052852273938439) (lf 3959791659) (lf 3959791659)) (node (lf 59929625468941) (lf 140754333827084) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941675) (lf 7969786151448175050766) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 1153040265016705092) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 9371909855430677545006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449541) (lf 124805307662368) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014896) (lf 999903580813508628) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838675991) (lf 117659824857174) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058262794264) (lf 1117019163505655910) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388745191374874) (lf 1022425979815510078) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775325369) (lf 1153049058022850582) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1288063580033433614) (lf 981902375437156438) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1597507) (lf 1035945568885309526) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1153012773467504652) (lf 1859683) (lf 1859683)) (node (lf 141304224686305) (lf 8560181050895361425440) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 188423) (lf 3162439) (lf 140752387964976) (lf 188423)) (node (lf 26941055082509) (lf 1135006073687605292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827015) (lf 1044959917650018318) (lf 1827015) (lf 1827015)) (node (lf 8389501029) (lf 999903580410855438) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154255887) (lf 3473789) (lf 140752388292696) (lf 3154255887)) (node (lf 3959840803) (lf 9298276001523035996206) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788998) (lf 1022425978070679588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023651) (lf 1153006177068728342) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 136351522545784) (lf 5972959257) (lf 5972959257)) (node (lf 33539064487963) (lf 9371909862027747311674) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057741) (lf 138003609075782) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445854496202495295672) (lf 855768595756974106) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351717) (lf 119855827943514) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 8855473103149164445786) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805324288199) (lf 1153025967607234572) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260681) (lf 7969786163542802956324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3293529) (lf 1153049060304551992) (lf 598041)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 140752723279892) (lf 1679505) (lf 1679505)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187983) (lf 918828891043889196) (lf 1187983) (lf 1187983)) (node (lf 1098979476296319140) (lf 112162266447948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068439) (lf 140752723427366) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114357) (lf 1153012774138593302) (lf 16712114357) (lf 16712114357))) (node (node (lf 14698111123) (lf 981886982408585274) (lf 14698111123) (lf 14698111123)) (node (lf 173731159187500) (lf 9372062984415078187066) (lf 173731159187500) (lf 173731159187500)) (node (lf 123710025195735) (lf 17181925598) (lf 123710025195735) (lf 123710025195735)) (node (lf 14020088513050138345532) (lf 747685503100567584) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144907794660253702) (lf 1080987064797626464) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1080990361923141732) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 7010438366023221690382) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 999907979933827108) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 999907980068044838) (lf 286739)) (node (lf 11879653543) (lf 1135033558995271782) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1022408384273760268) (lf 14698520779) (lf 14698520779)) (node (lf 1117024664621220008) (lf 999887087736193038) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1006739467) (lf 3424615) (lf 8560181067388035842110) (lf 1006739467)) (node (lf 131404458745999) (lf 8855274920576303972398) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 1022425977399590938) (lf 14430134467) (lf 14430134467)) (node (lf 16175194345) (lf 792714902304587796) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 981880385338818606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 123157382725728) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 138003608961080) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 1153025968278323222) (lf 2039929) (lf 2039929))) (node (node (lf 120957017686156) (lf 112159112331340) (lf 120957017686156) (lf 120957017686156)) (node (lf 17248542897) (lf 9371981929517390020684) (lf 17248542897) (lf 17248542897)) (node (lf 141302345490649) (lf 6493974566855176880140) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099734106334) (lf 1044923081459990560) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3178813) (lf 1044931877553012784) (lf 1597603)) (node (lf 12550774955) (lf 8043564137036567134252) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601103884) (lf 1022405085873045518) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958059) (lf 828740400788733966) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 1153049061109858372) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 9150566940944269787182) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832672917) (lf 1022435873407041568) (lf 14832672917) (lf 14832672917)) (node (lf 974931) (lf 1153040261795479572) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 119858848129114) (lf 14429659287) (lf 14429659287)) (node (lf 1515689) (lf 1135039059573309552) (lf 1515689) (lf 1515689)) (node (lf 122610379350171) (lf 1044959920871243838) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641238745) (lf 7969714100451206758426) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1297089471455625232) (lf 117656670470230) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 9371981935014948159574) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 8117360102938608271372) (lf 1859779) (lf 1859779)) (node (lf 17249018081) (lf 1153040262600785952) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1237127) (lf 3293511) (lf 122058139205688) (lf 1237127)) (node (lf 97318390292621) (lf 8043699245025388494892) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958031) (lf 1022401787740766228) (lf 1958031) (lf 1958031)) (node (lf 8389500973) (lf 8117459183229922230286) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 3383707) (lf 1153049062720471132) (lf 11745222795)) (node (lf 12148170915) (lf 963872586918969402) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1044959919126413348) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 6789122477532624715798) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 138550545801340) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 9298140900131284402234) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 1022438076188426328) (lf 14832853197) (lf 14832853197)) (node (lf 1007707) (lf 7969849208440028119066) (lf 1007707) (lf 1007707))) (node (node (lf 99517413499043) (lf 1080983766396960858) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497987) (lf 9298276025712291807322) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 999920072951300108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3440987) (lf 1044939574134423612) (lf 1187975)) (node (lf 34637904994319) (lf 9150620983040286703660) (lf 34637904994319) (lf 34637904994319)) (node (lf 1974417) (lf 1022407285433204758) (lf 1974417) (lf 1974417)) (node (lf 17114734831) (lf 999881590580625428) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 1008900883457245228) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296204436) (lf 1135019268364009548) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 138000520937520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 999895884366217238) (lf 2023543) (lf 2023543))) (node (node (lf 981886983751221386) (lf 102263507681338) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341883) (lf 9298122895628379537484) (lf 8523341883) (lf 8523341883)) (node (lf 17114603743) (lf 6051171644292049518604) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 792721499374354464) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745419427) (lf 1144037459715145824) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 1144050653250650212) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 999881590177972238) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211543) (lf 1153042461892509732) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 140752387883046) (lf 1138821)) (node (lf 12416524453) (lf 1144046255808168048) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 1022421578413490188) (lf 1663115) (lf 1663115)) (node (lf 909387) (lf 7010501416418004992014) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3391851) (lf 1153040264614051902) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 8265060175009817395246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836819) (lf 138003608715290) (lf 14832836819) (lf 14832836819)) (node (lf 132507057856689) (lf 1153018271562596372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 151734215417860) (lf 1080959577141149742) (lf 151734215417860) (lf 151734215417860)) (node (lf 1107989974287171734) (lf 1135030263480287328) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272265) (lf 124807723647036) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466033208) (lf 8117540252421261557782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214780943) (lf 1080976069681348684) (lf 2214780943) (lf 2214780943)) (node (lf 17248493729) (lf 9372081008709192351820) (lf 17248493729) (lf 17248493729)) (node (lf 123709890961569) (lf 999887087601975308) (lf 123709890961569) (lf 123709890961569)) (node (lf 9408965512754617893054) (lf 8117423164328507850784) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 303109) (lf 3350935) (lf 1153025970023153712) (lf 303109)) (node (lf 11745452171) (lf 918833291573428268) (lf 11745452171) (lf 11745452171)) (node (lf 15906480325) (lf 1022418280012775438) (lf 15906480325) (lf 15906480325)) (node (lf 2056363) (lf 1153022669206519822) (lf 2056363) (lf 2056363))) (node (node (lf 11610988683) (lf 3473785) (lf 1153042464174211142) (lf 11610988683)) (node (lf 11879686313) (lf 1116988373153382446) (lf 11879686313) (lf 11879686313)) (node (lf 990910679371776148) (lf 1044959918857977888) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 679987) (lf 1153049057888632852) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 12080414725) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 1144052855897833596) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1022435875822960708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 999890387076431898) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1335331) (lf 1080981567373705302) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 9372062999808240975958) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280612) (lf 999900281741705228) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 1044957170078908448) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3359063) (lf 1153029269094957112) (lf 139271)) (node (lf 130304007577741) (lf 9150503889449974857772) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845511) (lf 1022413882368851988) (lf 16040845511) (lf 16040845511)) (node (lf 16175177901) (lf 8560262105793049591822) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 3506559) (lf 2214731791) (lf 2214731791)) (node (lf 1466515) (lf 1035930180957028410) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1022418281623388198) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 918836587491065914) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 1080966172667314234) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 140754334449752) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 1153040262198132762) (lf 2056411) (lf 2056411))) (node (node (lf 810740302977712260) (lf 1135026961925505114) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430036163) (lf 1080987063388242016) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 999880490666328078) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 855774093315112996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3342685) (lf 140750776483900) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 9372080991117006307372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174915729) (lf 1022424877619511318) (lf 16174915729) (lf 16174915729)) (node (lf 1958119) (lf 6789122476433113088020) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 117659824586838) (lf 12819308695) (lf 12819308695)) (node (lf 1777753) (lf 1022438073504071728) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 8117396137233185439766) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 1116994971095728186) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 9150566957436944203852) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 999877191997177868) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703836) (lf 999895885037305888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1384489) (lf 136348368306276) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 9372026979807314968678) (lf 1646789) (lf 1646789)) (node (lf 136905372803303) (lf 6789095451536813932558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211553) (lf 792724797909237798) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8560118003799113007142) (lf 90119)) (node (lf 3288670245) (lf 139646433263623) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 9372081032898448162936) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 1153006176531857422) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384593) (lf 3490145) (lf 1044956066809086012) (lf 1384593)) (node (lf 131403519221927) (lf 98967724261422) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 138003608682518) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 6789140490831622602772) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1135001673158066220) (lf 12013707411) (lf 12013707411)) (node (lf 12819259559) (lf 1008926175378800730) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769369) (lf 140754334122032) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 990874387568099350) (lf 2040055) (lf 2040055))) (node (node (lf 14832377997) (lf 1144016568389681159) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 9371954907919625748556) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401323098144) (lf 1153002877862707212) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1720444884832075838) (lf 7969822190140798730272) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335431) (lf 3277113) (lf 1153022671488221232) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1144050653854679160) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 124809469067276) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 1153012773601722382) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3441009) (lf 1153049060707205182) (lf 13624270987)) (node (lf 62125695688745) (lf 8265105211006091182126) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836805) (lf 1022408385615937568) (lf 14832836805) (lf 14832836805)) (node (lf 141303419314353) (lf 990873288056471572) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253525) (lf 112162266251271) (lf 1253525) (lf 1253525)) (node (lf 171531867463704) (lf 138550545711204) (lf 171531867463704) (lf 171531867463704)) (node (lf 9150593986187843141784) (lf 17181728828) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956299961) (lf 1153042460952985622) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 4228079631) (lf 1135019265344110668) (lf 4228079631) (lf 4228079631)) (node (lf 140750240481440) (lf 8855446079352376918102) (lf 140750240481440) (lf 140750240481440)) (node (lf 141302345441441) (lf 999889286625263628) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 1153029267484344352) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1613957) (lf 3260741) (lf 1153040263674527792) (lf 1613957)) (node (lf 26941055131661) (lf 1035926881885274156) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1022438071222370318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 140747018305550) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758734477) (lf 3391869) (lf 8560280160873489334360) (lf 13758734477)) (node (lf 16174686353) (lf 9371981913024715604014) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1022418281489170468) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 7969687076654419230742) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 131953476018288) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 8855401027962940342330) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 1022435875957178438) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812229816) (lf 828746997858500634) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11476983971) (lf 1008926172224684122) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 9371954915616207143002) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 122055186415628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 6789194542823244169252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335889) (lf 3211609) (lf 999920075904090168) (lf 335889)) (node (lf 1062946280693907596) (lf 8855419034664868462636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1679561) (lf 124809469132820) (lf 1679561) (lf 1679561)) (node (lf 7584211047) (lf 1044957168870948878) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 963882482523619404) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022438072832983078) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 7010501420816051503126) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 963872583899070522) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9298239979323086733370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810637) (lf 140754334482524) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 7010501426313609642016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10846892702916925472774) (lf 123154362826848) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 6493929531958414721038) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 999903581887250468) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 140748628918310) (lf 155659)) (node (lf 7046832169) (lf 1117019160351539302) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 1022401787203895308) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110232232) (lf 7010483402019495477262) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1646761) (lf 3424613) (lf 140753058463804) (lf 1646761)) (node (lf 105015105904783) (lf 1135006073821823022) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 1022405086678351898) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 1153011674492731412) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161207443) (lf 918829990421299246) (lf 14161207443) (lf 14161207443)) (node (lf 16577454247) (lf 1117012566435889242) (lf 16577454247) (lf 16577454247)) (node (lf 14564384969) (lf 1022425979412856888) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 8117423158830949711894) (lf 16577781975) (lf 16577781975))) (node (node (lf 120957017735316) (lf 981896878013235276) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819308705) (lf 1144026463994675276) (lf 12819308705) (lf 12819308705)) (node (lf 15101321437) (lf 1153003977374351372) (lf 15101321437) (lf 15101321437)) (node (lf 141304358756543) (lf 972865486348320800) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3391803) (lf 972874282441343024) (lf 1597579)) (node (lf 3959808043) (lf 1144052852877934716) (lf 3959808043) (lf 3959808043)) (node (lf 12249052438445024641036) (lf 1022398488803180558) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1958115) (lf 8117360104038119899150) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3391859) (lf 999920076709396548) (lf 1155085)) (node (lf 11216124826914795094032) (lf 8265123225404600696878) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564237461) (lf 1022421579755667488) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 1153025968144105492) (lf 974965) (lf 974965))) (node (node (lf 5838659603) (lf 117659824873558) (lf 5838659603) (lf 5838659603)) (node (lf 1515701) (lf 1135033562015170662) (lf 1515701) (lf 1515701)) (node (lf 12765696388745191309338) (lf 1022435875420307518) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956283625) (lf 6789122479731647971354) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1318945) (lf 981902375571374166) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1144031961552814166) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 792710504258076684) (lf 827491) (lf 827491)) (node (lf 17249050865) (lf 1153030366995988512) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 319495) (lf 3211591) (lf 1153049059767681072) (lf 319495)) (node (lf 33538393350157) (lf 1144013272942362668) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630351) (lf 140752723230734) (lf 1630351) (lf 1630351)) (node (lf 7315693645) (lf 1153025967741452302) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 1153049062452035672) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 9372062977818008420398) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788950) (lf 1022435873675477028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023635) (lf 6051252714582900473878) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 138550545711109) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 8265123232001670463546) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567320846287716428) (lf 1044959921408114758) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2056315) (lf 122056125939738) (lf 2056315) (lf 2056315))) (node (node (lf 10773096719422698307588) (lf 1035947769988956250) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736542807803314182) (lf 9298194960918998990938) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 999906878811570188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293449) (lf 8117360116132747804708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3342681) (lf 972881979022753852) (lf 598057)) (node (lf 26941189349391) (lf 9298167914032467279916) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843401) (lf 140754333892628) (lf 1843401) (lf 1843401)) (node (lf 7449927727) (lf 6789077440436839301140) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 963864887183458348) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319124) (lf 1035940076561678412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 140754334040102) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 792716001816215574) (lf 2072821) (lf 2072821))) (node (node (lf 12550627467) (lf 1008908580038639674) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 9372080998813587701818) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 140753059471464) (lf 15101321435) (lf 15101321435)) (node (lf 114852565098911132447113276) (lf 7969741125347505913888) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11342766243) (lf 1080987064931844192) (lf 11342766243) (lf 11342766243)) (node (lf 5973286981) (lf 1135033558256894052) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 7305586271203111387150) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 999917875538624548) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 1153040263003439142) (lf 548883)) (node (lf 12416524455) (lf 1144040758250029158) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022413881831981068) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 8560009904213916385294) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3457383) (lf 8117540274411494113342) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 9150422825756193669166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1022435873004388378) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 7969786154746709934100) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 95666437914670) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 1035951071677956192) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136904298930391) (lf 1044959920468590648) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 999906879482658838) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813719) (lf 112159246549068) (lf 2214813719) (lf 2214813719)) (node (lf 17248542881) (lf 9298239989218691383372) (lf 17248542881) (lf 17248542881)) (node (lf 123710025179297) (lf 720652910220017676) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881521099734106302) (lf 140748226265120) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 140749300006960) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 8855220876281263800364) (lf 11611234443) (lf 11611234443)) (node (lf 13758980293) (lf 1022407284896333838) (lf 13758980293) (lf 13758980293)) (node (lf 1859787) (lf 7010591488410552565774) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 999917877820325958) (lf 9887797121270128132100)) (node (lf 11879702697) (lf 9298140893534214635566) (lf 11879702697) (lf 11879702697)) (node (lf 16443482261) (lf 1022438072430329888) (lf 16443482261) (lf 16443482261)) (node (lf 974899) (lf 999920073488171028) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 123157382692869) (lf 14429642899) (lf 14429642899)) (node (lf 1515673) (lf 1144046258828066928) (lf 1515673) (lf 1515673)) (node (lf 122610245066907) (lf 140752723623998) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238713) (lf 999887088541499418) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319065) (lf 1035945570965700694) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 9298239994716249522262) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 999895883695128588) (lf 1859747) (lf 1859747)) (node (lf 17248952545) (lf 999920074293477408) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1368199) (lf 3342663) (lf 140749836877880) (lf 1368199)) (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966939847) (lf 1022405086275698708) (lf 14966939847) (lf 14966939847)) (node (lf 7315497005) (lf 1153030365788028942) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 3408255) (lf 140753059430504) (lf 783705509597364358)) (node (lf 12148170899) (lf 981886985428484154) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 140752723410980) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 720658407778156566) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 139650057412734) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 9371927876426256826426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 138003609223256) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 999903581216161818) (lf 1007675) (lf 1007675))) (node (node (lf 99517413531813) (lf 1117012563281772634) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430052551) (lf 9372063002007264231514) (lf 14430052551) (lf 14430052551)) (node (lf 8781695141208057757862) (lf 1153042460281896972) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244301) (lf 828752495416639524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3473755) (lf 140750239547452) (lf 1253511)) (node (lf 34637770711055) (lf 9298194935630231552044) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101173961) (lf 1022408384944848918) (lf 15101173961) (lf 15101173961)) (node (lf 1974511) (lf 1153003977911222292) (lf 1974511) (lf 1974511))) (node (node (lf 1319057) (lf 1008900883591462956) (lf 1319057) (lf 1319057)) (node (lf 12819308723) (lf 1144026467618766924) (lf 12819308723) (lf 12819308723)) (node (lf 9076770979996205891734) (lf 1022421580829409328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 1153018271696814102) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797013) (lf 102263641899066) (lf 10805797013) (lf 10805797013)) (node (lf 8523341871) (lf 9371909871923351961676) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 6493893502061884063756) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609606975724) (lf 7010555469509138186272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15503515811) (lf 126452763508836) (lf 15503515811) (lf 15503515811)) (node (lf 1646791) (lf 1144052852273938532) (lf 1646791) (lf 1646791)) (node (lf 66528037642313) (lf 8559964868217642598414) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227927) (lf 140752387866660) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1153049059096592422) (lf 1204357)) (node (lf 15637749925) (lf 1135043454465704056) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022424876948422668) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 999889286759481358) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3457387) (lf 999920076306743358) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 918829988206706734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 1044959918455324698) (lf 14564352197) (lf 14564352197)) (node (lf 17248952557) (lf 7969822183543728963604) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147925139) (lf 1135002772669693998) (lf 12147925139) (lf 12147925139)) (node (lf 1107989973884518550) (lf 1144037462735044704) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711950553) (lf 124809065988156) (lf 16711950553) (lf 16711950553)) (node (lf 113643491687329514818043960) (lf 8560262110191096102934) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128791) (lf 1080976069815566412) (lf 4228128791) (lf 4228128791)) (node (lf 17248428193) (lf 9298140915524447191126) (lf 17248428193) (lf 17248428193)) (node (lf 17248821469) (lf 1153009474932572172) (lf 17248821469) (lf 17248821469)) (node (lf 17249067261) (lf 999903581618815008) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 565253) (lf 3547567) (lf 999906881227489328) (lf 565253)) (node (lf 12550758563) (lf 963869287847215148) (lf 12550758563) (lf 12550758563)) (node (lf 13758931085) (lf 124804099702798) (lf 13758931085) (lf 13758931085)) (node (lf 1663147) (lf 855761998687207438) (lf 1663147) (lf 1663147))) (node (node (lf 13758472331) (lf 3506553) (lf 1044957172629045318) (lf 13758472331)) (node (lf 132503030833321) (lf 1135002771931299886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269854691476) (lf 140752723378208) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 111830139851395718072385586) (lf 5903651740395191353366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 12080685156) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 9298077849736501100602) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 1022438074846249028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956054201) (lf 1153012774407028762) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2617548835) (lf 1117010364258517078) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 9372081014206750490710) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 1153022669072302092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326211) (lf 140752387833888) (lf 3326211) (lf 3326211)))) (node (node (node (lf 204807) (lf 3408215) (lf 999907981276004408) (lf 204807)) (node (lf 130303739076749) (lf 9298077842039919706156) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 1022418280415428628) (lf 14966907023) (lf 14966907023)) (node (lf 16980484301) (lf 1153040261392826382) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 1080966177230815290) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1022421580158320678) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 8117288050842128351254) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 918836587625283642) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078634) (lf 1116994970223149114) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980386013) (lf 138003609256028) (lf 16980386013) (lf 16980386013)) (node (lf 2056379) (lf 999920073890824218) (lf 2056379) (lf 2056379))) (node (node (lf 810742502000967812) (lf 1144034160575987717) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777987) (lf 1135030259721994336) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 1153002877996924942) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162383) (lf 972867685371576356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3318163) (lf 990910671452045372) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 837768498414829614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16175079625) (lf 1022425977131155478) (lf 16175079625) (lf 16175079625)) (node (lf 16040911023) (lf 7969714097152671875092) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1080958477495304236) (lf 1812111379) (lf 1812111379)) (node (lf 16577454265) (lf 1080981570393604182) (lf 16577454265) (lf 16577454265)) (node (lf 53332287348809) (lf 124809469362224) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 999900282412793878) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832328853) (lf 1116994971229945914) (lf 14832328853) (lf 14832328853)) (node (lf 1564847) (lf 9298140910026889052236) (lf 1564847) (lf 1564847)) (node (lf 1144037465621479638) (lf 1152999579327774732) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089087) (lf 1153018272367902752) (lf 2089087) (lf 2089087))) (node (node (lf 2751782949) (lf 138547391594596) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 9298276032309361573990) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 693632411967373326) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244321) (lf 999895885439959078) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p34924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234a8bac6fd03e62cb28b9c2d922d5225645d8894a2e308bc13c516f84560a9413c516d8c6a18c41af50efa1de188a3c4c78922b209e28b5c6350c6245a61bc835ea2cf031c13451658dce2c928b1c68116751e063a98780a2c3157c8afc6ef0ee94576438915b91aa231240bc8ab102d456640b88ab11b5455e383915586721d228a9c32b00e2209c8a8c8a10f99172e16e86df021e0c62143c0570b960a1c0fd42f5808a084c0e081dc85d70bac36482f48213230c3fe41078212041c36f406380ce018c04b80b0a29f0b4c1af514d8e2604e28a5c2d10631436e38890daa2931b4436e84f089a7134c26c86dea28f010c0ad80908ba316cc2e88640a28b07040ed51438de60bba8a0c369220544fe10a821304c50a36146835b038e090a89ec75f046a190289dc67d0822190289cc057042e024289bc20d0645000600880010412073a89ac4150c8144ae10380110002092c0e7912b055913a6461881889c713a427186dea2671a94241513180b20fec048512f880a1cf43528612a25b0e3c1cc839d207944ae40c880591862012894c38f073240a2426c8c11099449e3ad8701224544963a8882d10621f143e188c510f214b429786b10c321dba891c68307061e5a1a1c343068a0242890c405012143d624685510eba15bc87a511f8d0a119288ec8d5105907be16d833503de0c5a88dcb650b0944663e088d6a1bb43742a150f98ebe43e288bc66104cd440620d853ea1ff0d841b186c90c5a1df25fec7130dbd2fee2468bf98eba10542a04bed8252063a378c34105dd0d361a68bf90de22ff25e6c5690ef11bc63788bfb141b15a45064bb182d20d5a5b2d0e71101283637487590f561de2378c7530de22d945d887c5118a28343738bec941b44045068a0b0a8a15242a68bcd1722105487f86eb06d229cc5958663018e0d040948447032a0bd41e381b9222b06dc0eb8090a21f1d74249857721eb106c29d4bb186ea1d4c41688d30f0a1e1c35b86ff0c3e2ec41ab816702d22f34874c75d092615dc20d85428de31d4c378911521d223143e288d30f0e19c41c28ac2a1d3445c3a990e921ea059c88c86af0d621e1446b81730f822f34439852ca1d31d7c1b2863f046a29cc87485450a92443c5e651198ea6059c87a87670c2e18643c388d702e61f045e688730a5d44563a99107047608d45618a730ce21e1c46987c5118a445488bc2d3165544563af836121ea43a2885c2d906bd43d62a490f48de31d7c37850ffa1fe1da2881c75322061f14462910b105e1f0446b87850f0e1abc30b8768a2170d44359910aa227235c888c8c9105d440e3a9882d11a60d44879c6b70f090d361a686e517d9438e3ac85690ef91bc61b7837715860b6411d835e869b0d345b2910317f61d6459582d30de2438c316835f06ca43cc87a50e3a2062fec3ac85810efa1ddc871855d179943d60b98bcc869b2ff437b875306ea1e1446b87c1105e440c5fd8759069a44440b38353045a29cc59586610de21df42a290f4a2232ff437b875306ea1e1446b87c1105e440c5fd91111e9a0d4c117837f158544463ac8169179a1574888877d0c56443e2468540869b2ff437b875306ea1e1446b87c1115e440c5fd8759221e059c1a68169179a1574888877d0c5615045f684850b5e1afa888c7590d8e106c2a0510f97fa1bdc3a983750f0a235c3e0882f22062fec88890f5221e2caa87ac8d70f8221cc2b5855d172243d45e6510f8de21d645fe87530efa1984539822d221e0d5a888cbfd0dee1d4c1ba878511ae1f04417910317f61d642a286ef0efa1984539822d06ae2cac887c2cb02520cbc177510397fa1bdc3a986e3220615142a4854d179a2e443ae8415091a15040b3817316ca0dd43c288d311ae1f143e08881118a20bc885836914e62cac06386f3025212fc0ca84fd221b06bc2c5510b86a6186c3b4510397fa1bdc3a99103118a1f1446987810f0a19c41b7837515862d94884c23b220f0b64882c75f06bd440e3718bfd0ea644063b390ff8c9a2fb287ec75310e221cc3e287c1118a235c3b386170f0143e611a8362a1e72ff43a9836f0dee1e1446b87c1105e21cc8798b9121fa43e456190f706f22d9287bc169045e43dc29650fd8a8a15245fd875921f71bbc32f877ca1f32ff437b875306de1e1446b87c110e620bc1bd8b6502d214bc296862121ef1af41ab50f397fa1bdc3a9836f0f0a235c3e088730a8e1024297816916ca0dec5fe87530dee0dbc3c288d70f8221cc204852f02d22d943af8167158643cc539823505b20d92871cbe305b20de487150f5881214ba879c7530f0a235c3e088730812195c87986b90a55438e3af90e306bd43ce3a9867104561e0c878c62311ae43be464889ca1db1b8c3298768a1d71d540b48352a1cf235446950e38c5a1d7c87185450a9243945fd50e38ebe0d840b3823514e618d43aa90e317f6195487488c50f8a21c429790e70a5943a632a87670dc21b8c5958bf9068204a417750e78c3a1d5424386b10d6a2ec43b388c50f8a234c3c08bfd0e1615f43ce50e38ebe0d840b3862d0eaa438c297840917221594872c6ef0ef9438e11d8ac310e61f0446b90e30f3e2ff2871c6710f021bdc3d58bf8a1c3150436e8364a1bf150486ec499093600da86dc5b30cfe07e42ed50d98e1a1e72306c5570a75182e305808f0c19) (ReplayFast.packedGroup 6 0x19645798a4b16720da4116854b23d6231446a882d06ea43aa3b8c887167619a427c8ae10ea61dc41ba87868ee3221c59d84f915c21d4c32188d311aa23143b88af30cc6197c8c68a4b06d22ce23b8c8db1156227c4438b3b0cd2109458784f915c21d4c321840922fe2ce43308b25149616bc1168622884b221c59d84f915c21d4c321862b0c5210948f886590cbe19843b98771164a2ccc5798a4b0cd208b4246854102ce47d446a888121ea46dc58d88d70b0a23241ba84fd105e0d5c25d83530d660eec42c51f591a646de27c8ae10ea61e043c3917906e62cb48db8a8c90b316bc44588590b7e094421a51f1884a221c59d84f915c218ac3148b3923d647d4525865d16661ee433491f11602124c2b685530a7547e61f185d2a3eb221c59d84f915c210948f588c511aa0da411691f506ea47de469882d0ea61e0c35b834ea3eb234c4438b3b0cda2cb43388a8d236e13e4570875306ea1e128f8c8c511aa234c4438b3b23df1bfc3c04425891a18ac2a286290a7615bc58d84251666196c32c8af30a9a2ce2212c6290a8a18ac2a08167110e2cec27c8ae10ea6190c34386690f72197c3308b2515e6292c2d7822d06ea1e1c46988db11ae235445588c91116228c44f882f0d1e188c1a98357084a092c35985be910f221c587857b110e2c3c3158629091a156429d51eda23a2312885c68d05460a62443c88715c2442c3cf8b3923d6231446a8871105a1d5c8f68a4b06d208b48f791f10afa2c040b491f3890e14b28f8c6290c4a43628f7c36f21d547b64438ae122161e7c59c91eb118a2354438866315e610248f351eb8eae190c8b28766a3d3121c29551e78eae47960b4852ea2171e9c58d85490a8e2ce432f8af2910f18b4443878f0c52442a8f1c4f9167646ce3cf91b2a3c322042c451df9192220a8eec173238546de37f91b5160146662a6854b163615bc58751798dfa19b43c051698c6e1b642a051638836190287fd07321fd22be36482df09760f1401b489d8d0a190227cc4f9151a08ec3af910b09f245e23e0c6590f5e1dda27ccdcb09f219c43a9875f115e2ce48b187c1113a15a48cc90e4a2c70ddc338875323c122be4578dcb02ce0ddc338875320e61e1a457cdcb06ee19c43a991630ebe47748ef8b39236e2c6c59285af0dce1e1c46b85730f822c0445786ff090e1afc1659168a3bf477c1bb86710ea6466444e87c123c3235c3c351df8a8a1d7c8ef90e51671477e6e591b7237f46fc58d51dd8a8a372c8b1894d129618b431f823f0482477459c91b70a962c6c57991ad02d600dc1e2844702fa164c25e51dd8c5a15143af90e4a3b7100404851998c86197c3308af314962c94204822b0b5e188a870c415091a15542a050df8ebe437c1b290e105be0b848cc51d9a2a201c286fc75f0c7e08fc12090dea3af1ffc412c8b31049458e1bc888722c521b6436882990fe20a28eac487099d474e28685aaa3a31c343ca51cf8b9e18428e6c6690f890d7e368835ea39719a43c051c9913e188a8e3c6750f29471632e9197883646aa884c679053144063af86dd05be0b848cb8542910f4424587817322122c3c443855122122c3c3af9100a37b1f04463517d8eaa1024329917ca213221c8de8af30f622ce42a5856106f2442484f51c38ebe08ec1bd8362a38308ec32047c58eaa41cc3e290fea37f152c2348af2a37b11a444351a98dfe121c2668781235221828ddc6c90dba12fa8c8c663232146e611a9191818e099a3e2c8710f021f1435788c50ecd45ae46a8870a1ff1d54297852d0c3a464287dc7530f0d221e443875f21f62c3c2ae81730a7a14fc363862b0ef943ee443916b0eaa43ec579840923660de48dc852f02ce15a487f51b9910e21cc3e088d70f5e2ccc884879f167619a43c351b587c6436a8d9c75f179b1bbc5e650fb8ebe221c2b590faa2d7221c58d875f0a8a45ac0b98b0f0a8e43ec579516b8a8a221c58d875f22d60d9436486dd0efa14f432f8b0f0a8e2bca8b5c5450c5a439287fc75f21fd458e88490a4910f221c88483792149372e1bc8dcaa2130dbc884488786f2221c6e5c75f05b20d82443cb3902ce2c6c8db8173161e41cc44387511b9619943c39162a0e71d4446988d70f8a1f0446288732365372e4438b1b167246dc8da909f0302372c839875f12960b6486c835f0f7208d411f8a4b049e094481d8fe7058a0762443cb1b167246dc8da91088f871f0c44351098ebe4424546837716760b648b590d8a36f152427c51b586de059c59c875106fa2cec1bd8a8d0ce21e1c46988d70f8a1f04462887302e62c3c8d9c52f0a5a18643588766a3631bbc25f51af86420a8c1d0519f8caa467c3c051ad891e124401b44f982e62c3a279c4f90d9e13ca8d5c6770c8146a645d88d8a34f107420c8036a34b1d4c3b3917723471d4c37e866d0f0517262d885c8a34316cc33e83e30e1e176a8cfd1770ed946762d985b703f521e63e18878a337232443951998842465e20f8036a32b105c2098036a233446443951938bbe171a44ac89511b1464635a8780a31f16d42db8036a31b197c59c918ba3162c9242dc8ab10b5462e3738768a3131a348c3c8c7119222928c2d0e71145460e46a88a2a303198c89e517f88121d4c8bec8d70f8221cc46987c5118a152c3b386b10a5545ee3a98782a2f30dec5465177a2b6)) (q (ReplayFast.packedGroup 6 0x1e8c893524590520caa921c24f049636a23ddc7bb003549063758744a47f035c05280a7814e190279fcf3f1ee606647134f659cd606647b2523d8dbe045491c523b8c72090411f86df092f125424b8036a47318e431b80ad231d48de0ca818f013a032291ac66d0b8d48ce36286cd0e8523ee2d981f911f548c63aa875317b147e638286770b6617f48fc44f380b213ca917c5b70c720774132522d8b5e16c45f751938dd6464a868c6fd0dfe2eca857d0d11fe616e48575225826a4892915c7050dd614443a352298ce219b45625203891613023a6c6eb24051d2e3a586c10e99489e1fc83ff0771489628d84f2a4471bac24686dea4431c1c90a831f062e131409a833b0121487e03c802703b9485602a8057063d484e375918a8043008415d920786720dfc1d14345a1ce222a010c043008a481c1a292090042487c90a9213121a24fc49089570c9a1b9c90ec22f23bf0dcc90e48c7a3be231a90ad2090042485490fc041008a483c8db8920a42b0dbc01092150caa243449f892104561b9c1c08957243b19c48adc75122b5486e0a39152a423010c0239210a42b0104022920f11c1008603980810042485290cc6e70c9a1da63a88768a42f16cc47d52158e0e0b644ae81fb0bfa1bac31e52138e0219d2908c51f09791dae3a8876a91f717f438188faa3ef0a8c13c515b8ed2456c8fb520580860114902520f858609aa906c043008a481a905c041008a0ad41188264a413010c0228951240f0d0417551ff83fe33aa4edd1ff00e1260603891ff0171257619c8379062d19d633a8796922319dc35648fb8ce6175244fc5450b0921c6246855909851d3e43888d511021612361c67905761ab231ec3390e0e1d12311c2d9062d0d164888041008a23ec1a2863d0d52099423586a90bfa16bc3ae875b0e9e1d7c4ae864f0d86276c515898114262414204822d0cda188c44f88ab10ee11cc20489f11353151c8f349098a2213c2361c043008e1d743ad874f0daa1b0c37384c30982151428889a9121223c447e88ef08121bf487e91e89353010402289a8912322ac44849a99a0e33641268c2c92bb26a44cc895d134a23ac4c686fd0cda0da48cf84731321467e2a4919ea40b0ce417852038a3e1302900c66d0b891f2e45987cb00e147d644788bb119546660aa809085070a0c0fd47f391821fca488c8fb233211d448848e586d22392488c6cb0d8647d43a386a90c620d0a3e6c7cd00e118c66ae8d070daa1b2c31e863100aa014c02b8059191a3144677829b1aa613dc13984c912212e1e43387e991861fa23eac54b170d13a63ea84e9056147fe8f287c890d321a445991fd8ffe06d28fac4750e82182429291f5012147ee2a58549132547d602b80550d961b5c18d410982121f528f8c481012147ae45988688fbf23043ef51e591861f528e8c16101ea02428dbc36911c123ee36186cb06721d121a2d1990c6223ec1a282210c121ab28ccc6cb0d86181c8c5c4030e850d1647d83450c7a1d7c694834123322b6a4bac0f7012123ee1a286cb0d861d1430486071a5223ec3af897712ea462c8e8809091f71b5c31e86c323320bbc02188fb1402479247dc369008646dc47d91e5812243ac8e8c1b9075546de31e82c30756060c133519992822c9c49f8369012243ac52280c304cd0d1636b86cb0ebe1b0c69483450e8e05840ae82ef164e2b6c1d58369058629128c9c5250e8d27364e689cb012146364f289e70121462e4bb897521d5460e03881d1100a1f223e6c7cd023222843f6515180e2454443548079166201a8baca05141202428b0c0ed0121457e0b18090a1d70b1c162809091a708b41b48352913719e414e48978eb215a4872485986a6216429944c5863e0c5c0858155027112f625e86c70989221e1db83b10975218617082df23292166419883f10f515c63ae855722bd13e63ac9160884b15c457084f91676109431686290c4a0df41afc35f0f2d20b645d88608c1b123430647878c461a2c8c1889a8ae315c459c84250c522f323b9c0f901211dc641f88328ae31dc43b98a4b0cc62bcc3ab8787167615c48f588c511aa21c42bd8b0f081247922b8c54b0a9a2c3c2b88b1a8f0f1dc43b98a4b0cc62bcc32e8b330cd21e1c3c088d311aa23148cc91ea8f0f1dcc525865d166619a43b8866315e61d5c32186ff160220b43c388d322fe235458788c50ada47ac2a68b1a905b1bf4596862d0c4a43aa3b8c7731496198c5798859167620b48f588cd118a22ac46a889711a61dc435b8886a1d70dbc1b98a8d03f21e0e15982988ee319745998669164a16bc3ab862d0c4a1e0c1b78373151a0acc3b88298905b152c416848d161d221e3b98a4b10b22cec1ba90eb1602221c37e8b2d0dea189c31283e3231645d42ed518b8cba189c31283e30ba643ce2028614910f1dcc525865d1666216459d86690eae221c3c150eb8ee6292c32e8b3310b22cec33486ff110e1e02458c2b30539221e3b98a4b164a1b9c2d7866315e61d5c46988d911aa22ec46288b123d61afc242882c90b31094314862523a120be4558896905b18ac31485450a9614ec58747738ee6235446283690eae190c8c54773845a0da43ab882d11a61dcc59d837521e60d3a3b9c4250c52189438683810f2d1dc60f181f923262cb2212c887167613e45708425161e1dc4599865b0cba) (q (ReplayFast.packedGroup 6 0x4c32991c371045e2302990c371045e21ec3b888c0a63f0ce4915531d8462099a98dc23105394c6607080b8a62f1c3498ac38125d54c4e0b48354a6231c34975516d870e0b64386916c94b7194c52d530f8dd60ce43a3530d8252450a985d1190a5d1e6e340879aa6131d9c8bb8784a60f1c3c36f47998e021e62982c09b006d4c0e32a8766a6031c0c2ed4ac38ce22b0a978c37b25e14bfe15983a6a5fb1bb41a08746a5f743f487f4a5b8caa296a97cd0730f094bde379812909814bd62ee85d4a5e705a41ab862123cd4bc611d914ea5df031c33182310566099a976c6b910fd4bae3408796a5d31b8c92d46f18dda1bc2973c63f04cd45b68b6879686bf1a0c11d835ea5cb1bcc09484bea5c7457429752e1878a12ea96fc23f22094b7624692d6a5b71a043ce52d9810a120a96bc41b0a754b561ca879ca5a716a42d18fb0a5a31fa43e352cf8cc21df2966c4c302c20ffc29352cb846a4412964c4150ab61502963c2d30dbd4b1637b86e3256d4b0e32f856521c94b0632686e70ecd4afe32f856b0ef94af611f92bb848246b2306c70f07c6122c28684f08ae318343158570a5730dec93952b7a1fa14ac30c861d0ece4ad68bb8780a567066c2c352b1910622048de90e7255f1d9c956c6170f014aae873852b255318743c052a7912216ea952c48d09754a8e8bb8768a54305cc86f529f81da0a72927d24f119d4a760cb84cea53719ec38485db0ba6086430a5299824e065294bc48b0975034611e80d105394a564678766a527042c8a65291a33614aa947c3bd109601c2946c6e50b75222644488b4a5173ed47d784c91dc94a2605180d6a50f1bac2918746a50b46f445b5283844a183a940c6e50bc21c6a93fc8150f9149d693a852ea4fb3ecc78f819f213549ee30787429edf3dbc2e18fb2a4f33f047da87171f1549de3e48815055d459e8b390d6a4eb45743b7527384764412938c41b091a156429d526f8dda0bba936c1310fe61efa935c2b9056e0242934c41b0c19499e2a38409113149962aa9263891a14ea930c5472491497e1c1925d8d061e6a92dc54d24b3194c3b352578dc64956329854b2496494e8ae8766a4a315ac32f877aa49f1f0c2c2524d8cbe15ac3ba524b890e152c924c4090a55491e34085750f2948fe70c819f1bf148d6385857d21b9488e10d81e0a41f088c307520185820af404851f3881214ba8f4c7c9102a0ac28e4c5010e31467e1178356a2ff1c0486e516fa02e170c85c5167a0d61c5c86650f787620f9286ec6810f292ec62f08718825f052c8a9412d825a04bc3dd87be915f0b8445749818072260242cc75710b11e263a9878892bb0dc487b48d580a648fa469c751233d131690a84c491931d7486e435f8eb60d7a461c64722fd23063ab8bb0917716c491a48b98eba488a459c5b1240122b632e920e8507015c14148ab85b22572454c75323e522863ab88d291331d548f448938cd645ba447c66322cd0d4e3ab83528b7716bc2dd45c58b6217120e8c03d03a1074e01e81d2839f00f40e743bd807e0ef21dfc03f077d02d601c80b4816f00e405b40b1807202c2059c039016502e601c80b88263013409840cf8096033a0f4c04f03d107ae02781ea83cf013c0f3411d807604721e0c03f078107b602781ec823700ec08d4119807604621e7c051079d0f4602883d0879b01441e643d380a20f4a3c2c7530f09171e2d885c6911b232444646bf91aa1afa444c8d51125217646a885c908f228442348139142204a404c8a110111f6645087d8903b228440e48539142214a3dec8b30f7921164598844902322cc40847f791661fda3f5c8b30fd52146459885090c7222443147fb91121fea43fc8ab239121f645588a890df22ec45c48579176223a41ec83d10f9212e41e884a908720f4437483f907a215a41cc87f1131207e43f8838902b21fc40f480d90fe2052405c87f10151f4646188428f7723043dd47cf9182203235fc8ad0d7d01c63e880708f931f3c03847c78f9201c23dfc7c700e1006e3df801a8f7b1ef400d4833906620fc46f917a90e70dd40b483510d7a1d4c1a986210d6e187c8bd88d7119221cc299434f8eae0d3a1abc75706ad0d463ab835086ab1d5c1aa47678ea21d9a3b7c7510edd1db63a8876ca1db1d44876452f8eaa14ba299c7550a6514ae3aa852a8a5b1d5429645318eaa14c22dec5af0b7916fe2d785bea44f16d491346758eb619d2902c6ed240946e633191b88f831d643e051c78eb6471a8a6c05522990a1e10a8286a1cb1d648724bcd8eb22f328a7c75f229d45161099144851b02a4146512f844a44ba891c75b224507ee02b81fa87cb01641f247998eb61e623cbc75b0f2d1e6e3ad879a8f2b1d6c3ca479d8eb61e7286cc75b21b1076e02281da8a7f1d7429f453d8eba14f21b3c75f06cd150e3ae85428a771d7429d45418eba1502306c75d0c191de63ac8778839716dc0e543b98b6a0ee22edc5b30bb504e602a813881af014c06b40c9808203222ecc5b30bb1175e2d985d68bab16cc2ea45d38b66174a0ecc04503b1078602281e083bb01140ee41df808a077a1e4c04707910d863af836086c71d7c1b143658ebe0d923bec7590ef91dee3ac877a8eef1d643bb47758eb21dd2918c751246143863ae90e0a43f011490f520b8cba482a8b4c75d22d1467602b919ca24f) (ReplayFast.packedGroup 6 0x1f2c3e387d727731fa49dc54a985ca2f8aa53d4a71a06080467554a7841e081466d548f87f2523aa52c27318994fde32293f6a947177c599547d964617845954be38b6e51f25eecd130e2e35525edcbdd17b617bc5f14bdd8bc2179c5ee54a18b7232c2a4fc051009a31faa4ec0e523d1526e65585831a2513d636686d909ee113427a54999ade356c38b8d18a92f1b3436d85b30b6e07ec1c58318a92b16dca49c21f03b95246243852ca45f01f404380f301f248ba41cc8390f91523e2d985b509ae0f92a46d1e50161522e21d947787fa0f2215fc2bf044a1ab21e0c04328ed01c6038884b078152261fe80f3087e120aa43c5b300f601e430753d981e64f62a42d27f0559520e17a8298a9031b3436d85b30b6e022c0b181fb0635462e36686c5080a462aa3fc3f708c951f610e81dca8f70ad43565479842a07eaa3bc105013a463aa3ac5b3011a022c307547382e205b401b54718cd21bdc8bd51cf87f6473a8a8d1510a1121b6195886d0a1551be312862d0539219e9d38866a39f08648e744ef908e21aa273c4e709de1b7aa36c0511cae113473453b3a29a4ecaa35c1c103b14e162439384a8d30b643888318a5bf1b9c54342df85be4b7aa33c66304d1509e3729426a89b1c04a26546581ee03e41d347339b8e3f8c12690328e4f1c9c39986dea8c70e9435583a0a1bf05cc2ad90dea8c303a4944545f8d461a6432051018dba4402464c63f047e0904464545d890e14caa2dc2c30d59504ea0988b4a8b308740f053358b661c3c2459334a8af1bfc2439454a5474a8c3c054558a924adaa29c6e90f8151460d48e0ca89f054c09c515da2ba14c2a26c37d28971e8c3cb54498df6152428092858ece4a1438c41d184160742a23c5790f395116466944390fa1a2a880c543084244028fec7cb23f951063839346a87f17bc38c513b8b6644ea926c6eb0f5649329a3c75f268d50f646c886f0e3150ee8739178a87350942de543781c60ab405891e5103150d610f81e0a86710041e4543185a21b7aa17c6690c921a2aa05c2a30d194fde33486f70bde502c8bd52bb8dba4fdc95d8364a85b0f141dc541ba836236a446c88d11494e1e9c388d8a85717bc2de94250e3550a62458526a84f17bc2dd5425911a22da953d2a71179230e33488c30f01508e16b811f05dd5086135826703aa08dc01b541f891a1564972541d82520baaa0dc87d0d19506625d94178d9e1d22a0ac7070666452aa09d0e70f0150468c28780a81f05cc870540d8b864352a05d1850d1550261a68be2804318240108090a80f120ca02c0ed08c9500e086810f28031cd439486dea7ff043c08686dea7fb19fc14c53fb805a03a40fa80d6a7f3183c9808614a7ef0b7c11f8364a7eb046419193f390521fba9f8c3e9075e04649e883bc83d3170c0f453ef800e02ca9f6c7cf03ce09b406b53eb81c200e402680fd0f994fa620284830d2b1a6c34a8640a7cf06d43fe93e58fd204729f1c06f00d6019c434c8690a114f861d783bca7bf045c2604f1980a2013478c45e98cf61e720e8c04f007a06fc2f481e90f9e200c3df85f103a11f761de884b0fb94f761f88980a7b703e4241516f810a149a867d16f219d4f662218482a7af0c742415265882a49929eac6c10d9e12fa9e9c14f07e626029e8c84b0fe1460e0b085268bd300f42f485df23054e5e3239396a79f0fb43e553cd8e2219fc0fc85d4a79718ac31f8262863b10e42228640862b0c743688314a793052407e84c902614f1e0328067278b1c5c19453c3893e12b436f538981ce4e229e0c24503b14efe08886dea77b03f408c44818e521854308870f0a4e11ec24083c90052476a9ddc6df05d307140ee4107843e00c408382e903b9202e036806900de073c40587ef0fb64ee608c800f01614eb60368069002200549d653b78b9a18429dac30505f21b7a9d9c30b0dbd4ec640587daa75f1f5c05853ad81624d8c08c53ab81fe04629d4d0e50f714e9e3f48118a74b07ac3e78802a747202c3f753a1837e07aa9cfc095019d4e7636d86cd06354e6e889834ea733086c0ee5397a3121d9a9cac21d03b54e4e3838316a723152497c538f837e07ac9c6c5c10c21476e02391daa717476403887f9107e04c400b83cca713026c0644e899d2a3a241268d82a70f21bc38d53858df6140426653838d7e22d29c0d1f50b754dfe35b834ea6fb351c67285c31ab14dee30b8766a6f31bf48d18895116543de1fa90f6a6ef21bc46c5375837e073a9b9c25903b54dc62b384bea6df43ec5b2cb650b114db632a876ca6d71d7c16c8bfca6d304643f487f4a6cf19c48bd4e0f8346383a9b2c2d906314d8e3ec87eca6bf47649af53618dee1e121afc38906bd4d7e435850aa6bb48ec88252fd8e0e4bf29adc2d925714d6637f8784a6af07e418f53558ca61db29a9c10b02714d4635a934f8c3a14aa937c33324dd4d3646e88cf269743ec3c2861726931abc3b3534785b21b7a9a2c87b21fd4d0e37b9308a66b1bcc36f487b90f621e43b888dd26691e263388788a6830b641bc9104a67f19f438783e30ba54cf63108356a6770ddc3c2533982d24cd299bd325166d4cd61ba90fb0f0a187c35b8356a6670ddc9965331865e4cbe1689142a65b19c487d526f85a249ba987c707261d4cae19c83a4a6531c34891532785b607ea992c32f05a2)))) (q (q (ReplayFast.packedGroup 6 0x54ca8c8eef0fce1fcc9e444e381f63a5418181070056009400f8031006633cc67a87cd07ce4edc1f5902d235a219c6798cf50da217341f284e320654ede74a830301f6041c3e683e7205e4edc81584a729e206529dbc3e707d240b4a7893b6a24340ac30a846b07910c0e02695071ddd09ae92287ee84c3101ca73413384c218b4135410d9d2a0434777953d2a0e04cc7ba81530606041c07d8025003e1f3406c9120aa7b33cc67a8149028e40bc81094032a7a54ee2709540aa0f00cc028804f205a3ff409b83fb0b9e0f92099c10d1dde009400f9507080a04cc04855079d2a0514181810701f60364395c7cd00a2012ca83902c860733cc67a83030e5553c60b080f72a1d50060b093b79eea40cc22f9538821b33d4679810d0e5740b41fd802b004a007c01891ad03ba0b5c37991430dbe1cac9db538d877e210499ac84d07990c0e1f583e9205e0c0c815410d8062077474a810d205e0b5c203802b004a007c0188cf319ea46b4379940105de550499a86108607101c0158025003e00c46798cf5235a077416b93c328021c44308410d827a03ec9b493c8820f0c0c8108211206a08247e482031ffa04347778cf319ea4e3408281071e820c3c0d29028a9cf0584a78538d86064e3416b9142a71b00c4181902104123f240fe81dc90cf0b7436f47918f2240ba429c8670a1513be27785088feb539c1df47378e7a40da181c02b004a007c018803319e633d416e953b1f9207fc1058ffd206a0c0c3fa85cf2a86125c36f8737239d1fd619c902d2a763f240ff8ffd0606082c81a82dd021a3bbc037806b03fa03ec0158025003e00c46798cf50fea101caa084c7092e04c436f87f9095a214c81583af271a0f423fad02d2a763f240ff8ffd06060b740868eef00d603ec0158025003e00c46798cf5205e132409887f50ff21fa442991ad0dbe552481584b92a8d55260379545875e0f32a9dc10d1dde01ac07d80332a761c4418187070e263ff410290352a8240bcaa1902d099204c43fa87e92a8a0b94aa3c1191d2955160fe803103b9550e1fd83e4aa83058c203951daa3a149aa9dccf519e6124401881fd2a7554fe0c48266821b07f46798cf5021a408418083052a7d0436086820304123ff417a8fc8aa4b1bcc17a410d820654940869142aa4b54940fe8cf319ea0c04388953f9ffa54f40ff8fc8aa27544c7ba5525aa4a40d410282111ffa0c04810552583fa33cc67a952527fe1bb42028610aa4b040c0858f41021a07f4012801f0d820bbc0aa8405012254940dc8f74aa7b043c018953b85ce0772a9cce292a6f06740cc8eef02163d02a97c097016554b6385857d25b5535e11280908f231e44a968f4129ae3bbc0d2952eaa6b1564a99c48d0a8154be8148397206d544e1ce9036aa0f113c71454d78f220584a8d952d0f220584a838daf030e04e4087903329ae5354a8e857f0d021c343cb87a32a25541ea968791015e064c25481612a3a33cc67a813927fe100ca83552d8f2205840bc817b02ee36bca9693531ddd54b60b095110e2a03dc2018e95027a03f408c87ef105254b4023952f1c52014c048834303fa54c61959020aa5f011ca8e816101ee100c09e80fd02321fb43ec804d012a036c81980b30846120c226902d079200a404881fd0c121f341f69034aa5b3a5409e80fd206240ac21593f12a5740b4a94c44d20651e467ba90330f223a5409094df2a511e467ba9033022e1e44a95818e8f233dd4819951d095215642bf87911e8254aea7e95299dde0674a8f4791a06633cc67a819703363bbc814879102ae549e9ff8138aa4b065c0cd8eef05fa40a2a91c1632271548618483110dbd547e2298e28aa3b40cc2ca9036aa37040c09c42f785fe0bdc36f5519889e40b2a8bc48d0a7954563f5811caa27055ca88c4030b4a149a9e7c051279d543e00f80250121543600e802301210b9e17382e30dbd4ee68f293b8aa17093ca46c32b27ea208c007948caa13051c89b93f3a7e60472a83c7070e26460a3eec017001e10ac3ee80b2aa0b10ac0595503a7fe537a1d9c3b30791540602883af251d44ce202859f22652f7e112861097832e0c5e0854b17bd53fe33e85d4814305149d5409f813e028432054fd89b653d2a35c21328d51f3601d87cca9f70ebc2e183cea9f3157ca7bc6ef0ef153d60ab9352a9e7122c27d54f1808203bc04854ef8896115432054ed8806168c24154eb87d20ebc1e694e9877a539e3e8884ea97b1a14a5e445988b21184320428b85020a2c32054e581e610e405080c8a76302dc9d89374a9c700d41ef81faa9c3100430a54df82ae136c09c54dd8f9220a419154db809e0fb42e187c9101a07aa5c3c14902322e1c28454d989ca043c09c54d783760e042bf94d588361502a69c1fb005a035a0e9c1ff037e074aa68c48b0a221bac260400590a6476400283cca99f03e489054cd807e0fbc8ec54cba27e0a0c18c54c98146463aa62c6392989531e02a80572739531613494b304cd438e33086c521c5530e0a38118a983177c5c954ad8b662c8459285e7164547fea5691ff19a952fe07394bd8136035aa5dc045008209a2a58c6390db616dc362826704c60f04a5854b9a3b21c5c413832ca96f0384a5ac097016152ce2db9398a9630bbc0ee54a3a9462cb2a57c59f27b152b6105820519854f969f287c6a957) (ReplayFast.packedGroup 6 0x3c491b557f8bde55d2abec05907c200daabdc21703f555e62ef8c02aaef055c09c53fd83f24ff29abc71126ad55d62f38bf0aae707d414b510182c60c52444c6f90cce179c2e388890e352326464910106cd4a468f784872522235aab8c5ef0c8a21f4349556f9fd209446e6556d912221f42de824b0d1955ae0aa8138aad307e438893cd062e1774190871aaacf193437385bcaacb5584a39853d0a7e126cab1c421006d558624c841f0a75557e20a80c72abb198c22352e38812152c97192c0aab719142f79442aab344441ab55578bde55569c39470a83719a432294710bde506a885c67f279a07e42ee910aaaa719e411882b50cba0a6417a8262aaa308d4883546784621974320485982d243ec3c2861f0c3a1ad442c53998aa64a8293ac66328ce4e6413351f18812152c93a447f88fe47c29c7c1ff271d04b6026812c90db053c43653d781e64f5a010c60700414d763af935c915f1b7445750f18ea643c2001c3eb000513be1f784ee90a70524429550187d254029d8c1ff2761536e10294daa963189ca5853f5828e4fd2240c3ff090148ee3af923a92bb1d5c4ae53c5829e4f12a9dc3f32a7507b610281ec8e731bdc39c53eb827e4faa34ec2230d39553e0a3811caa330ff4a8c497580aa25d2890c2212241546e0a393aaa9f70fc4a7d42bf8cba0afaa88c14502314f861f593e0a77b050c9de41e9840a07a2969c59925a54a0637c9280a9c30584a8854c582a2546aa5ec21f29c14dd60ff9374a45f189c91754278c8a509aa40c627298951b60ab9480a73f036c9cf537384364dca52dc64714b522ee37e88ba91671bf44594283842a0a0a455c707115540b607394bc8f5b1eb481653c7809651b22f4c7090bd145160229144a1e316c487891a29c77067471d42d785ae4f1aaa6c2b526391e8638087a0aa9744648bd55498e22176a8afc22122bd551e1e4802f0191550610d81d8a717101435482230c29138e2008610800b129425c86de80070144264938b000a000c271553d809a050c3e5469d8d3a096c1644293847a0a4c053553b842254e60a787caaa6f00fc42287cb001a0ef2a98c0eb251154ae31a863f08c94eb69d6880aaa531a1c1584109821206d2a8fd29b0c155476312863504c5546602380f3087e0244a89c0290791541e40e8800a9e3058407b91da8e6f03cc39b54cf8446533aa73c0ab01521902a00c0f904461aa416453e987620f229e4c0f709054f1e16a8036a77f10fc1e453b7806a076a8e3c6770822196c320497582a625d2277c4ef07791e863d091c6a58f1d7c96351cf82de05ac8c7516f851644a607588d4a2430874099502d8cb213e214fc08922dd0a5e14f8635052d40ae1bf8318a0434b6c1cb90dc9ffb0b641bc92ca9e83054c7a08139093614ea7e4c8cd112216fa3c8c2d906f21e427a0c15329b24d4c2a04579892615e429d4eef8ff6237274ac2bb113536be197914a99eb1b2418c479186720c6239cc6e3254519d609e93bc8b9b4534a6c86de821b13ac09c41078f4a19d200cc10d0b9a3bbc0818e950032041c07d833527ea408239bc43f019104362e68eef02063a5400c808b011e33cc67a8149028e40bc810810d27fe1ce4a8e84db206517362e684c70e6e1e423fcc113277d1cde39b85cc8e570254395472d81b636ba0f6c27703d91cae06d80b28b9b17347ba872b027a050474a9021020a3d040d291288e571cac0908e9484af095c320472b81f64da407d813089c71fe40984303837e079a00cc121003109861fc809080333a542718019206a098481783f30606041c07d872a89c703643968025003e3f2404881531eea03742714fc987fa40ac74a830304c240bc00c90352a5240b41d780fb006204641f987ed0fde211c41483bf0b723f240ee93c7065e4082396c019206a098481783f306063a5408380fb1dde01343e6872d0e6f1324a95472d82321fc442183f310a6142438b81b32a2640821e9c7bf109a0f4a130c2611eea1736a9b84e3aa3e40ca0f6c5c303d9135e398872527fd0c0e74a814502923dd48178261880653c2086c72d09c2547200cce95004a135c00c814502923dd4130902e8033135c74a8025003e0064817840704c23dd4086809101ce54e2086c16301f6408408393f48033138c26b8e95020e03ec08c87e70fda1f3c423810d084610fc81583ef27c20ef4816801907f6473c3088ffd0b8207aa086c10d09ae3a5418180f3005603249e580fb02321fb427e8107080a173481587372999219e34d86148e6f00ac0648cf319ea12f40c385611eea4fa406e823101ae38a22e6c0330791138e38a873701f63a5408c87ef1052041ca9844d789c6135c397903689af3a541818daf09c6135c8178149080a03ec08c87ed020e00cc43385cd299a44822e6d50f205e038406d8f750b9a38a2433c0fb029204643f68303020e00cc06c94cd2056185439ac47d0791135e181810701f6009400f84070e6a12b481588671dde04f49db80912a3a03643e683e9205a135c81953b7827a041c0b094011eea40b41f493ea90cf101c181810701f6009400f81570122036443387cd07d240b426f951c90cf101c0a294f11ee9138e74a8cf319ea138c09e8149028e3bbc8179021280654ec9ff44e39b5e3a5407d8025003e046427180d901c2036c7ba8e29080a53c4048902f0b9b)) (q (ReplayFast.packedGroup 6 0x198caca56bf890e05a4299569590fe5a528f6c369114247b490c56bd889a0ee2b5dc8c52431472637d91c8aa9b1974aa656b98386090aa2dc65d28b55ade82085b91fa959862f085ef180a300c3399660ad6b0f2c459c5e1116517d62fa8322ad670dcc8bd45f58bea0824ab356b18b4616947df52aba2d64aaa8ebc14b036a475c19156af903a0ab2b56c6f72c0a4ddca1f56aba13e068473056a9a67e2b72b53d3cd15555a968bb90faad470dcc87d56a1845a0d4e1ba8352a6ff43ec3c2861f26fd5a7e1be8106a6d303f409e9368ad3b2024413569b85521a3ab4cc66921f55a5e2ef964ead2b23349605693a2d644744ae51238f4e448ab48c3fb043e1852b47c6c90d82567a923c7a7248d5a3607480d6aa97552c45453878dee4e1cb02568b83760e825f9c5e70bbe2fca41cc51f0dd61d1a2fdc8390bf55a260d08e64ad0f0fe41f256858e0a1d22b41c3c52abd5a061dd84baacff0b0c8c855ef858657bab3ec4bb030a1302929c6530a8e1ad4357925324c14d362a3917d269a1e1443c86b524c159ee4638588a26b539c89a5391a6c619d294ad07321fe4e4487d88790d5e185c94a5679821659de051817495bb4c9456e54d7880a535ab3ace69033a3caab39c79f24a159c62a492c0acdf0ff4a03566d8d621d9a3bac6e90ee959ae1ff804700a603ac8af52a7a502178495342f38de60bca44ec23b1139573e43c95cea3eb559c8fa92c0acd32054156566781fa1f32b32c40910fd21661ba8858abbb1b6caee4ef38eba3bca9e2c211278918362b9860ca60f1d7498355e786fe579a2e4c6fd0b91595619e9654acc70acc1d556618bba17842e98c02acbf021c30a44338812151c21954258bc25094940565d8cb61ab2b2dc5692cb319848725657828a1f32ae0c7092b810cfe161833eacab087c17542bf85860afa96bc57b25ad594e2f385e116450cfe8c88635067d59464418584ac9f199c345564d9f360674724564b818e04cab12c3832a594e0e2d79383287d5876387961ca84b5094b125649a3ea1d9a99ed11123364cf2a3dc65d0cf251ea35cc6b924c1591e324868eac8b19a434556438c92297ab20c4510c8156362088446805f00bcac6563f8a92153452a563da21e149ab1dc167032558e62ac9516a2c71d748b15637897e130c28e83c8a67b4cf429956358ace063a4d4c409135158ce3198446ac631d5c116864b10fd58bea13943f077613f425d543f8dca50fab16c6e52c2153e63d894f8ac570ffc261562987fa12eab13c22d1471474e2b091d2ac4b1b9432785bcac471bbc3e056218a021612439c3f30f952166439877111be2162b0fc77111be20c443c848722f61874299561d87c613eab0dc6590f5e1b0ab0cc45b0c81585e0dd83a6ac2b094c12d8640ac1f19cc2eb55e98bfe1c3c33983db0ba514fe0b9853eab0b199caf453078b664c1a86ec57b0836561486e51158cba1ab219fc65b05860cfcb0786ac867f197416186ad080a031c23e833f115a44541d556138f4a48d2acec5ef2b3958462f7956cac1f0b0c0639191115a08cca49560daafa176a458c6831161582e3238766810b0214164433f867e0cf423e8090ac130f741dc530789264c1aa8ec55d2bf50afe10e951d057d497e2bd925eac0f037c8f445c58bce1712b02c6f72395580e454911923dd580633491eeabff16cc3058d6eab771c44add55fd8c96192452b55fb8cb21ebc3bd55f985a20cbc18b4ef19de218cc2bc43a9866e06dc1d455f785760a5a874d10f02f643a2afac55b221d57ce31a8266aac707d418b45438dba569420f8542aac35584ab1853aabe305c42108542abdf197413345c98cda17228efc369045a19548ef55ed85660e82af5c1731b9557a62f395ab235e1a32aafc55b2abd579e11882b327f95796322887eabc703fc9fa55e1831e065404e8174abbf03d410a82c8abbb1b148a282ecabb70e04a9655d98e1a0e0408355d785ea0a6aad2c2db2b495756841908f0e2e415aae9c0ed2511574638586dea88f011402182f29eef15ec96d4ef18e16511a715cf771de2067471555cf919e4962401c2cf059a1eec40181ceab9b05a443d852cab97084c0fd55c988fa44e2a33c67928cd571e3ad8683238156a67da8e5f033a3c8286ec57b21b9126e20a855b259245a424c849b2b5219027cece4b1e1e06747ce55c5846246425c1c653170506360d7818cab2b565422355c3871249ca198c2d1024a0cc417755c18cf6174aadfc711062d56f69c4818aa4771c4c91d453f8aa614faaddc67d0ba51bb638386ed06661d22a0bc6c7282d56e638185d2ab6f1b243688748ab6b20440f555b380ae01642ed55898cce5622ad8c409086556be0e0831aab5b07040fd45c78cce179c37c85c6ab57179c37c871a8a7f106c2b7853eab5308f411c8036ab4f124c36f55a585ba00daad1c7110bb15686298862106a5458e3429162ab3f07e418b559da84e566e446868a84f3205c43e82790d1a4bd60f192f4ab3319ec38485d4ab2f078c1908888ab2b18ac31f8268ab2701140208132ab2305d40828194ab1f1a0c1c590d8ab1b00cc0ba51358ff205d2779c65b226938be717819d1de5562e07880c89c873c240ce8e429c773e2471d8efe8ac7158c0638194ab13179c34655878bde2ffaac2c6cf0a8550ae322942aab0719ac3465581832a) (q (ReplayFast.packedGroup 6 0x56ac1cd88bd1a4a098cb088a4e958f2b1c5e38b9528ea345c63581472a2233541049543a7e60c8aa88d4b32a12340aa3ad337158e2f1c2d99716a63f1524b068bca97fb052c0729152972b544436d86cd17fa0c5c1bf85b30c161b143a384072e2a5944a3a862f0c6e1b642da8b95263e550c09c94f50056035c24192c90afe1192a88c5b30c162b1c36c85b50d8a1cec260937128652f1e36d86c505dd2e061ca8316958f2b1c9928b28958f531c99b86470d9a1b6c2d98b810bba182c5e3873b2d02544418b837f158e1a2aa88d651008604848c781270db21b1410c919d23b612ec0bf818901aa48e25e3d7150b66182c98f94c4972b1ed441c4b818086531c090918f0ec22e5468b8b812e2216040dd8561197a052ca888bc72bfd54460498423017e30a40708109821202ca5e3c5b528ee1b6436285a309752e0602194c70242463c36291572a2212ac257960d1ac22f443eacb810a921f525c0cbc70a9a2e025e8c6370c4e5b725dacbe70a922f425cac043298e04848c786e7266e18dc31385b32aea5c3c2ef84ab095e1444b068bb517a24954b6e8b94ac1b16dc2da960c958f19ac3338ac6ae2f2ca42ef8b30ac9359242dd513f865e1b3431c86db0c4e16cc2db8319273a0dfcaee913f03f55c5636686db06324e741bf9704ae231ee4aff570fa66e1b142ee91572ae95a0645291bd114e215c36c86c50dce4b042dd85452d015c3666b8d05049a30aab82c219233959462d9961f8112021c30755758b6655d2b06d47322d155d6aba85ef0bbe3002abac5b32aea2fd2a65c6cd0c721b6c31385b30b6e532aa88c6cd0d8a147c3a454cba9964e72a64ccd10b7234faa52c3ff097d51e60079510a6d751e418b52698566467290bcccd1a9e16e469d516182165322675d4df1ad12ff636685b30d8a182c10c8747080e183a4bfd4a519d525de20295b092e72cec59485e11661225631686350d591ea620191608b9345e444a85c88f4341cc8bc474f89161bbc9b54609ab4a2ff2303c4872589176632986e30bce511492c44cb8c0e18240484073899625cc039805300aa168cb3a96b089971604039805900a6132c4c487a1269e16042b8c07500f6120a265c97f130a1604039807700f613f490b89670a4e17644af87a900b2015479590c10ae2132c4b692610a8e1d3a3d4c58100ea01ec3d484828bb3160403d8077242e149c4b3897f130a016402b92510f521c9439d897b0bb219a4b00897715ba236c2ef86452885485e4bf8985258625fc4c2807312be485c2a3926912d9485e4af897f130a01cc02a84fd242e25b42c288831102466c873926122f21214b0e8adca42f01cc934497f80e6016402a897f12da485c249871309f5485e4bf896d2c1a26242c0807300ee01ec27e852724ca485ab06c07300b2014ca1dc41b2c3d4d3e340841108c925fe9a7895f0a9201cc02c805309fa104423285850d0219f4440943b13111e8603b807b0f4225fc293534f89fa13624bfc70b09165c1226cc5492e125942039c4fd0b2625cc4bf89852e1e25b42a4934f12be494c03986812e1a2622039c4fd0b2625cc4bf89852e1e25b49a7895f00ae00940118073004e45f4b8888c522d6492c4b3857d09b258344c49713a2f22b72b88c5492e215c268cd91bd24c21ac4b73534f8a9211ac4bd86472e261614442888310fa466c8de87670d624d3cb8457138a921a0433e898915ba45e446b91bd2e234b044bb570f92fe26142c9807700f613f42bb857b12ce149c4c486ff242e11ac4bd8647239619a446d887d08a25c26235897b00b2015c34585dd0bae5c244bb521792e601d402b807b12be15342418585242e2204a1dd43b15b95c36332970ba2361e024bfc59300ea01ecb11897f12da15dcb85848292ff164c4b984fd12fe259cb85895f0a8e1d3c933570b8b2601ec03b924d0a4d25feb11897b12ee13f42be89892d5a14444bf4bb18df22ec2b84c5df15b919ee33d87092b653d967b28fc0a4bb0e0c2ba925cab7317f4adc57078f6618f2b82c05500b213eab81c28b11a95c061ba933b2226467a216c40d0a6510a6216842910fd5bfe38388b8adfb1324795426180b20982b7dc559221d5be634096f787024362b7ac15526a55bce0b38dcaade3159c0ca56ef86fa1e6e2ba879aaddb0da411683732dd719c48ad50f18cda08b432b90f0add3088416456e78a964962b72c1991c99587e340846496674c94599533d890e587c99e835711ae187c8bd479b8f4e1e6a45dd1a3112a22eab71c3f707c95b863598768adbf156424692d68f2b1b3c29b8794abcb16bcaf256dd817e111a21ac8c50ecd10be21a8619085d56c62d98610a737194c2a595b0a2b7456cb6e86b327355b768bd86af22b55b6e3cf8bccadb3191c3b456d78d660d52b6ac6ff22f51e0e1188782ada7087c0ed56d19c7e3e340ce8f02ad9f3c2c0ce8e46ad9b086c0ed53e7828a4f9ab65c66d0f895b2624396c78dfe4ada3c1c6830f055b1604e8036ab4f1d74ad348338d7a1ad41b98833233d2c6e9928b1aad23436c0fc845f052d4bd6379804500860bc22eac5db2d22175276ec66b0c8e1d9c4668817054a224c97a93969b5f0e046d747bd9c2206a476e405f8fd61ef402f8118ad8738f4780819d1f154e960df93a526e95b062f091c8a62705a498986bd0a59592e0e6964aab2b) (ReplayFast.packedGroup 6 0x2f9e6b78d450b72335a5f0cb9519792f7631c86db239d14561388d048183145406086c50f812ebe2038bae976b08944bb4baf844656c25c7c5b72d991636654824b19590306060858d044a0ce44bb458d818216341978b3c8b1b03042c68639171e0cbc692934114f92e3e06085150c72189c19782c317c6098a5c0cb3d14fb293c1b48ae489c716cc11284e294e31f545f54a2d84ce076a514cc71186606746474a25843207ea2f6c4072b61075e04480872b61030628a81d7144a17b406086db0d8a0bb459e4a258d9a1b6c5018393062d17b60eb80c1298e163428a86cd0db218e436d85b30d8a06dc0dc85ed062e28943d982ed268228a457283691a4a086430891db080e59f2514c6270c72098c36286db05da293a2f6c1d7018218e436d86270d8a0e5c1bc82ed04c6293c36286db05da17b2512c62f0c4e16cc356840501ee08640108610944733f4668824d1849281e104820d1989280e2d985b7058a0aec0fd41d78182145436d86c505da075c1618a4f0db61b3428a81d705760b148ce8317072a18e49a086c501821b6c1768b3d0bdb2b941b48d2683af18e49a086c501821b6c17694c70c4e098c1d0836f149e2cf45948ae523da05a4589855912ae5832060c58d0a2a1a1c366862f0db6189c2db80c1296607740ef82f5292a07f412283171a2e1ab46818397197a17ac0a5881b104a0c8a060c5150b6e288c36d86c505de280c02294c70b1a1454343862f0c72189ca588d170d5a340c69287b7227e08340a88103231e281c0608a29145a2fac6038a25048a099c0eb85ed01360f9c6ac8c4d0a0e581a512c58d0d9a1b6c8a28a7d062e093c1bf8c2915a2026c4bf40c1808a531c36d86c505de189c28a862f0d5a44fc081918f1a2e340c10687b7039a1b348fa80c1228a0c5c1cb8cbd01ca475c2c18ceb1ab1030602286390c4e099c06094ca940f18e49a0862717ee2d8c1b4947514e1280e02294c70a2a1b145028a0301ee05842659706940b1b3436287490d4a1d1a501c5150d8a5c1c3d9889f8d520eaa2f6c4030db61b14177815d03ad17ae10680e50561163628a86c50bba5c1c2c641d7808a18e4313826703ae03cc04845e583e2089a2d6c5b30b6a137c1f2458da942145436686db0b1a16b42f2840308ea45d4a3681572055179628a84710b5a177431385150c5e1794356858d17ea528460187b717c217ac2808baf09ea04d423a91748bd714542ee86270c5e1ab43db8a05298e33ec2f5917508fa532c44f45eb8b662fc42f685eb140e280c28a86870d9a1b6c09d8b81196a0394a4e9277144a09b48ce831697031b3436d839702a60c6244fc0f7113e32d22d6c5e50b1a52842d68c02913f14543db8be10dc616cc5f885ed0bd6281c50186870362527492793028b5b14542ee86270c5e1ab43db8be10116023c5fa86e30c7216b427e85271702151444f8883237a4c0c92c8a712cfe2e3a5c0cbe108d62e3c88784d9179516b628a85dd0c4e18bc35687b717c2023c50294c70b6a16b41e4843b263e2f722d6c5150bba189c31786ad0db21b1425d84c11702159c2d64b818c72189c13181d72a7d16b628a87b717c21b8c5c7925b119a194c2d98bf10ea21b3436d85ad14e2289418b81f1158219bc115887f081215645e54a2586f22d8c1b48d1f0e2e34222f2c58d17ea2814a5085dd0a2a1b3436d82c5057617948ce8b812931288e10d82c303b51636a50858d0a2a1b6c2d985b70d8a0b1416181db2a2117969348157298e100c875458da942300c2ee85150c5e189c35687b7180213f42c685452582233c3e185e50bc2161458d45e58b6616145f3458d8db21b142c680470086130a2c6c4fd298e2ed42f085e50bc6288c5128b1b2af24b046898cfd119e1f0c5fe858c976b16cc5f38bb5249e4b02600c5150bba189c31786ad0f6e531c2da92f7008e0ff41e4843b087e30042f08bdd176b16ccb068bb4980316cc6008a23144a2c6c2f285e32aea55e62a4960d17ad55d66898c251aaa33f40a780e322a54bde36c86c5098212ecaba92f72a7f18e431385b72a7e077a89fd39d227e0bd2abac6c50db616cca88c2ed12e51cd60238734a9971514b0687d48e6b16d41fe8735068552862d994a1065e25caa50c5dd0a2a1b14b8351cfa39e0d92601c5150d8a17745fb85b318061784b838c06a4d31b3436d85b30b6e0c64141939c972b52846524ac7830605dc91c4a2b8a8e2f6228ac5b30d8a4cdc56385150bba55d431e87ab2af22fda28acb950d9a1b6c2d986c50a2a182c51594cb0446483c2038747072a0c5c93495dca9972e54a58d4c70db64bd431c86270b6e1b1417694232da6463ca3ac0bd04cd28ae2d9860b158e189c3628b3d0f561dda28acb95298e2b1c36686db0b6616dc362947514562cf417782ed2a22075ca5882b329960b040fd815101220c5c1ca94c50c7a301cb888515293152c6563863926822dbc5158d25172a531c36686db0c4e16cc2db8d0304ce52c464f834b1a6a0dfc0fd8ad1063625fc081809b231d54463628b950db60bb456393370d9a16dc53e95dd03b60c5c10d837f1a060a9456854758c4e225a5cacac7266e189c2d986c506720cbc5f1860b2aea335459e90e3149e34943bb824b0736340a563d337158e0ce419795750b66182c5f183210c8e18e43138b2916622cec37386672bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x280e6208047140612bc090923900ae33940a18c768fcb1f940bb8a038b6616dc62d8c5303f6085c0a08c5e8fcb05dc157cc5b061a31820f4c3fd1882012c0238c2907da0abc60b80df041e07a43f28975140605dc6054a03866a542460c47e5988230340bb8c0b0fc704f4b3341e987fa31040238c0f03d2068c60641e9981e026410780df07da03dc02580cb00aa25d40a9923901f6040c60587cd028e306489c821d182a304c13981bf019e07a440687e48fc3069c1c98c1c855f31041cf8c2a8237100408d80db01be31044088c16823716d420083c9084618e431385b702361f5c3f1872b1882204460b8277019e099c60d96d32256304a13bc26d04e65c1460a411b8fd609dc00780950132310460781770236302a13bcc5d04ee16d420083c90846012c06787e50fc220548f280b31882305c65786a50d0e0abc5018201182932be3f584010b66183c94181fd043e3064609803d2a9e32d460584af18453176200881084ef09b4b8284011882204413b8039182a09cc60b48118b66204213bc27704da5c143f5804b19b609d466f838f19ba083465a8ce5095e553c62d42778fd6012c1398277195e1aa467b8c5d071e33c262ec7eb040632d467d84af2a9e317265ac3eb2a7132be20086cd0b661b143059283241e33dc678954f18ba12bc1cb874683db16cc2da83fd180231041e48c11084600e404a80db01661f5c3e987df019e09b40f69705194e09cc65488118d52483a0f6c7eb009632f41f681ed196a12bc62b867518e62044655814704221f2a408c301194e09dc17e8cae83db0fb4408804b0db21b1427e953b097e32aca548ca5041654f463982fd060232bc0f68ca6996335542648c828edf0da43b74c938db216d436294a50791318e0908ac6988316d41fe93be983f1b9c3269648971f054c9a9480f80aa042c69542f18e76182a008c2f1101e004259fc3f90b59203e2d18d4485e30bc4a4c459196fe05a459f42f1802216446a040118022318c2d98d41101e310469e8d3f09d634ec02883eb1a8605fc0c28189192634746588c1f029a00e40708b8f296e1f5c3e58d4505e23434a548301225e47fa6a1cc41293134fe62094a099c31b3436c8c7d80aa016427b4c41901e350426d8c7d28ea310402b8ce100f201ec4078d4109b631f4a458d3f291e34ec0088c630c6e1b6431385b30d8a05dc2a0877d299614442e195b11a8531066a0801118c604846208cb108a62b1a52bca5f2c7e295a620c80f1a82136c6208c7c97b72f6c58d480f9a82004463186cd0db6531463e946d063e4e74a4b880f0afd4e76a58946d0022318ca62815d273a01ec19c8526a99727444f58549142951b60088c63298a31f46a08057292e52c40ae946ca963004463194c5294331f4a4594998db21b1425d548b8022522c63154978022318c021960d29170614a3acc41196151b6a6286cd0c5e15fca3682fb0f2e1cfc98f546d8d9a1b6c3628319292e1e3c04782190e8a149a982c05326094e9e35593daa26744cc3a4531f82ba48be2018526988300446318197033a324c6758c4097b716cc5ed51ed8206463a409c1411aa20cac4098826a27f040ca6f4cf98d4a182a675c05319d5332e2d985b52dc52e3e1228251049e332c5c78cf88b2316446a24d2b8b6e16d402096c483cf0854142919c8023004464981e71962066498f41e7a27e33e40088c9301fe079c686814702321fbc41481e71a1a051c89b48e3812e038c0584011802247b465840118022037498f401183ce343400882f18b6607f4108820d1a8633e435484050c1d00469d38d2b28da1f5c40d922f00220e546a2401183ce045c36d86c505e2332c68681470db233e4a3a801118e2307a008c03b049a02c49dc88e30022202c3e354758c72189c131522f83ce045c2db82ef19f251d40ef82f5048a48bc67082ad04da09cc9448c40a8eb079c08b8bc6a8db079c68681472a29079e0f38cb11a8a0e4469593a783424c7e6a084531881079e0f391ed822e1b6436291eca40f0a2494441e7a63e32c40f391e519264e9c60f9207073233e2903c0e3240e52d29d3cc9328da51d467c948b01fe4e9c0f3548b82be03cc02081e7100a052409e8d3d18fa100c89c897519c208746658d1d04964dd2a3ac04101fe079c3f482210232052409e8d3d18fa100c4ba546d99624c7e64981e70fd2028297bc1870985481e2db8245049a4e5466541e7822e1b6436281e706020bec63e8d2b033e06946588c9323db05ec2614be381fa04f40984977844a1d044bb480f8f1e35120f3cce1101e47b417e92071a86081497b81e7037e332c1978be2a5ef34ac6a28271073633e2903cd450b6644ba8f6c6cd0db631f418f8d4108a60e3c620819d1961473e02782050f8d45d6194969d039d44fe1cf8d44a057004405842ef8db61b1417794b28d4f088c353860e9f9309449ba4d518406079a69bc0dd01ca30ea563c043158d280e3178627140634dcb8286ac9a6f34dc31386c3043225da69bc2bb0f66481a68fc5e10bbe2cca684cd09032e066461840218c4e03dc0104d0998e6068c61a4ceb808616dc2da80a3020a00da638c1810985145667685151a6d30ce65c8c67184e4fac6424bfd97fa32ca601c3ed07d63562600c5b529152ff665385c319792fc65f88d6e97eb19343738fc925812fc667685c31aa1) (ReplayFast.packedGroup 6 0x1a1c38a860a83a30044023806b080216d41e486d90d8a12fc09392e5292a09dc06880cf102231942f284230b6613d463090f703a23204667824d01721f6c40a82af1a2217ac1568687033a065c1369651188a4a2464b42af8b6644bc6ad4277902216cc0fe8a07040e08043078cc72b92330a0e8d49f04ee09346688c75199a160c0e84277a93e260405c83eb23ca35243fe858303690346067806b0db24b946118c250b0603420e8c3eb1839034600884011022305ca4a8c13040e033c0a68c650bca034460482771836092c0da950705590346067814d002210044088c65089e308402880cb87d647f2035c0cf00221b3436c86c5188212fc61f80cb00d603840688c0880d700440238c410db21b141fe84bf024230fc06585b50b6e015401b80930792108c06781d100d605343538c45184652a4180844f0166333c672937d0fae06fcada41d18022011c62086d90d8a0ff425f8121187e032c2da85b700aa00dc04983c90846033c0e88ceb189a31146238c09298a0fcc2c180b3098e2b1c28441d18022011c02a86d90d8a12fc62086cd2472034622794c508a613c2065c01107fa1b6436284bf024216d42db8047187e015401b83c90846049c9728c41019e189c06580dd24721df4a4081df298a131c06882af00da300c226846d08d611a404881d105fa0c3411383951ad507462db948103be033c0d78011008e54b40e88217042a0e820e8c6cd0c5e18e436d83170542488411087b92e1a33b428a8d6f19ae074451b42af8bca03740258c5b0e561f5c3e5814d0d4e0bf40d08d2e81a3015431781fd23fe0abc048830d01f2034262dc5e51852308c6128c13029a160c62e4c3f80220ff436c86c5097e048409392e50b6a0f2462086390b6e30fc62d927503bd316e06780dd0b66004427a90f718063184a4f8c410bca316c6148c23184a30346108c130b06132462ec20b22a1316e0088c410bca033c06e85b507fa0f2421180470c5e16dc39587d70f9607f48ff82af00ae00dc04880f901a2067450382fb18f130fe2d9801109ea43dc36c86c5097e048409392e51882033c2db8c5b19d630fca4081de98b7033c0088c410db21b1425f85b309ea43dc6018c5b008e317461f921f2471317606780e1007216cc00883fd09ea43dca4f85b50792108c62080470b6e014c07680370122024c0fe8c5c98b730246068ceb18b5319607280e1182d31766308c5c9807300c6a383f31a9d31860a6813f190131763e391e50166303462dc197181d30fe2f2949f189a31146238c37181230c462183f3029a160c10580e1183b13248a84c1580a2013c67147e5996235223cec6e5254d1a9e0a6814b1a21179601e803918250abe0fe919d23fd033e00887e5182a1a9c06782af073a0e5c0dd86cd0bca1b143a486270efa18bc2da83fd08a60f243ce8c1988d61ee24bfc20d27e917960748053008e18e42db84af07fe05846498091073e0e745e3919103be25fc2f280d6965732241f68c7e92ff026c0518192855f300400841ed8b6652b44bf8d1f0bde2caa067c6a7182a1f940678011180216a40f68c4d055e324c62386390c4e16dc362839f073a2f1c61f877d187646440ef8c3704961f4e526873d9482152452142af808e16cc2db85b522d251cc02b80591872310c2e1839d178e25120f6c185008e189c3628177055e060c1fe85a90efa318c0f687d28d4f30543f28c190d4e318c35294868d4f004406787e518321a9c20085b507921b6436293708d4f10043538c3b0e7a30f42579509185d30663f2801108021cf436686d90db616cc3628c010d4a113c307860b08a6086439d84f1097e531418d4c15819e305461a473d8e7a138a353c5b30d4d30562298cb88fcb033c3f24ac78fb221aa501d5150fad25fe2d994a329591f9662784531ad51f4e2d9805300ae310c6268c471872170ca6542af8ab245a213ac66b03d31914ace411b8402093c1399436819f046c0678cb3089a32e2067c0110b6a0ff46008c410792108c0f48c2101b6025439587d30fbe033c3eb87eb01961b64362827518fe01546318c65097e1f94696838f2a9e343a13ac72b0fae1fac0d18675192a05dc63241e98b6a0ff41e48c411802032c02385b321ee1134234846b03d207b602c86cd0db21b6c36986c52472048425f85ad247907a636686d90c4e1b140bb877d097e144481087b91ad5046e00881ed02361b642da86c507fa30041e4842303d21cac3eb87d30fd61f7c9cf8275055e12fc3f2897f14060e4c1cb8d0494073184aa78d0a8fcb1b34317836f06ee03043cb87a32a5a5382157c27503d216d41fe83c908461cac3e987df273e1b3431782af06de0ddc0d380c10f2e05dc1cf8c90855f09d415787e512ff0e641c78cf68fcb33c41c98d0a855f12bc60181e90b6a0ff41e484230e561f4c3ef939f04da47943eb80db0072012c02385b7055e25d48ce812903ba47fc3e38cb502823202157c04b019601e40fe87c7196a05046408103158d09d60f485b507fa0f24211872b0fa61f7c9cf826d0fae1fac8f280db0072012c06585b30b6e09d413982af12fe07ec10b81fd1a2e32d4aa78d59095e31aa157cc4118020f2c36c85b30b6e1b141f6820f0f8e0abc08b87e3028e12fc0c987e518ee55ec63c47e58c5e18dca7e8464855f310402387e51406015491c8103055d)) (q (ReplayFast.packedGroup 6 0x15642b085690ace449c427817b238625f44b788f506d230824bec5450ab215a42b39127109e05ec8e1897d1656233c3e188c5223a45ac0d785870a02308c6178621264a46da617d62512c5308eb1289ac8c43479c310931292fb25f450f890313ae26840b4822d0caa0da489296d723e12cae3718b2a98432c6c4e3896f13e226440b486e30ca647c2607c1a31dc1302e02180470de64bd4601c6dd09853006021804717b71b0436784c297473ccc7078ed896574ba498188ea958f09444704a2d83760652501c561242121b638986f305a2569a427c2b32b25212e02180470a1a12f240ac6e321da5b644c6847b13a5204637982d1288d173e118866129750fee38994f287eb012c6fa844f1e31017e10c83fb0b9e183a02dc3f527d1003602d800d00160024003805d00be4eba406c27305591fd610a8393062911be25084b10dbd01ae033801107761b64362806b08de31cc0c3818309851f8638b886c88df019c035846f03061f840be8c8f1a1216dc9b980110776060c0c68be10b66079c050844f17fa047c59047e180d611bc03381831952037c61a85ad82420282237c06b00220eec36c86c518e20a24035804100ce019406c801107761b6436d85b7022a02842378c57186a03f406f8ca908064dcc0c685ad194a2f8465381192746074a2f2c01107761b6436284c288df1b64035801107761b1497b428980220eec36c86c50981028602085b70b6a4c12035c2890142038c06d806b18750a26144839924d10a2605080db00ce30d422980671971033e00883bb293102860508c2100ce304400883bb0db21b1406781850976523c61340cf8db200441dd86c501423084613948f0981028661380a108a63022050c0a1181600441d78c0d00ce304403480df182e063461480cf0b72304c1cc82ee819f00441df884b0fe219d2050c0671822028460480df182e05dc3f08c0e80cf019c07080dd181202862298c2680cf004406e80cf0512310c1d780a1031a31342db9373186e16e4020806901b2019c02a846f0806055c04883bf042a210461c884d29f511be02080cf0b6e02849b980dd186e0a240338055188600440c68c4d00d203641dd86d90d8a11bc2f28c39042a02440a893df185d179600883af0b721fd4a7d446f8082033c2db80a126e6037461b828900ce310c008818d189a16e423784710bca0c0461c94fb109e20140e945e581ba033c62280110142063462683bb0d9a1b64362874917b64f7c2c18c2f0312311a033c0dd18860044050818d189a16e436686d91862019c201846f188a13dc26481b31745019e06e8c3100220ebc050818d189a16e40348067188a13249c6406781ba0044050806701b216b461c94fb0b86215440693a08b5b015c8af926885130374067844d1891033e06786c5030200441dd805307821b6426140cf8136114c05080d9019e326a0c6c4051021033e0cd80d7051234c2050c0e51a6e01ae2298cfe80230044067818d00d63104632406b819e20545168145031a01ac05084f514062b1a27ac1fd041e082c2f2406b902a28b4008806b094e12bc6498423019e13d46018c27291e308227ac0cf18020674008806b07fe13d46a585ad190913d6a478c7f29fa3252050c0cf002201ac25784a7102a02846498a2d028a00ec211805107961f1c1f684f518062b1c3eb87eb0cea308c1788c9f1ad253f45954c239ad6322ca7e8ca0958f033c008806b094e12bc649842309ea06342db872b2632091456382f12da65c32178c5b305e130762d98cf889eb16cc61582f118510286008806b145a033c3f480a1094e12bc649842309ea19d4620806b181e3034a7e8c2685e31a9417844f5a3ca1fa427a4c0180d63004621948f1891300622784531a952b1e62684531ad10636008806b07fe12bc40a8811019e06bc0238ac700a6113c0f3966b05de47fc0c6845322c235a46a583ed18652b1e6008ac70319300e07080a126c654ba0c6c01100d6129c2578815031a033a600ca2d002201ac25384af192618dc40a842307fe18bc6248c270e561f5c23287eb0b5a19d46424ac7945a004403583ff102a204407c80cf008e523ca7e8ac7181231346218c3107da4fac1088205187a548c61c4ac7945a033c06e81450076004403583ff094e12bc64988151022108c2d985b7033a06846068b2b191231ec395828323ca473c63b4a2d802201ac25780cf18ce114c617819d0332314ca7e8c54902b3104008473587da4762353c28901ad17ae2db94a726e647fa2f2c6390c4e16dc5168cc48a2b03ac90344f5a8f202ca035c011180201aa271c0ff0f9909de2d982772b610abe1078207041a3354a548d1684ef281430741d18c5e18e42d985b7042e07ec89c82fb01f24a7a084c4c90a11034602a91ec80d70044620806b0db2004497286c5097e1004067881101a2074467d8cfd029a160c00884010b6a0f242d981092506138c23d893a8213004420085b5079220440678c650242108c02385b7298e00dc049810883a30344067806b002210042da83c91022319436c92e5292a1b1425f81210846049c02385b704ee074402a8037012602cc3eb87db23ca209440a87fd09c61a9ca4a82af09ea1454352824d19ad138e20085b325061cd42714515aa5213d62d9860b0e2a06bc0da832b29350abe2d98ccf049a0abc68885eb0656) (q (ReplayFast.packedGroup 6 0x1afc32d884f11f11afe42788fe8cb702d4021804712de1594b56861189fa158425e45cfa9f202d22b2c0b50ac227f405a884b137e0b4c4b780430082011c2b28a1f0dde1eb461784c31666275c2428669081247bc46b919b2c7614ca2b2c2d3016a212c4df86e721ea49544eb455f8812152c94842d3816a0b4c23489a085a702d4169846913290b4e05a84690dca16bc4b786f705a613f4286855f116a2314a1f871d133a0c8490587ad11d6269432887670a8a302c492455f931625bc3a990e710ba43d44c6848723aa1e148bc86bf02560dbc4cc82cb26ad0b4e3728043008e12f42a285510abe26344d286070c9a1d9c4c588cd091620bc260860d0ae61b044cc96b509e102d602180470102020c05a8565141e1b9416989910b9e177430a8611241623ac40d89a5117e12f42a29303119621bc49291c90de6196a45fc07f010646d4293481b816a0b4c2b285cf0bba264450786e512de1bdc02180470ec21bbc6178c23131a151440d897909821e043c284fd0c3a22fc38c481b8dee121424592ab131622d48e445cf816a0b4c4c88565141e1b944b786f70086011c9e689990bc245e446c85cf10de269438c91c90dde13f432dd20313150b4e169865b0bba159450785e1103601fc0218047010612f461a8527267e273a40dca0f0aca196c2f085dd05a64f342ac89ce8d870134936465b8cb60b4c4b78a0f0dee159440d91790f0a0dbc482848d185e258c50986c30de6250a4b1c07f0086007c0238083236a149c26086c902724d5a482c36f12de273c60c837512d1206e37288d90b9e21bc8e4881b135a122c4bc481b8b9e12344bc465b85a630dc4e345cf8dca010c02388d911ae21bc8de8719258213f42a284bc85a701fc0418565141e0b4c2e7852709fa1b944b786f70cb61c6445a90e7103646d44f4481ba2f225ba32dc5dd0bc24cfc4f445cf8dca25bc0218047097a15142e792590c0e23144d890e7236a45e44f445cf92de010c02384bd0a8a102437b89f10dde130424286dd091626c494892ab0a5619b445a887913d223743c2836f2ad10b4e169836f06f6173a169c81b0a8e10242b28a0f0dca25bc37b8043008e020404182d30b9e196c2ee8611117e1c6438d84fd06422414b4784c0920b25bc37b86dd2ad122fe4b78a0f0dee010c02388b7116a22fc8cd92ab0f8614bc2428807098213f4959465b92de159450789631036196c930887911ba45e49e6896f0efe241232dc96f141e1bdc2b2877f090a121c9e6865b12f245e4482c905281125e646c886f12f1196e507856512de1dfc2f089051875173e2e7896f0aca283c4b1881b08121bdc3c288d911ae21bc8cd926124ce121432d89790bba17849e6890492f31b9402180470e3213f426088078de61bbc4a8465b8efe0204041861512f226ec878880685a725bc2b28a0f12c6206c169865b14310b4e40d92730d920b4c3e089509833470c16c91b503f21c4426249058102020c308961b1425173e4b78565141e258c40d85cf2416196c48245cf8b9e23fa4b1c64f0cd217bc60c45cf8b9e286240dc96f0aca283c37286f70efe0204041925522fa230c8bc8963187a482c30a881a987b23f48da88ee92c715944b792e302ce283c372917d0a8e49542048963238630f461fc36910b130f64b79179236a2b724b1c96f141e1bdc2b286e521fa479c8e18962941f159405a896f1636268432d8a1f0a9a1b9c96088c521ce30dc4eb925522f226fc8da8a0e98431ad48e5456593fa15944f246c38dee010c02386e325d2232c462886f22d61c648e484fd09821214246848b24c226b22b2c6c3016a25bc0408083132a30842b28611187a588c4ff4c3d8dc64ba4465886f239246d44da4c21932a27ec334864918331a2c4fbc8a321ce5812361c5dd0acb27944fe80b5132a15944ff865b8dde30822b2d2e9118a439c4b79179279a27da05ac96f0efe159460c896f0aca02d42ee82ad0d8627fc2f7865b14311b0e4b780b5055a177436189e50bde196c4f646c392de155405a465b8cb61b0a2aac2ad0bba1dfc23585550e7215243038c3b136a27ec99f85e713ed30ee2ee85ef0bc2206e4dd8807a67e502239cc9d30bde272a2aac55518690ab62ee856500fe010c0238083163627f450f86e708d6347c507933f137e149ca2b84bd0aaa275a05ac46b0102020c30a856500fe010c02380b51636287c2b384bd21aa149c2a4910f13ad02d604080830c2a02d44a386f30ace308a05ac0451ff2010c0208ddb0aca25bc02380b513fe159c25e84fd2d5902d64b786690dee108c13686e30c8e1ce43798c230a8a582c9cb88cb049a038c10382ad10de206c40c871b100e479400080b48e7325bc39c8251109e2382611c07f0086011c0418c228acb01fc021804701061bbc2b29251097a130c24585a30a4d308e25e94290985308603f8043008e020c611848b1841308e0218047184525be4b78c399022255a617c48d0086011c3778c2e986f156461ac07f0086011c041963d097930ce1278fd09863140437d871c985f155c2614c238ad2130a610c5270ad212f2438c043008e21c2595c6470ed925be4b78c010086011c25e807f0106449c8918b2a92df010c020801f003a011c2ac856112de062c0ba838924e61b2436e84c100fe020c8938b2bac4a149a4b7c56912de25f6408895092df) (ReplayFast.packedGroup 6 0x21c612788e2868700741a14861803a535a427c14706450efe1d783e9077d212e01c80db0f7d0cee19d939290374c442bf48158e0e1d22408c48b0e0a24223f1c315264e0c623d6c6eb097d1eae20193a68cc309449d8465b8df61404a1f4623a4ce45ac44096208c23007436b8861238117ce0a1814120c517c60bd810b171e51840518551a6b6443c0ba4531847a0354056428390621dc443c88d10a6218643b640b58266099c0e181dc810300740404083803a03e4040d4cf22be1d1203fc31905060c6a03ec01d00aa466200ec81100390116312863504d1010e3408381003d01060d081a91da5007e380944a803b0074020838112ad007602089570aa21e9c49c804312a21e8c45f894b008a251c323807f003e020ca96892d0a4e04e4280801d0e123ddc49887ad2891007600e80b500fa035c02089570aa21e8c4a58045128e020404189430c26179c84d8e5d03523c7a2a8c55100824c544ab455180821c344ab42ad8e1a0e1c3114045808257644ab4043adb630e4020c0432cb60ab42a88811008217cc4a340418aa2010c40885f100fa02d404082c9008201144a588e10f5615567ea85551b7517c602185f10c2219844824611902202042a880830e2a1854308807d016a0b2432d893f008201142f78fd31b722b1c81a465b8aa2258a308c5511022251c151959310220ab42f9c2a511c117c640882ad0be617c415182a52b2623822f9c551128d17c640882ad127e506c1b989208aab094481b4551ac46010e021897c855b20444bc404786e623fa021c815016a010c02385510aaa231487382ad121e58044c594d111d62682156c567055915562a882ad0a8a4b042b389948aa301f40418551102a1a1c2aa42ad8aa22054343807d01060ab42aac42309050ab60218047055a155437584c30dba511c49245558aa20ab461186f312490ab604188150d0e15440238043097a13f43b0877f00fe02042f886eb0f72149c30a84c7055a435c85a844d29d6430a156c551102a01fc03e808101060ab42aa96ad231917c60238551102a191c0218c230986534424685f32c8a17742f845f3902a1a1c45288a3237a439cb00865b136259c44d645f1808e010c261848d0dba154461194d100fa205434380b50102010420884470cc60b243128045180201fc00f861110361b9c2f885df0be6212c2e9844d089e369c7e88e8b1c3e038c02587e302723ba240dc07d0d0e02d404082c9008a27944e5891711f215241528fce8c2301f440a8687016a020416480410c22206c4f289cb122e23e42a482a51b69206e40a8041008e1b9c2ef85b91096373c22685d28c23205434386110dce177c2dc884b0ba6113440d484b93d226dca2b89ce903701f405a80810592011c81f824d240a2382308c8150cd227944da89cb11f21bfc12888d28aa311a402180470ac212f427e8551242220544d096ad1329154640a884b0aa21b84b0585450c21154642588150cd2010c02085511036157c427960b0a8a28b2427c6e31406275a40dc5511036010c02389ad2dce1b8c4df892d11ce511a425ca03109643d4427484b9406158440a86690abe010c02384bd109613f44df96ad1369213e46290e7102a58144eb4815909e251c05a884f123619c440a86f310e2206c2a889bb0abe274a438c84f10e22ccc37186f7016a246c338881513da4ad492d48718de602d4427891b0ce22054021804729a226ec2af887113a5239e36e874c909f204405a890d12de2044427881511ce23e447788d7237a5b9c2e788f091df19c448191ef11dd23c647890f511e9240e021804729a223ac48148e792de204442788e7127e08ac33888150ca61d4c2d7899110fe2334b73898c9323102449890f510e215643758c34931b57ac49848e7902a194c4bc8991131a239a4c8d1b7243926368ef892092f302d4486496f808201144564815902220544b149698ce656e24b1c811128d241611a94ba91ff08bcb7548fd86d2456a475c6f7267522fe371894a909f1b9c49f481588d62492403d1cb0e7345dcb0546bfa23a439c1ba937e8d1b236c303c87d2c891596334868c816b181c2b292090169159605a920d127e159405a804700865344906864d0d7e48649ad884f236e239a35fc96f119a231443e90e722f21afc39c86692c025a64477836f0462442a39cc0b511f6579c47f46bf92de23f44db920b2c02282a2b2c0b5008e010ca68920d12de1afc2b291791285159605a920d11ae46f449f8655016a4834373935b0ac91afe32a80b5241a25bc47d93cd0bba1afc46d88d7237a251c49f86690dce55b490c46bf928e5804496465b93f658044da4611808601045164607941a02d22e7c6e724b50b4e3d98742816b173c40380b50ac2173c37980b510960b4c87a89308acb1da41b4892085a7173c4b7856505a6152c30386f31259173e2e7897d0d7e02d42a8865b0aca0b4c37186110e722054498836925e225a239cc6bf016a15444b785650dee010c02388cb10de1c6438d84fd0642130436e92f5126118464b786e30dee010c02396e7119621bc30887188d7f02d440d855105a6159435f88bf08e61ce245fc96f0a96181c4da85ef08e626ea35fc0b50b9e159423986be9037010c023848b0a1a13023d6c93f0bde251a35fc9ff0bde286232dc65b08e602d22a8c043008e12342a884c28cb7)))) (q (q (ReplayFast.packedGroup 6 0x23748bc8bbb05a62eca2fed179093a1b3c36385690ab225a45ea8bcf05a717f416949698dfe1e141b7878122f21b7424286c70ad2151444c8875105a2aac3d98969245249ccae68adc95571bfc3c2836f0f0219c436e84850a8a2b3493995cd16d522a62a28b1b17522f145c286ff0812321443a8879105a237494891790cd22f945f4885d8f6625a2266c5590ad2158442e8567090a1b742458aab0dee1b3c2a28b7111b2235c46e882d10de466c3e18c850a02161c26784cd1922065c4544c91992247244a8c5e11791133637b8c850a02161c26683cb12a22f3c33e85d30bba1c64648c6e5179125464a888a8990b2f149248b8496e31bdc2a28b71178a47bc3c2867106de2aec93995cd16b52dc637b85450f021e14338836f16e22adc939837516a92dc637b87810c3a1e1428092ab0a56220443a8587105a067c2674aab8a8a2e7c5ba8ba924c221e446e88fb11920dbc3388aab24e657345a5485d8ab2122c5b8885d16f34c9457c485d8ace15642a2885d0dc6235c8de92c124b22de242ec6e30dee12142a28c8510ba1e04462937a990b15842ac8c75a64a2c1a42ec85d0dc61bdc28084cf25621e140cf858696e3151424292c496cf58ac25f4ac38a22143458d4aa98cda19a45614a9581fa530a084c14307d60422277c583029a13ba464c6f70f01124e249857718e9230633491ef2ab6236a3bdd52d02711d3e0b988c88d6f187c3c290fb10f24d4230fc8dd0f0a237487d86ff11ba4d84b4c8b670ef62ccc2c091a30efe502430f86b70a8e46d45db924d16e11ade30e861f0b0223748d196990efe2d9c3bd94090ce21bfc1c289091529187e2c088dd23465a643bf8b670ef65024338861f0dfe1adc2d9883115922aa4460874f15292d9e46e88cf0a924d2a3bdcc8516ce1dec46e8c92990b3214648877b11ba468c5628add25e22cba649c78521f61bfc6494c9191ba20c499c4c8591ba4cb25b3c77b11ba4d845b391a317fe321487d8671191d2d9e46e9361119e15245b3477b8f5e196447d877a86a31af41a848fb8ad223ea5b3c7850dfe2d9a47dc8dd26b223749b088fb0a8a233c5b3d1a30f0a43ec35786170ce21d9c5b348fb8a8a2374b4c88cf11f632143c290fb0d5e185c33887671922324c8da8bb6990b23749ac49698e0625a42fe83cb0e8613f426648fb91ba43ec2a288dd119e185c47d93490f0923ee46e878511ba48a430f936110621adc4608c8511f5324e33885fd23f25a9a5b3cc8f17fd2a566498a9491f7468c56e969916d623ec5b34c93a36a2d1a648caab23f22b22647cbbb236a2b32642d35b24513206386924698ff053ca6e4c7b88125b9c2a5915c98ef084cad6409f813e0322433c40509050f8e388867d2b6646841f1933f03ee086463a86d5092e1074232840501da024446a922510cd31d699f91a1043207dc1f187110cfa56cc278961d026e055c4f687a908c931c634090d898cf0a94ac14c5b8eaa5992495cc5b12553196a208a132681132e0dc81b70995318601c803f085d3176380874698b700e401e8da31b4a13246c44c5785c227b262ac0f1059120e63da83390e0e20e2622c741075531062ac8ac691c7038c10089db11c507469ba88090fda19d200ec01d03a1034600e80d08f5300743d44bdd803a2f7261ec01d2c19132e00e84ca84c300741304609803a1822464c01d11910cfe00e833e98770074ad24c39803a55822a1c01d0a8530de00e923a8937007424d4c35803a437a617c01d2af9308e00e958098330074ab24c0b803a4e6223fc01d08fd25d600e897485af007416b4c01803a457a563c01d254128b600e9472943f0074a674a19803a5082509c01d2579283e00e935c892f007424b4a0b803a49aa501c01d246d27fe00e923c93fb007491c49fb803a48024f8c01d21d522be00e88ae93db00748d349e9803a46524f2c01d2359275e00e918e93a7007489c49cf803a44c201bc01d006d024600e8090933319c44cc49cb849e47a24e3c24f049635d24dfc42b127d26ee6e4824d1fc926de3ad95d0936b007495e86dd257644140b3836f25f126c614f94ec935b5a94b6c4773803a100c3b949a5a47e06a40d08ee48ca31944b164803807a200a4d0c0511969204e1018812933b1bfc99e49998dfe552a311c5470c4522763af889c84ef101413b476f8caa1dba419c671106526560ff93a492871b944a146a787d25512298c41d0a61122607586a6870b0e1460c400d84a20032181c1ff060510b6244842c93231e9c92e498d8e1a36ba4c5c4952c1125f62bd943a8f070e0c3c148b1870622c2198c6f3066125e637992c692df1bcca1142ed8de60bb21fac04d07e9258e379949292af1914ab649518dfe4a724a5c6e52855251e37b955492871bdcaab40038286000a49fc03f2a0122c611888b092730074203822323a115460828151027205fc2a84931a9b24eca496cfbf214a06847344925863e0c5c087956a92434c94494491b8dce16ea374c6e90ef9245e7938e65033a3eea487cf2703463992486c71309ed24260b4887b23cd0d16b028345284d241624585110f59240e02c80550e0a144447fc48b09ed23e607e813d27e12036100927f101923d636086c709ed23c60a6814b0e3923be0d0819f1be923ae0c184bc91cf0c2436f48e188c65862469c15529b24ed245fc4632251) (ReplayFast.packedGroup 6 0x3f9c7e95001a9ce00da7fdc5b70dbd3f9e17a8d109fa708241088fd29fab092c522484b84120a6a1c5c38b062901c601e85b907e201c23efc7df10953f469f688209d47067c0ce8d7b0f1e35f2746c057042a0242743ce8d1d46082c7434e8d841208447464e379c6e067c6f44fcf9c663d140d18ef69eef26947278fa3033a3c52799c40100b64fe2798c03b27c93ca61088d3c9e3354b42934f13805a3ba601881749d8b39a40d390a49d17051c0a2813d1da939cea8681749a0b341c68286de9867014c6194de1aa1a03223efc7df273d35460df8d5099d7339467581a1033e3782737c4c316ce544c04846938d26382406d8d949cbb3ce470c81a31dc938c60ce8e309c3f052c09f8e6e9c37014c07380909aef1d6c09c8db90e1a172a6a1cd431d090cf619e930c9a830ff46a0469381c203746bb46918d26185c3484e0f9c663dfc0ce8ef69a8303cc6a04e018c8e192c4834df5871e4baa6f7cc2f077137b6ac684829bc7486437393809b9f050473b4dc3841a0a6a696c3ab02c234b214dc14727e60cb2053c23d014e0a6a6dcc75b02721e349ff4daf849e02e26d3c5ef0bbe29d26d1c19d1cb936360258dee9b1309345df4d7381be038c6b943b7876e130a6bac57d0a4d356e796819d1cd535660ce8f289aab067473a4d4b833a36326a3c13f029a39ca6a2c19d03423c4a6a1ce77033a377a6a0d50d0e6d1cd602887349a7f03b46674d3d87e652e226bc4d70271001e8f28007016134ee079848289834f64a448403098134de0a395429a63065c64e43f987f2137c697c1570a4d34b60dc80909a571d6c3ae857e9a3b0964ac54d119a2234741078201200d34766888ffb040a4092688c203042208348004d0fa01208048134d0d863a0322685c6410a7244d267dd3d1077d33e60ab82608b1f163c220808c986f0b6461b470f8e1e13da67bd185285d232698588c8913b0dec95c889d18af0b7c62b4ced9c1a3cc40d18ed699d73b14799819d1c01339667281a7033606946f14ce5974606640cb8dec91cf13544734c0f99c6303c0cb8df499c73cdc6078e1499bf4e440584cdd828e1f322aac5551377490c4dd4cdb878a00da667c3fd0905330e07896e8869f0da411686552dc20d3a484c5470812242265ac15f01ee2182308c6db0c2123f611688fc99671954b764cb18916143c26046b98eaa102434788a523361ae487747a980a61ea2657c3fd27b5329e0e181d899431b2436e84ba992f00ac06b4c95814602a414e4c93807652aa648d3b7286532169ff944e981f0664607408581160212619c0eb0121301e2bf801f8d02007a5fbc05500ae0c525f5c0570432024251bc6690ce228da5f4d11b2d3107160e281de97cb08b41ab47338e662f5e5eb824b04a236da5ebcc331b4d2f161288bbf8b7229125dec089011e0b225dbc24d1b85271e4e38e1b049a35e25d4cec9033a38125cdd091214616e47f34b8586ee29fa5bfc37115212dde30f887924c12dce2ac8b71883654ca57ec7b526552b261ba81692529108620f8421006d29169928a4495570b540ed49b582ce54ca463c589118e1db247dc17b1efd230e36f84bb07760042454c6490d2521d605782a3222d1c862b493410c5a4392266c4090a8e14ba1e5c0a30541023604692d885a70b4c2ac83cb090b4c9458943cb8796121416985670a8a13342fe926710f2233c99292c116511bc63338b308bfb4c9457b44cd85a61584251d325163d0f2e24284cd05a6128c36786dd0ace15842b48559173a2f645f5926710ea20b44378b3d0de2301c8a193850a020c841e585fd0e412176324964e8bfb59845fb448585a6122c582848b05a615645d0856716ee15a45df85611756128c24285fd118a45ac93045fd89161b7497486f117791336169848b09461b742b085690ab217f442e84cd17422c4c37d86f117ad217658f8bab0df622a22fecbbf167a1bec3788c06899b159c36e84a309160b4c9298af716ee1bec3788b9a85a7122c2b3855905a64c9447d84cd0dfe2b9c9298af8899b0b4c47d9325099a122c24286c70ace15642a285fd11862be458486e725821ce446588c5161a20b4873917910ba2c2a4b4ca4106d22b5a461c48509160b4c99288fb28aa1b9c4b488c315f925a624285450ace24a44da95cd15a5230e242854505a623eca2a86e70ab2159c363848b099a4c942fe855f11865c24336885f1646217459045fd961e45942fe47398e72580247dd32505a6156424584850ac2151457d8b072d8e1b9c58a48a98de22c6a2fed2b728ae494c5b94591ab662842169c5690ace127426682d3173216443d9930e8b2315a42b3848b0ab21b1c242849d099a0b4c5ba86ff172e15145bf866925221864b0192ab11462e642fe8aa322ae17742b282a50b223ff452f45fd8a8a2dfc5cb86692c064d6c2c842d38ab215a42b085670d8e1214367848b093a133445482d30bfa498443b887910fa237447d917906de2aac4b48bba95571b3c36e91ef2c0219c4a048ac903f224924b4cbb70c9259142ee91568bfb2e7c5ea8bd30dfe19248e588db10fa59142ee915485a713342ac85690ac2159c36384850916127445482d310f249845ea85fd25fa2c422fec5590ad215842b386c7090a122c26688a905a621e493087b317a90b4e24e848b0d9e1b1c2b488dd05a61bfc95485fc85a7)) (q (ReplayFast.packedGroup 6 0x3cba339c78511ae44448de8ad9163a0d3c52146018ce618042e94b7b97a62e5c2a48b7a9be737cc0cf819d1c9537ce78781a11be52f4e2a3854d17a536de33b84649b6b03940708db69b3736d47bd80e31b3536d607280e11b6946b600883f107d2353a8d3c1f1062907de0fb8036a33b42f4a06901aa3331afc56e5195a2fa45e28c7c64d14892b2e5b4837115952fc65f889f88103014c040518d8a1e144ca865189833642928c2c64723122caa8bbc64723993c5678a8ecd9d9a06940d38df89d9b381c0d48ecc9e2b393c78a81a31eb145d60f98314a2cb03b47d04ce3909a0f425d4cc0f1752338a64eccbb193a066462551619946065c6464543abe2150a699cd331975457eb3a8fbea2bb428479381a91cc9456e61d8318935b19a44d649258dba2492891ce431f25378e3779122981f059c6074d478c9a378a564c5491591319e3258c66909f082442747f5866a1fd212fc70d04bd32460a28d469317087c64847ab8b461eaa406c419131509e633582788beb013c40640838806020a193c5f5064d455637293829c5708248ba45d98cce176224dc75d093538267328fbb03323d82699cd33033632726f3cf731dda067471340419c5601046f3819f1c113f9eb558fb69a8b35146754e55904a0caa31dc05100963952314c6290c76111a6c0cfe71b013bf675d86751e5538e677e819d1c712dc65b8857e971b566c2de4b8997122e3289cd1850ac944d60a5813f1dfd44c6312862d053144be61d95bea257052c09f8efca25339847db819d1e45448e96192cf2711446e0b9857e9b27092c1278d92a22f086c85a510b8e621ee2210c4212a6543c601d921aa1df03dca7650eba8221a3a86fc6450c96291285acaab03c13c6678c8fb6a1473efc84dcf63032e3caa7e9cd9f08563e9a5c6d4c117193ef60be8e5c9ab335647de4da79b4e29126edd0b521aa10ac6ed4fc588063f4a718c20904063f126b9ce311ef91a4e6b986929deb0b0415e86349c6338c477a5091828a052c7525063ad9e3e5a6adcd5b1f812ade06e80e11afd29de2a68547156d29b655d8aaf0a962a72532ca6514da152453b5025827a051c7804d09a04a413a514cd09145135ce0728d72a07f198c1335035827e052c7805025a006170c82150218c4a58ca05dc0bb262d401e7fd89a70a8e2772534c54714d13fee4c989f30a9627223c9c7930c81243e4878f609fb301ec03b852688b7116cb814fd3811a149a7e3c1991c9d204e13988129f43100c2414e5d9cba3e84703819d1d993e860cc81971bf13b4e7698199032e379a769ce0903463b4a040c0eb01013d7e30280909e333d7c0cb8f229de3067c0d08dea9c273b7c0d48e12819302740644417882e02b2745c6270c6e111a555caab228539f64f48cdb17450a8618582a095572aac1754dfb8db61b646fd42d785ae450a0eac1d5006d36360268d8c9b0336047ec8fc704164092739c223186539b6208955c84d3189c31c82689ccf0bd418d4e238c4e18e413347dd8fba10ac9f84e1f8c564b9a70bc6252be52e262f785e717110a7e14f8e169aef070c0ef46338c8a1b94a1c943e817718cc05d83972a5926de18c8c3b078a300a31ad50f1ce518ce3d194e1017515e6583925715f513ee57a8ae90a922baa254c5471621097e1c3936484af097c12b449d8d0e594c2f78b20817702ec0ab84fb0e7e1e9c24e84db245d127627d80bb0eb60be438682fd21b218d4319862f08de15e40c784a9093a4ed22bcc2f902165bd424589b7095215e49a095e08397072c5d1c03713ca0ee227dc4fb0f1e0e8427d85950176136ca7e94c5031e159c3d54b7d8a9215345be44fb870254b405d84fb024255da27dc4fb017612a40ab92db2a5a1b346bb44fb89f62e8a6dcc2091a6d1e364fd83a089f702ec3c6952d01761e8c1ff815709f52fce323864b2c852fbe5f9958717dd239e47382a5148a17bc52548e7950e17bc546478d8776004425681570eb61e344738db889c705142714d7580a2013c0258e22998b023c0f042e983ba0ba47fd49b182c6100c6ba40bbadf21e3c2ca80bb0f461a1c4d88567198936360288d8c936316542be89b09c2f3a2c73681411cf935166a28e629ab335647334a758bde29d26c0cfd91fa533ce215900699cb00ec01e80391b01331670f8194982f00440998c1719e6340c5e28cc489830bd418f40bb8f461e9c26080bb02c61e3c6724ceb9c2e3b8c0d48fa0817713043c5878f017633ac0be818118060c62675c4c10f1e0e842608ceb297e1e3c142831499d713043c784a799d6129a260c0bb098205f40c08bdb07024b6a601c6c918053ba677482429d7f124424695e0898313041c88c7099cb100c78c44c199ca13043d387a3072a387ea96931e9bf704544eb44c18d0e063c25487a7093a1302672c38107412e8e5ed92da89f71e9c29340bb887e02ea253cba319ca37ec0d48ebe81771e9c05d449f832e067c7ab40bb87fe1e8c1c08f1907fe02ec1c083bb00221d6c0b1902107410a7e0a28e1e81770eec00884ad093e129c25787a30eb640d403a80bb053e1c2c0c787f909f63bc49a3817489f71c2c1dd8011136e1e3c27d83b1187540d625384af1405408612a825d07661a043205007aa6e401c0094fd9841e081c1068fe71fb1004e01f87cb0fae10aca828013251d401e3eb93ee9fa7) (q (ReplayFast.packedGroup 6 0x2e4e731819d1e492e161f991d9104e4f1471c4a999a221a4c6c68a99069a25cc78f8da31f652a662c1889f1f5a000c771489f913e3b4476d8ed51d9e06fc0a794da913f0fcc0a1800323b23e1441393c4869b2aa487d88dd0f86162c1a68da31e3d0d3655490fb11b621f41a68b2311ce1a3a1a6cd1f069a5ab4596442986de1ee48008b8108521774add8b2f1a3e2c9a17bc2bf110e0654938844d08a2114ca0f808d02da04e4b2c82f71532507c93884512cb2113444f87b9122e153404687b905fe0eac50f95bb17090bfe2a682ff05f6176c8f78b8595da56a42a785831f810bdeb2c808d02720bdc54cca991dbe32bc5bac33907412a663dc8f7685ef2a6417b889f2cb21ee448b4a99856608c4aeb813285ef123420d875d05ee227e76f86eb2dfe455c65782db292604ca17bd6590f720bdc65795a90b063ebc7d3928b1fa653aa17bd6590f720dbc1d5813305ee0bfc19a82fb039a1b8425c85db03ba47bc11986410c86227c6028b9d17de376a44fd22921a245ec59388db112216f45f78d1f2811221ea44883d82fa12f215fcac7057d08ee11d837b1d2920ee1fe83f70771193e23a84710f66193a41bc655231d193e1a1874b08631a9444f442f866e0cd404842bf88d60afa214c4310c9d0afe21482c5058e0afc611812708e20242214c53d057e10bc1d6c3ab08e211d45018335228d085e938841b0eba1a94229847108ea37f450183ad024e0244214821707220a5a401c37517091d8e3719342885f0afc217475386ea0ddc54c464f8f0a4d8437f8bba8863236446b886f222210c231dc54d15a60da451e44318c761acc2188ae28c772c0c8e48b388863467cb138356885f106c3ae86a508e211d46fe8a03024e02441d6833508530e841468226875b507c6bb43538dee504c38d42bf858649c423583ad057e507c122848d0d0e1d7420d91c10a7a519c114835320623e4483f814d01ca1a942268453210e18ec10783f323d200ec01c8ea702fa37121a9c6770f6657ec352844d08a611c423a8429058609141a9854d085e12fc0be8127298a1a4c0488d8d23a207f48908f8f1b2e3e049e98f94885f1b042e9842f118a4864576442fa1ce1afcb89435382ce0b0c12295fb06a612fc0be8127298a22b4349809123a20bd48908f751f1e38346cb8f811eda3e541f98039029e17d21a9c6c10dc2174c86892290f022c9c46c88d710de44441a9864e875b49c415f83ad283e1234afd875d0836470429e816d08622cf421792a5097e0eec0be88ad039a2fd45944431a38208cc516816d08361ecca0f82c3091a1d743a9842f254a12fc44383bb02fa22b40e682f503ba524c5fa960f22422bb41d0865306de10c43718b2488634c248d286ff175910be11982370cee1ecc36086c90dc210c400283bb00b6065405786a50ba61d8c576842f24b51d8e60f92c10a9e10be466885b085d1d4e8e08233145a05b43ae841b28ce19dca0f82c30cba091424695fb0d0e1d4c25f888702fa53144568d9b05ea0774a49960f010e07f4890922911aa0e841b7936f06da20dc40e82b11c5d1d4e11982370cee1eccafd86c108620eec02d84b9032a02bc35285d321a248a43c088db11ba216c3e1842f0b0a2dd42808b98857f0b0c15f43ad85860eb415fc3ab057e11d423883370121193e5a58add2d822daa1d6d41f2bf614f41d68429967a153457b440b889a56ea1d6d1c1046628b41d6875d0a72519c33b817102da059c3d9941f0a5210a436086e108620eec02d840b0a9a1d9457686a50ba6193c8bc8aee8c9f236c44885bb0a9f2bcc2f08aee886311345d1440b8dc21b0411486770f660b0c12295fb0776016c25c8195015e1a942e990d124521e0446d88d911ae224442d886f22222c9c205836f1ef60e84190871d250214045d9440b86da20ec41e854f0c9e16ec21885bf0816082c3a98add0bc22daa3a9c35712a6200a214d1c1046608a43ae853928ce19dca0f82c3048a1234afd86870a524a9425f8887077605f445681cd29260bd40ee85d703fa448422983a10d260dbc214854d0ec61d9457685bf1116439c8bc9361172510a63a990d1245248b43c288db06da20dc41d881d107a0ac42a784291b2a160c6d94ff380b659ba7b4d65909223da48fc8dd5049e094482492231fe53da6b2c849123f247c42c18d9d049e09447be92231ed147c68f88dd0a3f3439432c92c30c5618946f1947f1a7547c61278251208a488c7f744918922421284ccf9f2132160c84f51efac3e219a8f6d4c5282946de2298df2a0034004844512ba36e434a76fc6eb25490d3e88891bd069d17ce89585f31dbd477eadb82ec88fb11f423c80908387070cb6651d18b063c140ce8e408a7b12345b8853ca39f30ecb7f51cd8b0639240ce8f0c8ddb56dc38386ed1ccd471637592e0a3831d748e2409f81e6027a8dbcfbf0b0643328d5d26710f2187a248cf930b0642020ead2e502522fb436e8491091e0654179809d03a9400684185831f2d3f0e70a81a91dc137f634b8dfc9ef72b341b98b6a999b19748d54c9b802201c449f8ccc9893326c65c819918911e2637b87889e5f083c10382011f853c3e34b86409d8300441dd80c71d15392e2298e5c9bfb1a7c3204bd381e63432551cf1b1e5a170c7764a9b9e2600bc085900094ef29dc54d854915452e5e7608dfd033a) (ReplayFast.packedGroup 6 0x3cc06b8291051e3c648958d57063a2f4c6fe82571fe6048465081ca86d704946d18ba8851b1b2c36b8318813f1a8c161809e824b000c34b84a91b4644ac092828d298a06546d380c529ca111423c87b906720e843978d5f05163f9a146c49108460a340be836b19b642621b5cdd5007244ac1c883951b36412412780b9218a419c3eb820d134244a422790ba851b0654062828d225611ac233869f0f720e6c38a85f302ca02440fe90670656208c3f48eb7152a3c8a146c19522560e541c8846b1a8a1ee2092cbb3032a53145d98da309521a5c1b5819508da119c34f912b073611ac3dc8125020a1244146816f05be00dc4f291c4851b42645c0828d024e282a1b5cbb3032a368c24884a90d2e000c1b543e5a08a160c7be436ba25611ac3dc846708da10441ca83910fa60d1c1ad837b06b24a2409386eb01220dac81084bb08ca123ca0b860507c90dae31d86931aae11ac211843d094a44ec391836b049e35ca1b5c0b914ca29143ed881f06d6152453385df1ab12f5e70a85831cb51f4e789812903be2f5c3e94479a8c611e42174d579aae160c65d4da782160de4af04bb3895205f421f84bc824b049450f80910436477a34fc46b07420e9c5d987b889531a5c6d1912b05ee065408284a91b4e05bc6d280ed0896035c1bd9273113a0b7c36e869f006e20ec2414da78d2e0bdc0ca8105000659dc6d1869705ee12a40ca8da5a98a44a2254c6971b460bdc0ca8105092244ac0018a69025212a40b794c50c76093c6d282df0cbe00dc4f280ed089620ec06b84830d3e22726d2c39506f6574c6b9463b9b3a160c6e844a98c7612a26d1c0030afd12a62548af49b2f1a1414e4a69ac7e29a452b465fa132197c7e14d959ede3ea26a2c71502fa41248338dc31d6d2dee5ec846713f51a5e5bd83390d2d336e791819f1f6d30661b9919e8d2f1a5c00187b918312dee34b8887032a049c082800318321ee43758b7b17b2287c4fd94172c512f663318e1f2322111c11b823319b52dee34b800318321ee43758887032a049c08281d51986387c70b83a106de15fc6a2913d298a190c7f984bb282e177443380ed17b21a345bd91289a8b15fc0998e171c3e59dc23283f70906021c67acf1303b92f665ec87d522512f665ec8b9d0a8e44a2661c6eb195e308e50f9418983315fc89546978d2e0754602817d018612f41fe842e980b0b0c32e88ad04ce448411981dc8d2f1a5c161865d018e59fc0ca8e1f046e08cc0828cdb088d1a5e001857f05860eac34b865d177608d489e8267089605f46024bbb85862eea602c4bd1832301260fcebf097d30661fe83b2980b12f45fac05b1b6d2eee32e802f28ee12f40be810504ce08dc0ba4bb388da119c1a14bad87fa111a397c0f928020b24adb821506751c8e39787230dbd2b2e24687ac8d1b1a34b4c40898112597a554c3390f71227e1ba8a528ddb0dd456f42d58d8233d215fd1c5239d0a36a0a8802847305f406181650121072638381e903921bb20f4c6f328610726397821f2775000e00184152a66000c15f875d039203e40f4839b044244ac2288467228e0654a4480c7063a0d3411c8cc283d3000c20a9263159606540e480f900062b1c15f8451089a119c44f92c305aa2aa409383a506de03e41518a1f13f63a34505874b0bae400414681e917010b5616a812505da086c0484aa9a58606543dc81270dd6287c8ab489f800611340b8816d1cf9197e6f98583125507a655481e911b621f4348868f0c8e2fba146d40916664674867858324f10726001841524c6000c23684671596105415f81c9088e197c14683430f722a4a146c3ab1dbe1ee20e4c451000611b42338acb113e105415f875d087a190454981c906862e4a0e4c195298a05c456383a1051a2e4c1bf87070486072418d4b93a5861ee25c2cb851b6609447e64b85849e092c6d24acb857e221a54cca9901ca03747164a999ef2037c7084a93885e0eaa495c19f034237c244fd191085308ccb418a2c8007000c29e434d8836306451685372d790bfe0a78f2885ef03cc06441f59a7606520f4caa921f5000e0b8816d057e2b1c9388453089a0bdc00182bf011a05b409c927108a60bdc0f4837f24e21134228941f03ea3b7c37596ff22ae333c18380871e6507d62ed87610f720eac17f891683d30bdc15f9271089a114c0b8816d158e10a4001c003083607d465783a1067207a20fad2a519422e8c36081f5098907a61d3946f2751000e2ed83a724e2114c443869307421134a0f808d02da04e419c8335069a1ee437781e1254a01041dd83fd28ee185401a95bb03f63cbc0018acb03d233ac6a2858324f907a66d38689054a2b3c0f48ac08007000c84b91cd1f35176e5de93da869b49c4226941f074e0e8434987b906420cd444b86ef03c2190c95283bb07fa51dc30a80352b7607ec0208f2f069a0dd41bb8add15261e7454b434d869a000e2ed8ed900063e622edc583236d10a61bf82f7057e49c42268451158e10a476f86eb2dfe1c1c8ab8ccf060e176cb0f442986de221c046816d027249c4229844d1b1a507c0b38429179a225c3778391072a190c95283fd199e51dc043803503c2185449595bb03f6344454c85f3175a2e1444f8bb2970b2e4c7dc489f8d2636345c2889e976725cc8634bad9a221a4c55490fb26de23743e18585170a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37aa067c0cf1eaa066472440cf833606847014047a14a067c79540359aaa3772001c0cf008e1c840238035000606440c794c51bc62ea2001c2bf0006011cb2c811302fa3c4c5068b1b2bf600d487294f703aa190c0ef8b1f163219a4b0288db162a0a7c1ca87332ab62912089d5e1022646c2084c9e525c200da023c0471b96011c01a8003024a43147db814d047205f4a628dd51e4603840da87ff23d6042485d844f1b490c7611a95ee84733edc0ca8eb723764ae4a5f8e6101ba4f9a092c31d0252011c0b78ac7000608e409288af257104961d98003008e2b1c18e8239008e05bc09243e59b3a352c6be4125a98a11b406b8047006a095c09243b38006011c563846b04710eb67268f11033a3e7a1b5c3b317e90c76023831d032a05bc1a6c73709790c767fe8046824b1ee48af4047806a011c7c981251e9e0dac0c74047863a04940018046863b0d3418e436ba98a065c784434d824a2fb218ec125006a0c740c794c51e310c760018035024a545c0c880c70471049609281d58de604a460f41258006075409d80351f260c7415f834d2bc2042c2358c1f0dd604921a6c105298a59dc721431d8006075415f803502760daa0eac1d5057e00d4001834d06390dae11c9084869b3c4c0638663032a041409389e917b22eb477a431d977608e418e834d1d7e1eb21a6c7b921a50c7608296771b490afe96e8035800600d4afd8a0d0afe507c58d86ef254a0eec58c8b1f2c0a236c448942716290a7e37285ef0cd258149c388db064221f4a0583a0839337cc7098f9c806b00d42bf404797da04ea01ac53d039205c429b8047158e00d4001941f02760a7c15f831c853f04ec83f829f0e2a0c763dc9088853f3e440a68b1b0672414c17b8dc501c206d43ff88250656080c104900b28d63f820e4d41f02e2011c01a800303922b2c76f817d024e0ce4b7f82db187656dca4983c313f604ca0e4c7b91f7643240a68887032a375ca6280e11e4e245c0da845f0ffe42f48f58108808f2dc400181c9158e507c01a813b1f22011c15d837f074241c4b7a819f1e0d072601a80030c9e2c6c23582c3283e2c740e4829f07420dbc3b18b1e853f0dac60241c98c9a2e0a01ac03516e104762028d3a806b00d42bf405b887a590201ac05b032a53140b88537223600d4001941f023a11ac15f812582761ee41a68124823b000c01a911b283e016c0ca94c5023a072414f813b063a0e6c83b834d9e16067c7cb431d824e0e9466187b8853f0654093847113e107260018515072a04ec831411d8392047410bc3a115520e9a08ec00302ce446c01a941f06de04ec08e41c9a83e446c01a800303920e9c10b80468393507c001836f075a1ecc092cb1b024a2c7a01ac1d50afe016c0ca8105024e2dec02d85372236000c0e4803505661a14118837f290604ca01ac195006a54c458f82a3298a2c546578edf16361ee44d2941b163100d609981cd162a00d476f8b1b0f720e9c1d5836f06422c644a1894b0df62eaa01ad477199e00d404381dc83930654a62875d02ce000c16191c1115a08cc0e68c0507420eac1b781c916360d341dd811d163a1b8c3b28b150b7e222c8739361163d095e3838790808f04ec58e8ad9163e290c5428655008d08e658e8b070a9613ea09dcb1d15b20da452141258dee19ca02dc57f08a214dc29c875d02fa446c04e81670006507c44387ad183e12f49ea846b16361b241dd8737013e519c66682570452016c1b583a106de047658e8ad922062c7a02dc451089a03cc2388a930d4a174c02d82450d0e114c0be8167023a04ac9a996f502760e84186836f1aea34440928afb163e1bec3c281ab9dde06aa092cb1d15f624dc58a8b170eca140c3ce85e1293a34dc74d411d81e611c454986a51b1a049408e817d06de0e4418d8b1d163e2c5458b8a8503c61d943ce85e10f125424741412581e611c45498687023a05f4648824506de0e4411c831b03fa078c57d8b1f126e2a14281949d0f11016e079847115261a941228687089a114c54c805b02fa4d4cb7a813b07420c3468881251b2a2c5a092c1b51002207415893e71d2d016e079847115261a940be811d07220a7c11c81fd00b606d473f8d371f0d016e3fe87ff0fd2209402d411d86d6518a02dc391023a3a7c74383228007000c6d1812523f20642001cda3024a000c2528195063a375402d8105092244acafd92c32cb243940948ca10c5618b41f29049049e29146d280ed10ce120c66290ae863b016cafd912b032a0414961965919424394315862d07ca04a43b0863b1ed20c721f2c39527b6176c88283f72cee447a18ec105298a2914248912b07ca0e44a2c865f01da113c43384a90b063e94215831c895342ac86585b91fdd0f961d083e501da4a241bd967687cb0f940718bd7012a02c43ed881f06d9016eafd83fd25864394241805b07661894a0244a59b4647e4092448fac2a445a23cc259222d115610893ce82b72e147ef8bb7205d04960ad8125298a063a1b5c0f308e210ba0e5d0c91e4e132485e415b824a063c0c88da32256056c355839b29121ee409386eb1845056e09281911b4603cc895818f06d6026c22a81cb07421a7c06b815b271208c414c89d308e22aa2225cf37034a3b820e5cda3024a06441b581cb031d0c767d88ee11f563e9426494ea8397112c22a844f0136) (ReplayFast.packedGroup 6 0x3042c38883110246f4873917928122c8459786e72c151ea636c86c500220eecb3e474d802235a46138bc519a5099631c862704ca288c52240d199fa339c1398c46803b0074a6380d08a3f004466485b91a4903463a68a050f52147c068801107761eac5e8812113ad1ea6502851f003a034400883bb0f561d34745818f101e49a23a6c51f01a228142b387aa8a3f034436686c5003a06343a24081830237ea00ec0d1140a1b34362873f02c61d0411080812952100c07c801d01060984176c011077616cc5f38bf083eb52a40c4812f84d2047a040c5e501a228140b1873f00220eec366862f0c6e1b642d985b50d8a1d34a6885232d0e0204232838d0ab2301a08fc0111a4e35bc6158bc519ad034636d812f03ea147c068914305da00441dd85b71d822f4408f81db00f2275a068c12f03ea16dc62181f500220eec09787a9140a147c5f0873b1b02108c5e880d118e601ac00885b30b6a144449f96871a9e527c64d4c439d82077a5f0c3ab0a3f28140b1812f00220eec0fa8e8b0f5205f428881210142147a3d4c5e503eb159c097ca050a46144409781f50f6a1ecc2d985b5140a5a1c31786370ae2501c61e87a30afd166e31c862704c600441dd8d2119fa358466894c91fa904be50281f509561cfc36d9143080616dc09781df1c461ecca57412f80220eec50281f50e761cfc36d84ab228636042d985b529a25a1c3da87b3140a1cfc39d91ad08061c54008803f29da459469d80d9188632a40978ca51e62317a28fc139145107d650286cd0c5e189c36281f5188a1ab43a294a90a3e100c69d8be083eb189c502862f08063114356859b03ea166c50286cd0d8a31143a281630c4e18dc31c85170b26063c0ca82f704c61ef410e87a88b37311450286cd0d8a1d1420186270c5e1ab431c859b1a76333267fc24b049e304a666c26719e22f82622cc451409314e0a2813f18a5147e28f8a049973004401f8cb919fe3294a4e4cc78806166cb288567090532960a2814b18bd31b638a86cd0db21b6c3628d0518da370c68c4be18c72189c132801107763332502c6d30dae0ce43498cc70b6628142b391ee83cf310c0f38c148b1b32945f0858d148932b602a8053145132a61348cad0021306e0088c1b199236246924c1180ce32a40718c1099e316dc9ca4cc78d9a1b1466387b50d9a16cc3628743231611cc9414cc78f6a1d1a503ccf1140e081c6634c4380a2012c6214cad994a32b46088bc5197933c65038cf09a5f452ca0e83150e22572a688c5c31371343e197941c99bb0fcca9e4cdb9636279c2f089ea999b2f9cb868a44999715dca624cab8c5e189c5da86ac98f301ec03c95b098e731e4655814118e531e609f814b18f1284e24692cd142533169de93d127c111f6162847c998705040a58ee4984734ac6114c1f89b6307a658c9e5097d3246029845f1cf91e263c48d0e83ab07540d0819b1c0d1e4e3af835b0f25308e8cb857e983f100c6974b97972e307c70581a31da9307e0cc81971bd122b6456831898330c54a3481fa97eb3b0c0ce8dfe97db1e3c1d04bd79c7e3c0c0d18f4c82cb144c0b24bbf841a081c7eb4bbb8e260c6a5dbc69f28d52ece1028734975b40946e74bab956e1cdc6cf4b8d89160fdc1fe84f10d8232c213ec67104f92e161f583ef2151252e3828511129501c610580709707122c2614b7b875e0fa4a7483d095531b7427b4a99a1163f8c83c8733177d2a4e0a381411ce1146e83790510e2e41d21f1c5b307c5146628d85190121299e026804b1bd5180e3018f5e94cb087c0ec45f581be17d2509c48d097d276ea3e8b32816b198c05a49cb87ee4f224d2c5e710b925fe37b86e3100d205619c84fd102925e63228b8c8cdf014c02c8db68b6316c43378c5a92971bac3a441f78e2256eca7f83df03ed184633f8610903b1bac4f294408f5b1b8c59d46338bde18ca302c7030c0a1eb22ffc5ff1039250e371871886a30d44ad04937a29e284c4bc492b90f2233c9aa48c38dde155c95248adaaf60c7a36bc6cd0dad221e37f864d2545207e90c87690caa291240ec3d92b751f7e8898c188fb714942918a0a8fa7012c3ef47bd8c5e332c23247ad83e653fa225c6f322861b443a243b7ad0e43dc1db4125889604947cf4697812a09cc34b479d97ee456a08dc09502351e4601d92d12a351e26101820d20051cde55b80db1c310d9e10680df19b90b9e375944105b2284c1b341e1a16a0b9c0f0472f807600e46c146d78d8a1b6c36c88c28d9708740ec46a981523ba2321c6430d523c340d18e488d5306940d38df08d3f08c4a414697841a50da349c6c50d9a1d22339c20d1395193e071820d09d1033e067864f1f35197e8c48fbe8c9f033c79a81a71c21026604b80991afd17ce2f98f628c87380c7aa81a91d8d18ee7b1908d1bb2413475d90c121ae21c401c80e3029201441f5820f13b517ce8268dd91d7642342f9906a89d3093c27488708c5703fc4bf45f3aa364d8c4384417847a105a225c125089516fe7268f5703463c4229cc40117d512a61f583f32129129649587bc893f013c0258e2484e309c4100948487670ecc0cd96e487673d5c0d08e04824b04941d94491857654c21d9c49f1d910afe07c86a910cd08e668e8259005a55020eacf391c32069c7d1409f8d32027a092c19b032e3c42089c199032e)) (q (ReplayFast.packedGroup 6 0x4fc1de8c89075e2cfc6a740a18782028464f81991899030e040807f000e007400883bb196e179406184231d164c7c1e08c9901a2065c64140d1898e001c0088b3f29d63522061c007010217940ae80c30b6e16d408a80d1024204a401b859b017a077a08ac0070f563592068c007184a004404085e502ba030c6b083f1196e019c03f803f19fa0344a548d130296045404382131f42339c343804f0ce6348208ac0070bca189c2db85b503ba076c0918a1881a3001c00883bb29920992061c007196e019c00e85b3175e182c08a840701861a1c5ef8beb03fa087c689814b023e11ac068411f800e00441f48d49291e113c59f912881a3001c673804f19fa004401f91e924ee0914511938901a1030e00e85ec80ff01fc040862f00b218dc029859308c90306670801d18f2016402b8055000e16cc6b08ce71a921f9468840ad803a16cc4d1899b0bc2265a03fc0c30102030405685a30c4e18bc356856b080627c436686db0b6616dc0ab807e815b11a42d185930c6e1b6400380110b6a1b142869637015a10ac61585ad0f7902b600e80ad2bfd030e00e85b308e6182a060c0810b460032056c01d0b662e245c58d1f1721020636980070dad00366b28007800e0034040839d298d0206003800d0102167400e807b030a31e402c80570c5e189c2b393c90d5a0e6417782ec81031ea4006c0070ac2007463c8059235a0154035807700ea01e403d86390db6189c2db800d0ace156404085710f561a1c05681810c6a099c88281db072231cc10c40ad995a001a040c05500a632fc645819d189d00862b38570801b001c02a8053051205fc51440078ad2020436680070ac200743178d6b0d560032003c007030a008404086390db6189c2db8267015a0cf431c862704ce203a056c01d183a0302010c189000f008400380c3015a0e641cf811e815b0084003801d00220eec36c86c5175e59f2010c0810c72189c0618267015a008460b874d1835030e0c3800781860204003818d025e0bbc134880e825f0204003839b1ad5047e177812e8187020400381810186047c07882890ace4e24ac5802b058a4634abb8a28823f16dc9b985a10db60bcc00e81ed1ad1030e00382c30ac202048718007003a1b343178d6b001b4b543dc4007802200fc31c8627015a047c1338c110042030c60b8c1b19fe291400683f109ea0cec2dc86871826316415881451032001ca4e400d99fe33546358c29040e00340a293ad1925047e05680810ac21b3436c86db0da61b1408f91431b02075c01082e905ea09140478181017a37ec1448b3f235a30549ec86871971075e04086390c4e098c0c084432712312208fc0f30512100c21740ad815a007460e4115803a075a056cd6b010302040568185030e0e7c1cc82ef04d2063408f40ad810207d408a818902fe079c1ca86cd0c6e18e42da845313fa02b4081879c83cf063409794b312de09da08ac1f50102063400e8bc7022a1aac1ca81ed197a34d422981a1189904560fa808105de2f1c0c6858d031a0bbc5e3844d235a079c00e862f0302110c08a85a703da516cac5802b29be0a220fac081031a0e6c0fa80810ad60a22349c02b2b15045636c86db022a028451445a7997a345c66a8c6b193e019c65282090f21168600e8baf05111636a40811e8ad703e42018c00867700742d98a451a3e29d4539427788a627f210cc6390c4e099c008803f0776305c5038c1b19fe29148f48051242d0206040817f0312114c09089fc82bf00742d9860b176a10c2061c6390c4e098c00883bb0b1902062b482890ac2007436686d90db61b4c362808102f6061c60f845313fd02061448561003a307c06180211c4602f404040218db616dc01081de81870a24a478561003a057c60f949f00d6189c10c84030d0e030c8d68011007e18e41318277031632a460b853518a6306c67f87a523d215fc0fe84750a26024213bc18108a628a20afc01d0ac20a2406187b91362057a061c3ab0432189c31786ad0512158431c827719e2388c8c880c31f4109de313863904c6047c313862f0d5a100c9ec4219851200742d9840717be0bc41d5415f97da1ee2060c01d0b66182c6558430804333c48a1401d80220eec313801d004201ec03a8a05018209dc2d3821902bd09de0608a050042007400883bb0c6e189c3ba85a50432111c13b817722d20cec1b2cffb200e47ec2a6898e8677086413b81292902008490f8a050c721b6c00e817706ca01cc06086270eea34846128cd111ca094448342778182179210cc01d0182060c2f240c1940a0084060873f298d030601094c7003a061c50289770732189c01080790c7216dc13381db023d020e3d985708043086401080c1003a03dc20185a50c4e00441dd80830306057e3d98dec810703042f240218182057c00e821902c203dc20185a50c4e1ba400883bb0d9a1b140418745004237b40c18c6c8183007436686c504320584060839f010503060af801d030a16dc36d9143030e52040ef8bdd043213f42d0854504ee1cec60b8c1b06761ecc060433ba8a615ac877427782be007410c81610d9a189c36287770e8a0084663421982be007436686db0d8a1d1c349827704320e5c19d415f803a03dc0af84030685057e00e815f01ee21841ce9232867b076c19e81de901f1d3469140c1803a06bc2d9813b0f46) (q (ReplayFast.packedGroup 6 0x1a7e0998e170d3d22fe49288bf06120e8a45fc925204e341c08181531262513c8a6818308de06141868dbb208e400c3c4804f117e38cc2278453091613c245fd04b01b6238445f904c91c3053c683801311c124c61d189258206054c683818520960be4826810d2086060c6dd94c5098e0c048a6805503720014820842b16f6218468448fd880a2faa478c2110e6923960bb8e9c91ab06bc46a8e0f11c7114c82648d591aa4132470c005208123560d784531c66068481e82fd0755234e1868788917f0fac22690429173114c719489da98a0c1417c84b109aa0ac23a5c74b22ce2c6a102c203040a41b2447c89d05be46e41c991b901f208d4447821b018e119c04885672531227611a80c724e9221e2b389fb17b121b6288968490c7101cb2a8090909f148428e89f08f2b1a0486e879525ad20761b48a30903315d4407c0bb0ff315842d5445788ae16d23f2c5e70bbe2d7a3dfd193250e27c23dec96916211eae3798c3726811ea61d283ab06de47da279c05509e51e76340944c8f27595410f818302651e46a6293308a3f1d7420d851e8f0f1e1c99294f915d51e1e3bb8a0d0f0e1bbc99287c115e11e1e3c385012d5a4c9457647878dde15a499284250ef907deadd805903ed1dde9928ae68c4315243104775a2f250223a6c48b05611d1e2d785ef0f0d161e43c87c310c652442c3819723a91cde2f7942e8e4f0cbc697472387360e647bb471b8e2253fa37cd32514fd10f69928a86885310a487042a18ce60a8221bc43d086e0ba2374c6e325091b7e6438d311975197e32f8f628da71b4c85146db8d920c5a176c65d05d91b6632a865314a91b5e2ee85e72d511aee11793230d76316a369d28922bd1b36ae9915e800f001c3c94695800e1a52362c00718451ae6003881c8d5b001c49b42e7800e0b9a0f0c00703c119ce003952080b7001c02d409f800e027a327c0070e4507a600381e88c83001c393448f800e123a31cc007153518de0038bd28c5f001c7874627800e549a22dc00708b51826003889c8bdb001c68545eb800e343226bc00709ad029e00380a68bcb001c64245cd800e31922e5c0071261171600388d28b73001c45f45b7800e23822dac0072c2911be003846e8b67001c43645ad800e5bfa2d3c00722dd168600386088b3b001ca73459b800e571a2c6c00722c5150e0038ef28a3f001ca334293800e0a4a002c007000913d600391c68517001c14544e9800e540a273c0070ff11166003845889a7001ca774447800e17321f8c00728bd0f0600384e68767001c9eb436b800e500a19ec00727850cee00388d48653001c45c42f3800e172a178c00723010bbe00384d285db001c89e42e9800e1902158c0070dbd0abe3239644851323c48fe42778cd24612134c3af07a1099e357960a84cb1b8c4434263800e4a4ca934219ad3a213a103c1a11df507d6a6284a683db0dd41bb8a9683cf0b4418d41d78dce2bb20eac4090c8e1d44b058c7b25da23320c4c6f90311063689c9178806b00d474041898cce17120afd3cd15b904be567837116d9048e37b871a823f047c1d98f37034e385208fc3b31f3d04561b781d481a311ac1b540c38b0229a2060c6dd0a8502f62018b8c81670c845d640ad815e1cda008c1410021028636789248127152c8be91cb0d5e102435a95cf0a5502061ce8df480ff192435c406b8072238a033cbf7225d012653b8a6c803b195447e401184060ca2006c2092bc5001e36286270c6e00441dd80070092007403f85e5001a05dc0c1877d22d2111c1b2401d800e007402485b70bca318c09481832902077c229880e803b0124040800d000e00442f28183003a10ac1788c2a803b001c00883bb0c6e189c03f80490bca060c22386c50efa04a461e84fb001b01240038081003a35840498687001a01ac0bb818300ce3262049c007009200441dd86370c4e00340358183088e43ba035c0070bc900760248007003a16cc3058baf080e1a1c67e8bdf0bca344c0bb81831a4232643278c2480cf0e7c0038c251a4233f427a80e309d10126003801d00220eec2d985b700fe019c03c805700b231e40248cb717fa32f44f589f9172a076c8718a150a9a3b044cd404980ce0154035801d18f2016402b804900f201fc0038011077616cc2db80a119b6024c2118e8b1d8217ac0ed81b11935024e04980670142014c02a8011015a10ac0598c0d033a3022059c00700ce024c03f85e500ee01d403c807b1bc205f4871916906c9024e033807f003a030404984c71fb10286033801d18f201546448053033a3132049c01d18f201648d6805500d6015c0248007002200fc6418ce71a92358409f8205075e170c67187be80cf001c00883bb00ce2f444eb81210bc9019e0498007187a030c03386270d8a02843be80d08143030c03f80070bca04a461e86270d8a0282049c0b300fe030c03380070bca04a461e85dd17ba520404940b3800e01fc06180670bca16dc2da8121006e04a461e85dd0c4e1b1405e877d17ba024c05980d1803a16cc2a6854717aa25445e740b38d8a001c31380a18efa13ea049c5b703be1b1400386270efa04ec28f8bc080cf030c040807f000e007400885b70b6a179498f815f197a019c090803701260284614842b01661f5c42280d11ade35a43d5948f09b6340c8d6949f055e004a068c01100da) (ReplayFast.packedGroup 6 0xf3643b88db184214aa1dfc5af070a2ce43cf8b3b0f5e2ccc334864905ca2c3c204875510b621f4af2963108661a3c114887514950ece1c292c316710e161728b0f07660e14418877110f223440b491e70c3259b429643b385ca2c3c2a491be870b0b945878169070a4d1459d4385870a0da452582e5161e10943d28b330c8e0ecc54693232d261acc21a43b38eb622c411885b72b1d0e161728b0f070a21640b48b3b07660b945878b1b0a921d843438b2b0f7223148b5911d29220d44580836f2a590e161728b0f0f4e216459d42e585ca43d458d42e585ca2ce4212894d0b020e14579854d0ca649c42ac857b0aee2cec3dc8b711602310436281670dfe2b8411483750f0a4c2446b86b32ab10ece3d28b32870b4994172894d0b0230d457083850af61ee21c2c41505ca2ce43ae8425129a1e9459d837521c2059c31791410852292a172c55d084a4392171d33322f22a341c28b2c84d33e94728819d1e2d080618888be83ff1564a99817709790746090914c828b1c4c63e85a0828753e405cc569017104fe7d18fc71eb102e6377877d0ef24b0c32c80b90a1e04fc8778190827f1bbc3be86590c5a18943ac83b28113468499f808917d502e6377929701721df432c92c3032203dc66741018916243205cc6ef0efa1964a4440b79e12065c7c940ada36a0f8a04cc0d5017e105a035c5670211004672380ad1c3201ac0bc80111c7a01541c78f1480d702b470c80591cae015c71380551bf2009c03c93c71afe00e405c8177030a381c7328099020201ac72983e9075e10ac09f83bd108221143dd87d7037e02dc9e08e20827f35fc0568e1901720614732806b1ca610ac0bb8e070132004471e80571c4e0b943308e2080d701546fc80ad1c3202e40bb8e071afe004471e80591cae015c71393c709ee12bc72f814307320fdc127806a817335fc6ef814500aa37e402b8e271bbe04fc71080ad1c32004471e8027005201e403d86750fda1f640ed83c9048a108c05c80e303a1051602a8df900ae389c6bf813f015a051470c41d187320fda0a2c0591cae394c1f480551bf204f400886750fce1fb43f8884d108e210c0a28e5f099233142858269284a0efa0a2c0591cae0ebc1f480551bf2004471e80571c4e01dc2d283cd29f62354735413f84a20742072ccfb023102b605688e500aa37e402b8e2700ee01e40728e53027e05146ef81d1048a35020a2c0551bf205f43f7413f81ca394c02b8e2703fe00f402a8df9027e016472b93c71afe2adc12881d11bbe12d427b84af1cca397c264858322a1039602b8e2703fe00f402a8df9027e016472b93c707d203946bf8ab704a226043e381d1085647946ef8e65296e05fc70340e581ca377c0be81af00aa3972072c0571c4e01546fc80591cae01dc03a807900f607441228de1084623e2056c0591cae015c71380551bf201dc03a807900f604a46ef80ad156e03941fb82011c4207441228d41028a3782100c0591cae01546fc8077004601e412c8d1d1a82051621188f91ca502b602a8df90252377c33a87ed0fd200ec09f81af002238f402c8e5700ae389c9e38bb31cd602b471082e309021f1c02b8e2704020fdc0088e3d00b2395c01393731afe05149c587411cbd120602c8e5700ee01e462883e907d6394c72f8481067902b602a8df90252377c33a87ed101200ec09f80591cae015c713807700f24f1c0ff8fc923b235fc1f495191ca5004602a8df9002202b44708dde89ef0fa41f58e53095e397a056c1290022015c02a8e27040637e40a0832100b2395c49783150e26122c27b84af0956394c73283e9109235fc67980e3015a0e4c1fb484980aa060c7de47ef832e381a3a2c7150655004602a8df900b2395c73484c91cbe131c03b8593245e1c5402a8df900b2395c2648e5f0642015c383831b05b21b243a282d11cd2050471380750046009c6288593002211247d08695243e38840df87ef0f9e35441368243048a38aa3f7c20302822084195401180b2395c02a8df90992397c03b84c71cd2164c917871500ae389c21188d51c7a050410180111ca60fa41d783bd248a2122008c077245e1c5402b8e2700aa37e42578ddf0cea1fbc414801091cb487c71048e390460c8a470d36917c5235626384c91cbe234e3a0922e828b07f40a282011c7a0fdc20280f900fa0e347bb414587d6080c9e380ad1c32051479846c384061b0a45cc191096e062a1fbc8d51efe0fdc3ee88e31f9d1f7682688b911aa3dfc47288d51efe0fdc77b81a9225a409c0a088d320961f74226904302321fb40bc87d9007623547bf83f71dee05046dd809501b61cac66f950511e2108c12285552082262c82747dd91aa1f747bf48d391aa23ea135c26b152922fe184846e90e7053443947dd87ee3bdc08080fd11ca3d121fbc0f7117e3a740a988d302f217c40bd8dbb1c66412c06d88e107ce100c1fe83f7208e410482181490fb9238602a8091085e07f469b902691a722fc74e88d30292051c823902708062492469c8bf1d3a3d1407f815300aa234c8138cb5209e249420188e0924b03dc02a842e91c3411c1f98e9d011e0ff41fb9041208604643f387ed109a211c1df96b711c2131c429c8530bc209a2470c13900620cbc0ee48d39e8a23843f78829117e234c74e48e1917e4eac74e48d3828e0c841d188d30645)))) (q (q (ReplayFast.packedGroup 6 0x1c04181e7085227d4235835e83b7001c0ed87b303ce076c21489f500ea01ec241835f86be2834517435f83ce28743238a090dce5a5c2ef88a7114a215c8de85bb24324b04b3883bb0a8a278c1b09325281e29f20edc1e7144e27d4003802700a6015403c83330d561ebc51786e308d626ac92d854d119a2314467885b22d61f0c2c48585035e14044e2857713c626a4204939b131214bc057831d1da606640ed89c712150cce0f3800700ea01ec5c9848283cf001c02c80250046014c02a852b0f4e1e941af897d0f1e05d427c4007800e10d40dd8059004a008c02980550aea1e6c4be837d02ea2ea2040c70703cd00860bb9532800f10d4aec80210cf601d403c807b000e48d404084832ce6285450d89c301760ccc500408180b2014c4be9235000e11acafd8053002201544d389f3138627741b292671e4e45ac0ce91e0800f48d404089b30cf627ac02c805300f201ec4be89c9000e47ec23589ef0176279c199c60f0bbe1642003c05900a625f434089b30cf627ac03b8057004a008c02a81cb233a48bc05d872921a627bc3cb84490d36243c0038174810348d404085a50b6219ec4dc805900a601e403d897d08d626bc30983330a9243522d8c0810b61169604085a50b631ddc2a686530b3516963758701010219ec03c807b08d626f405d927a81030164029808112fa01547938059217a13242c28883237a4b0403b8053002201d403c807b139a1614441919b03465242040c761098e01dc2a48081245e02ec8bf857b06ca11ac4ea40818a92016402a85a51e363c842c196fd0a02020477245a58a921d842d284c9219a19ec02c805700f201ec2bd836513a211ac30790ce8b4b016402a90b90b061404860928b010315ec4ec87010dd6020462e41cb80b201540e5414589fa18c40a245a182821b0a2cdc0530022015c02a901b1e4e457448b890f033a0e4c0bc88c707ee046c6eb459180b2015c02a90c3219e1324551452b8e1a0e1c29541e780ae01540f3458d845616c22afc9d9134645f48bc87850dea1642295c2d92429147e99289348a1b015c02995f689f3129c1ce8bf689ef43f487f86d9261112d602c80550da22aa224dc40911911206992807e886b4c944ad442980b2015c50b867d260110963d88a2e882f016402b867d2a910cce4de85e71381079e19981e687c746842bf429f8c8a0a7a1dfc50d09e509d61dd827487671bdca1e94708713161c46743858bba21b219fc411067d0dee3729325164d0d860638e6c86bf014c02c934f0ae10cfe33182e885c7000c0bb8aca83eb07d40c742e1883649c43ae955f0852016a03fc06b05c22ce2035c06b05c643d4587406b86be2a3419f8b3305c62c3c03f8ae1084a01ac59d866906ea007452582310b1901ae035925e86bf0b8c587835f15e60d84b6f8b3a86c32c6c1718b0f00fe2b841b9933311ae44448de925b0d6615648cf841b13690d7e19f8b330cd60b8c587807f15c201ac2ad835f14961e54afa8b3b16021bfcb5982e3161e2ccc323894d11b621f434782a3085246421afc2e3161e156c03f8ae100d632cc3ca8b3a867f0b8c58795d916762c6c03f8ae1084a25341ba833f151a19e428f8a4b06d2450435f8167118a126c9b6854d15e50cfe58d807f15c20b8c58795d9167601ac4a68cb32666292c46b833f237a2bcc92d86af0d661564b80910f24e2059c5b842e385c62cec035931685c701fc57082e315922c6a171c2e3151a01fc570806b03760dfc97f8c3f14950b8e03f8ae100d625346598671149606ec1718af30abe2c042b991d285c706ec0638563024e048423b888680ff372c212806b00fe13e459c894d18162c3c1af8b3b05c645f4579816f02d616040dd83bf06c22b0ca7a837905be42946488f7686c31094035807f09f22ce41af8b3b129a302c58782e322fa2bcc23d8b330cd2223c525865511b621f40b78361115e4ae434782a515190d862b0807e86bf5bbc03f42e5a496152c495407f80d601fc54682e506be2cea172d1e316362ce403f8a8d23ba470c58781670a9241cc171407f929a01fc6208b0e80ff2c6c035807f22da2cea03fc671077e0b8459c90fb11ae46f42a4807e80d725340358a4b070a2b844478af305ca0d84b2d8b3885cb2cec3cf8b3b167201ac525838515c20b94587894d06fa43e40b3888f15e64b8c5924361870a2b841728b0f22fa0b8a035c06b16660e1457082e5161e10944a687af0f6e1e9459c8b1b167619542a48609151a19c4b7987c480d71a1c1d9806b0f720b86212889680d70e145708425129a01ac2cd838918ae570a035c37b070a2b840358879119e46cc59c807fa5822c92035ca8d054a0b9458783b3163608ac335807f15e60dec1c28ae10ebe10944a6837d05be1a04208952d05d22c0405d82412922059c1b086c905c201aa1d9c7a706f62cec1c28ae105ca2c3c3d88b392de645da1bdc2e5161e10942a2837b0a92439459c437b870a2b841bd82a507650dee1c28ae116361e9c59d82e5161e1ec459c83bf0a962bcc3258425129a0b8c46d881710fa15942ee8b250bbe2cb41bd8a8d11260f360f1871a86f70dec3089272877f0ddc1d9d35b15190e161728b0f070a2ce41df83b315e6151c1e643bf870a2ce41df83cd8f622c6a1dfc2e5161e0ecc5798409070a2ce43cf87af16762ccc1e683bf1649) (ReplayFast.packedGroup 6 0x8c03986491c024bbc4d340778046015c029807586fe0a5a014c66921d500969ad8023800e00442348075004600940498920804b00940118075002211a42398027000e24744cf83770a962662012c167002206ec029805500f2303a011c07500ee191c0038669004e1bfc8e588db10fa1a3c00880230a7e24541528ffd11e5008e00881bb004a008c0298055005205d45d480798b32397203bc01108e643d44ea407580e6001c48f8671004e1bfc1bb917b11ae01d44c2911111b600442398a1b08d2269c32486bb21ea277203ad19b002211a403989a7004e14fc4ee84092de65172013c073002206ec0298055004e167c2cc81db2251009e00881bb00a601548af802700e6270c008800708e611a42b78777137a024c4d74073a9f20042014d0f5002302040298055004e0044003877f0afe01cc1ba8079068e01dc03d80750c6a16fc5d4838f0726050c0148a0d0e2a015c5648169138638144ce8f3d1d923d0c7a482cd10250206008851e80e7050c0088029141a009c003877f00ea15fc040814512da2614039854928ae0d7c041870706721b842b39132828b00a402b88aa8103009c02b88ab12cd00460148011010224ea008c011028a15642468173264a001c01481e7028a004423581cb11b621f44a486470052079c4a296971281072e3bf96010ee905ce01486eb00ee01d403c85710f6605cc2a68929025239ba0b9c0070dfe072c2cd84fd0c2e5c2a008c0070052079c5068a15028a45e446d887d08361d74a9a816702e6261400887b31436280402cc6452d2d004698780530022001c1ba917911ba1f0c46b911111b220b437f8a0d00b2015c02a84fd0b1606bc0ce8de71e362a8c26785c30e821af44198357123e08a430d822d2cc61a543468900828b00a40138081125d00a60138077245e00a40a2941f125d051600380270052270437b823b13861b8c4d9877f135e152495892fb0b12059c0d7857f084900a60148143a64a24ea014c02904762884035d32500d500a600386ff004e01dc917877f00ea016402b807900f6140401492710ab2507c2288143028a120c96187b90c2a175c8678944828b009c03b922f283e547423589550a9a24a20a1c00700a601542c28e591e3a220487381a90f0900a628080070dfe00a42c2970b1106220430e86710cd2466c87388990f0a24544ea836f0a1900a62a28029258657ec2b8402980521404003807700ea01e403d836508d62754b5689cc8053001c01385490a8e00a41b2846b0a02001c50d96ad140100a69618786804f016402a83fb000e1dfc02b8143035e06ec11d80270052051427e857707c611ac1b281d90b122204873917913a213644cd41458aee015c003877f028606ec02c805511ea12d40a28029004e08ec0d7846b06ca07642c4888121ce45e499989190e260dfc90a41d99392264c8ca89ea8053050c0dd823b13e6009c0d7802911ba1f0c2c4857708d60d920a2d30707c500a60039179082e2852013c143037608ec003877f00ea0164013805500f201ec2418451089200a436486f311ea051417892b903b20b248858dcb05d205e42aa890685d3050c03d845100ea06ec2248483028a0bc403c80290d924ae416480270de60764afa8dcb02f20bb42aa88f30a9223da0a2c05500521b2403a8143037601ec24195f500ee015c02980790c6a0ba478a838f177500a60a181bb264a24ec0298143037608ec003807900ee01ec03a84832bea0bbc31a805505d23b3419983592d3223743e1848b1e2a0e4c0d78023005205142c5435993de27542a48a1a8667050c0dd805305d201e403b807b00ea120cafa863500aa0cca177c2ef1b950cce2b3890e85df1d7c03a807b028606ec224848302ee05ec24584bf17060bbc1ae805a85db014c008817b02f2015c02a8dd72112406c8ae811b07261f72174c14303760ba411dc07500f610d20a1c23b2586050c2b982ed05d3001c3bf89030f71050e03a8451089208ec0a180232bea00940ba82f10ebe014c02a82e91eee0d6c1ac85eb05de12c4b7842e985da01d422884490476050c01195f5004a05d4178875f00b2015403c88f5096a4ae416483a706b60ba402d8441252d0bb6235823b8ae6050c0b3800700ae009401180530ae20ccc2bb91a1089210a40ba836504760bb448183bf13ba28844d3922909350efe1df89d90f4228421dfc6f70dc613dc97d83771229050e029805502860efc72e41438aee1124228814312061d840298055094e0dbc003877f1cba1ee4235855f06ca1bdc371876321fa186432a8653131e23b48f382ed12bd050e003877f0aee015c1f1805300aa129c1b78903028627cc4ee8a151442187c33686fd1cba21e43dc83910d4a11ac5cb89a706ca1024297970b26de1c5c0cc81971bed10a63d78428886b1bbc3e092bf090510a692886ef0f8215c2212c05300aa2ea21dfc5a30b3213ca1afc05900aa4334b7e90c0817302e45b841e78cfa079a199c6770ae1079e02c80572601076e23481db03ce0efc87a89ae83cf152c1df877683b70efc4e1408380b2015479190bb09924312003c05300aa001c04185990b3e16a40f381db2251079e234808283b7079c00380831356076c4f1854b0849076e87a80838106076c235833283b701640ed81e70106289c4fa80550ae226ac337841b13c6188c1fd89c48107)) (q (ReplayFast.packedGroup 6 0x53140c284c70025082e01f90570056054c106821109da40da009d08921060fac02880af0072415c0a789a100264d7c3eb907b2baa52d407b825d00f2087c2aa41e1807e415c0158153171e53f40bb84eb21063aac83e803b00a20fac0bc8dc90be2391c06d80f718fe07f41088023080a423a01fc02b071e41dc2298e47007e069c7a9403f88a6391c0158d290b8a054ca6c8b8f29fa05dc0bc84eb0602420c755907d201e05241f58dc901b61cbc3608d2907320cd413883f70bea09140f0402b9f2e082c01590830b0642242c0803f047214d440d83810afd08e67cb8f5303321732015cf970bae34a40ab94fd1ea60afc89f845f1d56537ca6c907d006200ac028823920ae066c00690771fca0c34339848912c61e2484783ed09c50afea7e82bf1ea508e6a7e8f5304723e5a15fce4703323e5a105c03f298a3e5c2eb820a8473066c17e907684173aac9f38f96807f3e5c2eb84c709b613ac841907d029a01441f5803f1d5600ec10582391b920afc9f19150857f420c1f580511f2e05342c0858321120ebc22982bf1c8e108c21d872b20f61f5c42283bc875f114c26942bfa0ae3aac01d9083057e423caea821126bd08e626d908309d641f47cb85d70472160c22990891c8e06040cc8f528473420c1f58f97029a131c434420b807e3aac26d908309d641f41f58f97029a131c1058509170e219400b9334841734a42e286f3075e055401f8eab09b6420c275907d07d601447cb85d70b0603cc84481db088606048478f5301fe082c1fb820f2cad082e0aa80f303b6423c755823904163f92276c07b211d0ebe7cb803f1a5217140ca86c903160bf408583af20ee068472343af8a6a59dc882935b0c5a16e41d3403f89b6420c275907d09da131c7cb85d71a5200fc29c85cb1b92171425c84b720f642241d7842b09dd172e2768f970bae00fc29c82fd02fa41dc0cd8f52807f34a401f803920f63724002817d1ea6066c18490768a73415c26d908309d641f41f580511f2e053427284c71a5214e48a885832112172c25b867320ed172e7cb81a10b9914e60a881031a52080c104900f1fca54942e544d39c8e3e5c82b83f7015e0664831908d1ea6042ca6f908309a6403c34b82450aaa14e483e810d0116054485a453984e608340a583eb0fa5134e7cb81a1061a41da12ec1b700f5050e82b88091b9200e407b83f701c6083447891d9211e0fa41f5907b210605840a18539043e403c7f2855526e9095612a825d09a517ae7238453211917a606d85cc8baf03742e6c4531c8d09c60278399071e0fdc2aa827120ed171ea4493d909750ef61d783e907790236343808c887f10fc1fe80f32a8d16fe04d84888b77088c03c45b79d5a39e40d28e748b63535460345af8dd617149154263a5e2098a133c8cd11b6099c8e544e189c21c1c91745a59b1e35fc0ce8d9e89e74ff411e84f2803b0dd400e440d881a103c3dd459b862a4a4c18b452f848205bc1b14383a6521e7c2978383224e2daa297c7150706166c3cf9328870726442d283832c4a2d121c1d3290f4a15342d286530b5e58941c1912716921b8c97485d9119a232c4628add10b621bc8b585e90af62d0c2049253086614bc05781670a6213ca2d7c5a52c4a2d1a2d2c5af224e131cb6f806b0b4916be4c892572dbe2d3c2d4c50125d21534927406b8dc601aa2d2cb4924aa2d4a2cdc9912dbe2d545b58b5b2c4a188c5a545918afa02b22c5c5d90c1a2b722c2c7df09ed127624e807e8a8304cc9e581790a8115d6ac881908417082c271457186ea5a621eac6c70d820f54278456f80ea20ea2b5d1210266084c18a455f880a516a29fc71303d10ece3c8898c83cb0cbcafc83150e2653120c4c6fd06e64d9c46d887d105e191c37185e70312171cac483b3128e079415483eb18fd125eae686bd06ea4bca198c64b06ea1a32131c6f30ebe4d046e58379092e0cc411f82630e4d110622088948a5747249bb91788a3f1afcb5d45198dee4cec9bb871e8a1b36d47be80e31b3913e60ab822889af055c26b44f78ce25a8a279d0db2ad20f7c0ec44cf8546591a171c5af0c9a5a52003c00705c50b8600382e08997001c43144bf800e1efa25ac007109d12c6003888e8937001c4434497800e1eaa23fc0070ad511f6003847c8883001c65a4435800e32c2217c0070c0510a60038518884b001c35c4421800e1f6a20bc0070d590b9e00382e68213001c0844003800e000a1fdc007085d0efe0038bd886cb001c31c40c1800e03021afc00708410b5e00382d686b3001c4db4343800e2e8a199c0071cf90bc6003878c85df001c69642ed800e132a174c0070e9d08ee00385cc8453001c3b941e7800e24e20edc00710c107660038c3a8397001c61c4173800e30da0a2c00708fd050e00394f08123001c6004083800e2b1a040c007145901ee0038a1e80f3001c8ed4077800e283a03ac007092d01ce0038a0a80af001c4fd4055800e27c2029c00713d900de00389e8804f001c4f24025800e00da011c007012100461a18007802201cc03a8025000e11cc50d400780ea008c00881bb000e015c029805500ee143414b84a712f60acc0b38375120222843b888df004d01de1bf8022804f001c9ac802680eb008c0298057000e009c37f80770c8e00a4151807480ef001c01386ff00f200a4151807680f3) (q (ReplayFast.packedGroup 6 0x4b0c5769647285e239c2ee93cd091d08b6b56834509fa0eec46140b9811215a42ab837526c2235c88888d910de4c943bf875916462924377848d01721b94116816706ae0b2c88782b115fe1c44a3e91c88ad34c942b486ef0f822c622b4c5690112596496186ef0aae4c9458a95fd0bde165c2d78857114e59122d7c5ef0dee58bc30388bc8b2f122c4608afa8a270dfc1384089a64a5b6ca7c8b1f2db64c9459493252db6596c52785af0aae165c39096db264a53e457287570ad21bbc3438423141a08b42dc942707760224582862316263f1446140898c921a1c88792971626144c287840901121bc43a345b98bde215c44888a7117a319c42e865b15222cc48da8b048b5f588c99296db166d165e96196db0bf9161e87385708aaf283424045399fb63fc438b8ff889df0da400944ed8f4e06ec40c44e38a2e126a270c6eb0c821c1c3278748847f4a5c001413f8c7e090411f8342822b045409f44db833a388214ec3ef19e502e62ab80b92a2d0a4e46588d9255d029e11e80a705260a72269c2db2ac512fe14b902d053112a61ce801289371ed43fc449982fe000a24bcebb2a1241aa247c49d13b5122637582b109421d22231ca710faa28ac5ce445b959e2ae45528aad24ae2b4221dc15d058a08a220ec5130a1e0152209d64d1e1910466bd8d8b033a36621edc7b900250f6646783bf8df614042c343bd845a0da40b491250c420d5443c86b3119e1dba1dcd125118a45ac31043a58d6e235c888861f10f2125a1d1d4c526a6062a0efc1df044d0cee33b833a873f1ecc19c870701ea0eac176924081bf0e7c06f872c873f38a40718d78872712641dc41db81e6076a07ec0fd27e90dae1b7827086cf0e34391405b8822016a0f3c0c703cd06ae23181aa857f1b945d8428d882650b2138c3a3008a0e9212ec133153108ee72590a283cf159c1df41ab81d6116a0c6c6eb047504de2918525004503d619c87b30e0e12fa022c39f262e0e64022839305aa1fd407a81b7004608e409b839307320e7c99280450fea06dc0d580f500460c540c68f15030a534c1ec87112b760c640f385bb194106ae1cf83930732011415f8314831b018c18a828d01ea3c5414294d301ae19f420e848f09120daa09bc17702f62d9a031c2df26b63062022d32500c6011407a81bb02a60e7c0098271077a0e641c982a3170206ac4018375056e0aec376825d0062040c087954106ce04dc1ed857f0bba273c96490db17e6063456e43db821e2e0409b93cd0afe2b7496486fd17e600a212ec153289e03d4151922b04ba273c86d860a84bb4f3456e90df22f21f9489c41ab82a6416c85281ab0206531489f810d098e427403d90a7095208443f041ab9eb2416c757836b01fe4fd4a3582032025018e99282b307b601141cf8271077a0e641c9806308760ebc2a283bd07260e7c69c8153073206ac85294c509b616bc12e807e8877151424d843b1eb22cf40b4854d16262fec57b449b96de15342a48b4121c22d5a031c24500c6126c21d43db808a06ec1cf801304e20ef41cc8393264a04ec12282b307b62c7c24dc3af00c7416c8508f59030a061c7578dcd2a36578c3f687d900c50f6e0dd80450946054c02b82b30a8a06ec1cf83bd07320e4c0d594c5075e143c9158b1b04bb01ec12e41ab85660e641c9839f032609641d7836a808b054c1de8399072605dc99881ab05660af402b81532526126c0a99293171e01148748f12808b03d40bd817902ee07ec1ed850f05ea12f402285bb0ba5126e0bd817703da0c5c36e8b6689130ebc21dcb7f15c906ae0a98177266205ec0bc85f125260e7c0098271077a0e641c98b81035607b418b86dd05b65504244880308763abc8098fe91b9a55bc0df880a89132d9c03941ab873e004c13883bd01ea054c0bb9331170205e42f8816702560e641c981af05463a34a3583e708760aec0fc81ab2ade1bb41ba864b091106ae0d58b8089132b7437e80288357291c51d917906ea06aa21dcce5278e200c757905b1fd255bc7278147041228c406694dc877b054c07a839907260b7c6e5935b2aa20b645c79293062e085474695df2bd207ea1d7c37506ee1be21b5ceaf20b63fa40068f5886cf3d8c75d906b001a3fda15fc2851e2909c61cf8bcc84bb416c84e8717214d08e636386d50dba1b3c24585e5063107b636086da825f07b4097420b8cd6199c5624143818e04ccaca83fd00ad0176063849a807f101c5f5401380ba00fc84180131e164234264820a807f00fc0dd802b805608e47a9402b8056131c02ec0131e1601744708eaa8057100c0098f0b00ba3aac07e813d00760134846802b02c2460c07b817902f6008c6e4825d002207f408c85e920fa1fb439a84ed028509762018161230603dc01186eb0c0a0eda02ec03f00ba08e60098f0b034617aa0f0c7d1077901760bb8f52807f4234015c45320c6004e8468d290056054c01f80130b2e537c26d922f09c20dac9204013802601742f48dc880bb00ac01f905703c2004c0c18f531d5603fc02e903702a611e403d8fe52baa212a02eceab00ba01a41b385cc8027420c01580131b92060c0f08f531d5603fc01f9057029e113483e805107d61f341068209206e11e47f240138026082e226907c802700fc82b9083029e0fac01c8051041647643f681e11ea600ac0a993ab1d56) (ReplayFast.packedGroup 6 0x28dc0b885370dfe12ac36481d922f6177421784c3076e0a3452288db0776224443e84cb0c1250bc2e244cb94b6246a01fc1b902c200fc1cb830f0ad25382255c397037215a2225c0f702c20e5c265844a827b050409e8ea0884b429473481a91e5503de07b840307f50b9e1d7864082e705cc88340c381861964255416f85be0b9c0b78424800f156400394d4893305dc24c46a58b265ac234dc32f2d15044e676811317e9196634d86588d434864522408181024b2229ec5590a791a6e061854b14c51a5e27d854b0a9a2c1a34ad2e3148918a63038a8515b22c7c6598a428b9f03ac1428215015a534a2d8c669285e177440a970a8a571b942f0852a8b3f0dbc19082708b17511492d45638d0e0432200c59f0c610e1e7b38ee7033a387218fc57308090ab6334801c84bf1c34b4f810c83f71c34b4f413f8ace0cc2086d35b070e0b64965879d22da372c8b996f705be05ac09f839b010a2ef412f82ad021a085494d81fa827f0c7c3ce93411b9605ac12f8335027d0cce1208c2f06650c7e6e5816b070e0c7c19b877a863f372c0b58387080104fe38682d9070e0b7c456831f048204fc01244018742054c3bd413fa9c607dc200813e8a4b3eecb4490a089431b3485144898dce2b6a178c5df10ba461c2e740ef8a4a148c02b833906fe469c34f82f101de04da23bd32515a50d8e2a4880684bb11a43da87b70f4e2db42f58b690f5a2d0487a8b5724aa1e9c2f590f516ae152c2c58b4c844f06ec2b18127024211dc02e41c5872e004a0acc1b903761a540c2817729c205643d18799094216c20acd4e10d2a0564138852300210566a70818302ee06140228695095e05641ce87b30e4a1cec34b8331080618a46f68023091204a45b895170c5a07141b182270e66097452286410cde04ec0f890af173615243304697a9c21ecc7d0469587021a521dec54907791a560bb818503060e3c1cb804502b22dc4b1c922f298a12bc38a8523004607f434b869507ed1a5e6e38f4f210a415481990791e12038c215952f028239543eb46958afe0fd48358f631e5642cc8698dd9041a0504071824f085621c44c087d707ce20943a2852680e301c47fb406f80de0a6c28293e687c30f84387434d82fa0d32341c4af093108a60ae82288cf7101c0b180228cf306a40d38eca8a833d440d38e44816f02dc7a743db808a1502044c08907b5116e044845a84170224105437b81120dea339c089221519be04487bc81870224061466181121d4a32dc089113d085e04482168277022409d46598112295a024c0890091118e04484628caf02245f7465581122fca27dc08909f5193e0448c8e8c8302245c04639811248c231bc089129d18d604489528c6302243dc462f81122a3a312c089173118760448b6a8c3702245a5461981122b8a30bc089130518560448bd48c2702245aa461181122e7a307c089179d18260448b348c0f022458e460581122ffa301c089159917d60448aba8be3022456845eb81122dba2f4c089173917960448b3c8baf022458145d581122c422e9c089149917360448b2e8b97022457a45c58112297a2ddc089147112ae0448a6e88b30224529428b81122f22110c089157d05560448b26814b02245b0405380a615ba04dcd33023e049405283a704e203ac04d8154814b31c4699811f024a08840c8818b0b3e0544a628155074203ac14580d7014a02240c594c502a206442dc84ab229211641eb86a11ce656dc3dc428b81120aec15b8c330f720f5c408422198e234cc08f8125297e039c2dd93890b8a088415b828a8b8b02241d0833908d611a43dc45bb84620acc25f82f986020e820aac15505f216e645c85130745076eaa681db28f516be16d95ae8b5708a42d545ad8f4e20621c4c5490dc61bec28083892c15165e2cb85ad1b62092c6d045ad84a2093c7e545979fba40a41268dc0814f1a0c053458d8cae16322b4d2412426004219fc681067d0ed61da80248abb05dc50944f582ae13d21afc1b70f260a0216ec5590b5a0b7416d835e8a5b15240b49693118a582c35886b3264214b224dc1bb0935155e0ec85ac82bf17742f0815e8a271c4c3a64207840e3b5470581a91f050226a7c808888031004a8f44f58e0e189a247d05d085636fa232c3bb284e223434844398bba179c21c44458bba179c9e68a468873057c37c4405a6b64d046e5917305be18fc120816b2ba600941ee846486af20340124355865e144a168c32f05a21c441bf959e83971b7416d811103950d16b5f91192da90cc606381910326011409081e6856b009403a8dee808f011c7df42838ed61db435886b30c360a0c1aa42958c161c242ea4281880a03dc011425587061be2116c66b2d35081e71b819d040d0886a5f8281056a08b20e1c15d00ad027e12c821b29ca31540e183f08137026c110809f05160954ac5428b888a10e4063828b0591027e235809e851f52fc04d8295051e18da116c4f5271102e60b188d2801f003c9d740898e42588c99280890aae02e456f960511b621f49618ad30e6e2b6a05cd3252cb6588c2b480890172155c961890915e22bb41168a3c8173588c99280890aae596c05c8b0d15ae2c24520822d8bde0cc205cc55d264a596c2ab80890dee02e456f8adb2586472c2f78cf715a502e69928557011228341ba936111b621f405c8669045a))))) (q (q (q (ReplayFast.packedGroup 6 0xc2407585150b7e325c45c818b1bb230b40a88446834b04641ca81a50a2a16fc0e741a5808a39742d2817d1a6e350a000c80523ca094400080b0829b0e540d28395008a053466c8119061a0c241888e31040a388428a85bf03fb07f40c5420599b2052c0cc8ff71e7653f47f88d371d1e05f40bf8da91fea001414e8fea83fb05442dc414d81ba05342df8e20834b3bac0ce81971c42145479d414d9ed603846d44015872a00540a681a50a2a114c84d41cf9b1e065c6c841a5829a046400a82c1057a0e5402281cf034a4f1c0a5803d04120c8c414812700460f9c3e48fbd156d073e0a68119002a09141ca804503f905361868119002a052c12283951c62073c0a68d371d1d073e08c83951c6200540a582c305820af4122838d02a2008c1f3800b19b2073c1958715298a080429c91a10c15073e415884319b253141848201098e144c7f884b70a12160c7fa400b829600f41918823100a073c9ba800b29ba0374070805f9c4e16fc6d64015848a04641ca804519823dac104801506120c341888f73033611bc9ba8fb5100a053c471401582320e540228ee502823dac104803d19820b041598245064634dc41088231d0a1fcc40281cf26ea00547b98131061e0c1c369805f1cba11bc22f928a80bf14541ca80451c324f1c02f80db02fa367a02fc2c302320e541c6804529ba0f9c02b815d1f6a05641f5805f1f5d07f60a581a504120c8c4118805039e00549fa8d42834b136c775414d8646208c3f488050299066e7b58f731d0a08649ba414d839e4dd400a94c31d2504661c68395023236fc0228f8b033641ac2df8e3d03323d2ca7e8395071a41940228f8b023236fc28a8e3d03020374834858302fa4f9c7524119871a0e540228f8b007202bc0708119033641ac0d28045072a0e341c08f8b0336053418681fd201106967c594fd034a062a0fec04f0b023e2c832858320d241ac229844d1c7a41840cc83eb1e9614d42bf84c7026a01ec83682050b860f4a0d2c3091a360544081820120ca160c834906b096e111a08cc38d072a011408c819b9e023e2cb6181970a2a3d2a08cc395071a004c0228f8b01c205340da87fd23ca04641288fdb048a02bc1bc819b034a4c9409d41a5871a0e5468d81510612004c0228f8b01c204641288fdb043602bc2dc8d1b02060544057851502fe38f42d590690e56111c25c848e83374cbc09d9541031606542a98f12829b346c0a69091206a08048324119a96a02c47a580950a2a38f2072c14902321f9c42680e507de214a097c6870c6103a62b395bc80c3052c0a78fb080a3574c04d400d8d0e1002004c04f00a249c4004826b001a405479e846100c203a41bf901081d3013c1b780e90c2e25ac0cd8f71201a01140dd8fff053225c4118854911d2406412781871b5503a6027834b20190186028804f001a405423080091e7a09ac9388061202203a41b88169122503a637c837721b2261a030c04f001a014480a80091e7a33a41fa94bf06120bf4802806101d20e5c80e406180c2013caf18e9081d3531445c83c0801b0fd418683f5001a531418080e905d60c4c96d826b025e07f40d2412f84d60fd400694c5060203a4175831325b607e414681a506ea2562074c0e901aa0fd4004800d025e531418083a1289e00cc16b82f481d30fd4004800d298a52fc0c580e9192e513a097d4c501d60a1464b94bf289e062a006c44f001201447ad9093001a4fec14d400d80a20fd4180831320be424c0048f5b0b9e02b496d826b001a1b1c03a84d501aa42dc5129157217e1c5c097400d80a20fd4180905f1a9a02b4189830b09e214fc2378eb3001a3fb463b8685176d0a6e0cd8faa851b013c0288add0b92261a135cdcb00130fd4051800900c2013c028844f2ba640542a883011d664fd482f41fd875e25620d2c00900c23ab49fa905882c320dc3b341599f163ed417f8fc0827b011402340c38092030c23183770b2d02ce5ab85490bd500fe5be86150a8e1892015c1bb0806460c37581b9007e00ac0ac80f704e21c943d994ed0ace02cc6958c0716e213a40b88358816706ec0b08403230603dc01582710372008c0fe86eb0e2a056402280b309ea04f475490551e122a4c135413d83760564201918302c206e401187b329da108c0fe87150056011407b81a51d423a6473a813d0656208c8f2811b1b0a05e42db41a58376100c8c181610372008c3d994ed084607f438a802b008a03dc14d90591dfe408c33a87ed0fb2046c6de8179034a3d2208dc0e31b5d02ce6808c691b86345201fc403005606ec07b91830f4609c2015c38129c21c540158397037601141fb80b3030e00fc0ac8b711b863aea01fc0b3030e00ac1cb81bb01ee00fa059c1bb072e0114015815901ee064c2ac857f0be500fe5b8906a805705640dd80f702f62e3c01f802b23060ffc6018bdb063500ae38a803f171e06ec0bc83970372056402280f70f120fdc01583b701c6093c14680b31cee3c04812948c81670fdc01583b70f1202cc804811b1c7a4a24aa695c51f4102ce12780e3016609ac749811b1bbe0cac944882704da5aba1dbcd872a1236fa146c1590372112c14680f7171e1c1c2d78a6509550a360dd8397005601141fb80f7007e05640dc844b171e05ec0b0817906f20dbc0998555147e125c1c0837f0e0e0e7c2bf86410636) (ReplayFast.packedGroup 6 0x258c27282b080730464005830d072a405c1018d36805b003c0cc80dd0232052c022839500160c349e38017007200b475a8f5d219a53140a88103061213ac223817d02fe42e46e990c9097226fc8564039872a0464005830d0422080c749901f02a201ea016c00f033203741ca93c7005a39ec75d83790232052c000821b072a0e349978039036a160c75c853519e900e63ff8801104a533419593c51d621c5475e9435058652f2016c00f0332046402283950016000418693c7002e086c1c68151005a3d8c0bf912b0b5601ec3a5402d80160c44184837902060544000821b008a536422381e9096e488c0ee8259005a332c2ba40178ebe1d746608cef029603740cc8203194635b4085817529fa02746ae8c2d002a00e463794c502fe13ac6b38d530b06032a00ac06f1e61003e1bf83950002003c08c800b061a389c10d84f9008a386462880170406052c9e3821b1cbe34dc6ef8151007a35fc01c80f928020b2401180151cd61a1c1f38e570b86032201ecc51013d005e04f8baa801f04641ca80451c32052c9e3800b0002086c12282c104b22eac6bf830d1c4e080c0078e5719f2397c00a8ddf00de324a00ad4c509d639a2007c119072a0004005830d1c4e080c12c8d7f008a2eac16182451c32052c0078ddf2772208c9e38c93065a0fb41f487151cd652f4729400f872a000412c8d7f008a2eac12281191c32052c0058151061a389c02f807b1cd5002e000821b02320e540228cc30016091415982c104b2096c1298015009a1b4c00b819d007a06ac0078bab1cba16946ad8039042201940e08c77060e0c3c07e8d43020a01a472b83ed22a61c5c2378e5e80d3174405583b480cb084401c804d1986379c07e8d4300be395c0328d3d1cbd01960ae826080bf00e422a94db0fae40aa01ecc510a2a4582007c015002e06741ca804500160b0415986d30002094c12d8259048a046466181ab175639742d2803d1bce080c07e8d4300be019472f8e57040600e402683eb099216843e5800e807b07041879525050e0de42f64017872a011400582c105661b4c00a800104b6096412281191986086c6608d9f035600e45d58e19012a02c43eb88510fd61fdc54a8e85007a3f0402f8fb500d204c400b80651f5e0fac4d083d10406170463b8f7280d33304945806588ba115a02fc407038500f61088cdd04523ed200ac395008a3b94000800b04b2363c0708c8d04b60b0415982450232330c36981ab1bf2025405887d7104a00540e08eed04060c8a00ac39502320114000800b04b6323416082b30da606ac72e82591b1e091477280e11bf2025405887d70fd6017c01e8015004a10642da405f81f60414a618e76802b01141ca811919863b94000800b04b2363c070824504b6323416082b30da606ac6fc809501621f5c4128014807b01141ca811919863b94000800b04b2363c070824504b6323416082b30da606ac6fc809501621f5c4128e5d005a167400ac3230422080c79682871dd9002e000837f00be04641ca8015007a3bb4101804f008a3b940058d8f01c200e4646837f198600046fc915f1cba01943e391fd23ca1604395842300d1032638b85fa80d3176c3518699089216741f8835b2d71019600a837f00020e541c6804528023cb403283f31e41019610d822900ca4cbc653406581f2457c646821b059211241f8405f81d6035c01696cc807b451400040158002451408c801504060e540228de7072a046400a820306fe084480f80010436011407582c90d3a00f200ac00106fe086c07c82c90d46005201eccef0676379a00ac015009a0dfc0058045072a046466180fd007a2eac0ce85a51a8600e421d94dd1cbe0fcca008d5a807b0b1c1ca8515032e328c19d401586fe002c02283950232330c0008015007a03ac02291452d9a3dcc01681bd1fa20c8a01ec203228a3dca00ac045072a367c01c8bab009a000410d8119072a0e3402280f928020b247e0821101fa3a1421d8fb524f20fcc8a9400b808a0e542df8fbd00020e3423c400182320e54022800b1ed600046dc8e8480030114005839502320054034806d0002367c660817d0b7e39741848311298a11bc7df8fb5000a13ac5c240019ed60824009800111c5005602f8119008a0e540058f6b0412004c01e801507020e341bf83790c8203241288d9f0b7e4f1c70c940100ca5374066862f103a1be2032ccc100ca051c661815904023a12064c37906fe3dac104836f0ba628c451d822f01b23dcc0649375132a177440286fd2346208c46c8323064a21bc0a7894281b319c40f187a9102e236c99940c99f823dac1048f7303364dd44ca88050b86208c7d78323064a330c93c84df2989017e1c6941c801704640a68209072a004c0a58015070201141bf83791a1e0c8c32088230fd2032406c806901c2037400586d308a639742d28df902fa19d46a1400b8296082419188210f9e0dbc151830d0016092402f81bf060607ac13e915922f1032608c814b04120e5400983231046201441087cf104e0dfc01e836f008a475c00081a5061a073c9e391d907ce08140648f3f037e074c0f585c10bc63d94111920f01ea4e3a064c0f106f2042c04e8181019205d420a821929fa53d426a853a843316041c08045221e000a102cd7f1bb236b40cc81bf03a636440f594fd0bc64de41f58dd2839f)) (q (ReplayFast.packedGroup 6 0x7bc069802283b313140ec80a90795001e2468006844308c489884bf263907ae653946b03d501260868469025d00e60248038802b005401c421b8d0e5ba210cc9110071076e0ed8038842f1a1c14a4211888200e2044c6870111082634385c6840b0e7c01c42038abe00e20fec6870ce507eeb09803883d7442401c41e98d0e43ca08ec6870239077634389ca83ab17fc01c41d38d0e34fa0e7d45b0071072e34385da838f10c401c41c3913600e20e0cc05007106fe3438216837b445401c41b58d0e4f220d2c6871f41066e3438cce832f1a1c2c7417d8d0e32ba042c687010905be176803882cb1a1c433415dacba00e20acd5d900710546aa98038829b1a1ca7641458d0e522209ec7b3007104d633b80388263197401c41298d0e120a08cc4750071045e2388038821b11ac01c41078d0e182a081c473007103d63db803881e31b8c03f40d183e6568a024c01501e9009e6e5816f004e0434078803902ce0124af5846901a2040c14f82211562024c54f41038c062ad455e92e3154103462f88ab9154a4b8c5604027a682012400a83a70f6e0e840fd816b2bd605bc31f835d01a200541d387b70742058c16f852f004e009491385270ebe040c389833c8207058c16f852f004e0094913852706860ad41fc84dd1159034611a852f01a2000c08182df0a5e05ac012880d097205ca068c2df046a1b2c297816b004a059c0c0856701a2041c406857e820f1ccc2dd8a350d2a28ca068c2df0a5e05ac01284b3078605cc2bf805101a1040e1a68194809357ac0b7852f05be06ec0dc81b701e207ec6e5816702d605ec0bb8179004a0c749a0835d02064f5425e83c507620f0c02480230c0218bc5488a83151220dcb6541038c7e040c16f875f0056144c25682d509be0d0a081c045073a03dc22091bb22090406375817b02ee2414015843481fb152435b40f58f6e585a078d32501ea043431880fd04e20c8431780390902581446b91bd11b221bc37b8669021a1b8cb0583532b5615142ee80830afe03c499f8363156503f60868a9081eb043407a8263152103d617493251506043431880390cd20b6496580f101ea180c2dd960511b60224328822081eb152404990d312fe159c55040f1a64a2a12070c5f5155e2a9c92b8a9c81bb181c5838aeb25c62c5206cc4b30329035e0bb8682819b0dd41a240cb86ea0e92053c75b014d0326324822c81831b8c1bd40ab892a0f8204fc75b067d01f60e580c080f7089433d406f883e0e4a004c009093d01a636482a080ab152c0ea403b8cda099201cc03904c601f40868039813e015401c803b00de01a42a4807b16b101a6037806880f71e9c009406f990200e401d807b0a9201ba03dc03902d2015401d8283118a45ac88e949106a218841b7879b2a5a2e9a02ac09f190200ec03d834700724c9402a8b190a9202ac5918af12ce24bbc4629693151502ae01c803b00f605a49718b2280f701ec99b80ab01921c3401d80390a925bbc1be84171631032601d8039015615246408b588157027c086806980f60e043cd801f16b22ccc055952d00d102ae01c803b07b24b045ae409fa64a01f659b807b807600e403d8dcb02ce06340358b330dee4bec2a58549264a2bc49928469163101ee03d932515bd01ee992803900760d1c42c8ac902d221ec02a8b1921fe152c1138af0807300e4b7d807a807300e403dd325161900e687a803900df4c9458c4039a64a5b7c01c803b166e2a2caf5853d0ce24ccc56f8167003a235c2c28a49237a1acc92d82e115e100e601d8b372bd614f456f816700720dd48a08a4880d32ee40868b4680cb0eac000827080bf428c17e906a80ab2b7c1b48a48807b0de418f403986fe0acc01c869e80774c94304403982f2085a016c1811079005e37b8480802b011400a8001002e0e6c08a84530cbd005e000804528c5005616282c70002011400a847100fa518a00ac015083a124400b83d70201005e00a804500aa049c1b38164802b000400a80172bb212d416182bb058e011401c802d007654c421d803d0afe15640b886771406150c23e8243038e440201ed12305ce0eb201dc045002e0004aec84b50a7a15fc04d402d82ae53d4a629635005900e6162800108fe018ca7a8dca802f576423880170ab2158416282c7000201142bf94630d5601f409e402d82721a4c1d1401785860b141638001008a005c09395d9028a000a00bca0327aa041c23d8002802b0b0c1628015073604a4555401580020cbc138400fa3e652443bb400b8a2e15cc3fc400180020e5400584531ad9002e022800b000214542df830903f90006000800b043613e408c8045072a0054005830d278e003c00b8fbf00160c441848119008a000418683951ee6080c0168f392bc63a14a6281510206139422388b903d20964911402d80160c44184837902320114000830d072a3dcc1018fb5278e0e041c6802d007214d40c0803d175605fc7e092791d0a0fcc878403982163ed40a78fbb000634dc09a8e85088e05f425c8bab1b3e0a747d3402d80160c441bc8119008a000418683951ee6080c10d8d371d0a5314272856d03d233d200ac045072a04640058001061a4f1c007801707020e340a580dd005a00ec08b8039002a0bfc1018f3f203a407c085837906120c4402f95e10ac200f202fc53508f2065201ecf130afe) (q (ReplayFast.packedGroup 6 0x17a203bc077037602ac2d6810280ef01dc055c01b0bf901de002847700ee02ac0ac877701b2191c0b485490a5a524443c9325119e2a0489381fc815711dc03b81fb01b214b49929625150101deb6f80f880db04f4068401b800a4c94077883901de030c055807f01ea1ddc07896c908ee01dc54084f711ae44448cd88d9105a236c1b9822f0ce2248c49380ef10b205a499180cd0eca10b416682cf081e103400d8103104220fc0c48aef0e2219f413c82a7055204b41e7806d0a0617dc89b8518825b121c37b91a909a2140c09640f588ee01dc54080ab1246249c077860d02060624577407788ee01dc0b480ab06ea450407781bb06fe2bf49928a3d00fe4bfc07a829f15d901de23b837501de02ac03b86692d32007446d88d910fa21bc41c80ab0c8e0dfc07781bb02a60b44197968b05460acc2b28a5d0bce29620a9c64706fe03c451e807f2bce56145774077a1ea01dc57440f9a64a2ba2077c47706ea03e405580ef0eee0814323969911ae46f499281d70ece151488784fa81f302ac07c932515d601fc577936111b62364448882f10de054c2838aed0c9a153c4599281064e4a340f0882282a74c9407c8aef00fe4d8446c886f057e2bb207cd32501de1ddc23b8aeb0156124c07c40efa64a02ac0eb80ee81f31a5c0658ae881df02ac23b86ff0f0a235c1a78a3d01f21bac383877f098e0364a2b8ae90eba0ca416e92710596059c00384e90b0a03bc54040f981561bfc3c280d911b221bc992807f01e24724a2b85dd15d22dcc0b6817103ee153c57640d9a64a2baa068c1350232080c0e7801102de071a061d0f515d102ae99285ca810b1bdc280960111b2237443787c30e3a0c84886806480ef03d41aa40638e860e443a440399266249c31a809312b100166e5875f000a4d048b9862d0c7e00e42d3836700c500e60028379007206ec16c92b9074e1664055403982d657ac002825706f2009c12f8085025e005403b8177036e00e41ce857f1d5a40eca84905880ef097c002816b06f214bc16f802505b24ae4af5875f00ee02ae02881bc80ef01dc2bf4085a68218b400283790ebe021402383a703563dda042c00504ae0de4138833705b24ae40b5852f2bd6097cb4680390afe109203ac271002a08441d3406386f20c5410a8062800b042c0c6800502a62e3c01cc26302ee3ff40bc804506f2009c29781b9268205ec16f80251aee165c52280390a1e0f0c25e403984c60de416c8ffd004e097c1fd80230b3607cc0f1807f149e291c2f088ba800b042c1bc82d91ffa4d6c16f9341010a18fc120871300ea009441d800505ee03cc19983fb043500161bc82df02164d0412080251ffa4d6c042817305b200144064027a68209046e5836f05be0b64013803926b6097c3af80ab018606f4af5816b0afe009403bc71300ee2032061c0d106de0b7c9a082411b96042c01283b1018503461b7935b004e3ff46e5808505be042c9a0824106ad021604296f501a1030e9a080ab018654aa068c015074100163af86c10009030e1b782df268209046e5810b004a0b647fe80270072097c3af95eb0afe05cc389880d087e001600280d88157372c9ad95d280ef0cf4055403d8d9655041d0402784c63ff401e8dcb02f24d6ca3082d9073a011401c836f04be57ac0db816b02f6009c03b812f0b3651ac08684050186513c1124077804e06dc6e5836f04ae10149a9402786de00f416f93410482372c0b595eb05b20e7401c825f0ebe15fc03a817305aa537c27081b72bd6097c01c836f007a0b7c9a082411b9605ac012857f101a06e49ad83dd07fa0e740b981ed17d60b544ba80d10dc2098c7fe8049004e0ddc5988a4f1626179457b96e70b1a233201ec03906de097c01e836b05be372c9a0863f048257ac0dc816b0afe0fec2b78024807b4d6c1b7836b01ee0b7c29781b92d1a109416c8dcb060a0fec0b58b8f00ee0f540124039837600e407c935b06de026cae981bd1ffa00f4042403986de00e210dd36b074102ae38980ab115903e62cc80f8810b5bd49a98085074103e61b780391ffa06ec9ad836f2c2e019407c821a846f03c43b44079824e01e211ac7a7101d08ce5a7847705ca2d12116c0590ba508a63728154844f02a4ac842118732084210bc2731c310806244836283fb03c43b341e7894a104a0e6c72503fa0ac20dec1bd0759018603091351f1106f64778fc280b30164080c567018e04040ca81bd0242007c00081e68203159c0638045207e0cc41198237020106f623486eb0ace031c0ca81270242017429183c7047d0166258805915b605549778469150e2c54170852d1611016603f80c10ace17bc322820100b207342de888b1122439c45e92ef08d204bc10b8a91037a25e210bd4710b3e048a02cc07f0182159c100807f0bde19140e685bd10ae229c17a897900b21a44332866b0546085cae29599151108062f780c7026656541518464837b19ac086414b87220e3c1bf84a0828f1b8c30c4141ada23bc40de406182960504030814719763b841008e80844b427c73081a91e4506f6a288ed682bb05740de82f683473be47a381a31c69067e3c7801281430e1c0d0819f1bc9002e3da81bb001501a61c0952d18e21a04386875b21b65a440fc845f07be0e6c1c580a1062e01a411e806684471bac1c241ef86fe13ca039c0732ae6) (ReplayFast.packedGroup 6 0x3c00c80bb0f4e1e3c2bd87a30902007ca62879103ea062c06780af0ace006c03b90ed119a216c018805b0c9214042198af88063003c3d196f90af612042b1802d00321e3c2be81f50f4e02ec067856700ee006c87688cb10de233443e86e3003e1e444588655070656140188069174a0b945e140318a02034457c402d80325be42be85630f4e1e3c2bd801f298a0086b3c818b031e52fc074801905660be43c1401f88a600b200cc00f0042067c010845300624c94010800f003e004c3c5857d017615ec24084a9008a06e40db81bb003200d40bc817702f604cc8dd84c080634c94010800f003e004c3c5857d0176120425481b9036e1d6c9a9862703da00c447e851b0a82102c24e403188a6008600781c518e1003e99296df001e00843bf80ab048a08b2007c00f00861202007c4ed2bb600842b186e3006206bc0078afb160e01640a6400f8e2a003c01b85450a92153400d92ef06c21be413a8b50806f191c019d67b03f9003e38a8647008215240b481fd118a45ac02c800e806313b434095db0042158c3ad803100661c5432385630eb600dc020caf90b52016400d40378a9205a40fe88c522d600bc00740338e2a1a0432380330a9207f446688c5119e216c43e916b0f860efc2a485630dc6191c122896512c200dc00d800f04aa136421980970b1219ac06480b10b161f5c2fc8872806f1a043ad802e8067158c3ad8b430b5200bc00d4031805e15e400d402f818e198c2b385750b3a0642010d5db0ac600f4020804300fe00bc280802100a200dca2780330062043c1c480810cdd014603e80378ac600f4020804300fe1404010812b0df65314b6f866f23aa018442f81670216466caf08545292100862b180bb004204ec3d381bb046a114cad440218042010c03f402187024c5c04d8051073a00bc2b1803d0ace02ec3ad870d05aa0c6411c838905e64dc416d866f006e0082028c09b0ac600f405d81e700a20e242bd866e813702ec03e81e701360146ac78050813701f405d845303cd01f62b193170c32158c01e81bb02761e8c03f85010df60e5c1ce80450eae1dfc05580bb0e1a174c03e866f090e05548aa86330692092c81c407d882a156c7a08319062a1b74a358bf902f2056a01ec03d0bad018601783810136114c2b381f48083158c030402f8ac601dc020803d005e0186276813a8083158cb6f866f0e160104923813a8083006c2b180770dc65b9c462916b119a21f44d289a90b222b72017c02f119e1f0c00d80770a9a588201eca3f06d22b52017c01b25d201da00cc02f008a06e40db857f09021a042b18d2b001a299c02085070a0a0184136946f052e029c5db801911fa00f200cc17902ee05d406f872f01f600645df87cd1d125212030c00d037206dc01a817b02ee1aa425e8437033500d60068041007a23f418a402f801a00d40178642808341bc78281a91c8100d62408035008207a48ba810680b7158c070807706e208ca020d325008a15fc3408563001a1134ae0803d02764c6c16a87e30472023c104856a807b2f5c0d187170cf2391201ac00d005f05ec0bb91bb063100b62bf878f0ac6129c0a08167264a00b409d8c7501ba159c06384a70ac615d40e480a9013e006c2a58076805b00342bf878f0d021e8c2408563094e3c4c03e816703ce34ac2808035005a00bc01e81c906c2006c2a68076807b4c942a28567003601dc97488c522d6003c57c402f805e0ff41e4805b0ace089a016c145005900d60f38501264a0504253803d147e028401a80411b26027403040a18b0602840e4824b0ace072c020407d8282129c0f387a30ac622c4992813b007a140451f807d0b0602840e482510302104475181a11ae101f625381e7006a010464a8d9300c306041a6403587364e2c103871719d5003605d806f00fa00342ca857e801b039c006807d0056028c05c8001072201bc05d812f00c200d465d8c87033a312a073c5a300f9003603e802b014602eca7a94c5193a063c26b800c817306f4a7a811e814700ac051815729ea0e8c09b809a814701f4037802b0176028c00080eb000a0494944967708420adc082812f001a065428e85211c35028e03e806f005602ec05c873f072204bc0068005024a1474051857501ce0fea0a6d255003504de1bf94be817300ac1d0807d264a01bc05d85a301da053409781370ace1cec05c86df03220cc414740b9aba6001414892ef1e26077a01ac02b1c7635cc1068ba90e2a1ed439287310e76139c6ac80350172035e04e800502e902e689491231ae62ea41fa850d07ca065412780d704d210ac9ee40359c7635cc1069123175206040bf850d07ca542c01a407d817200ac03e815329ea0bf432f415380fa02e401580478296011a05cc06f0176164c2bf406f82a643d4015806f0e7602e4032407d80560192037c0bb21ea14f40b8875d02a61bac2ac848d005618f40e6855700fa05ac257844d00dd05ae26181450329054e87a802b017604bc917833700c9017e02f865e825b186442c85d4821311a400d40f9a3da49ba07ac109024210d2077c9f72c8903662b3801a81a305a42a483b905050336564971281871ed403240ab80ee4c942f24077adbe0e0400d95db09da01dc05583b30ba902ae00f84810c460ecc2eb40778766181a00dc01b00ee17a405583b30b9502ae03b801b2bb6)))) (q (q (ReplayFast.packedGroup 6 0x581446d887d0aca0a8c34d8003000a0dd430c400380020014992947111b619a487a812d0ca20552000c0030a8a041401f8001001200a44bf84808053151432381fd118a45ac2b3801b23e6156407540098006001400c8029035e002432480d8805315142b38b65005d00260828065066e000c01f800501120024151802d0cd200a434786f71146161c30e402d8156033c2338056801304140328005000600dc08782fb0012159c0174009820a000c01f80050a8a002400c88db11ae21f48cd91110ab2029c073820b0d16011c01680eb12ba026a023c6d70c3900b606585d480030414001803f000a1514004801902ce00042b3801b0c92011c0fe802f005a2372023c1050002059c2a28019119e00b63e18589035e00b201fd331065e0614032402f815615c4b02861c805b019408782fd047500060b38001008a114c08a40038012000c2bb802d020a00fc1228ffd018e198c04583311bae114c2288d671cca00bc1b280db012a05dc7938cdf1d7100fe0028009000615dc00c803f008e4c9404b8549013d011e03d90df264a01c41ba857110b2235c01880470c2901c60388b530a92187203dd0df264a19bc03f80cf0a92011c038c6d701dd011e1ba93f702a900fe9928009000615dc00c80890cde01fc06780cb2c0a0304334897f0dae029422c895711b5000e0168009001a029c17080030106041400c932521c21574370808900fe00f404280ce805b011c01f8009020a131c2bb802d01e6051408e844d08a6069485890d5217a432403889171c12042c06b407182f2060c7b08eb901fe039201fc019003619240048105007e06bc0dc804507ee011c26390e9005a03246b18dd70b12113422981650336038c44290bd1cca4354858820f0d12109c353887f10aa09bc1239668808f00fc00480a7083600340dc819b03fd00fe004803f006a00b62bb802c807f041400484530a4a245c17e8064805b006c00c854d0a8e038401f960511b621f4a1789a50bba4cfc3074009820a00640048dd9008e434c016801b085642cc0be819b07fa074c04381b9125a457c89582fd05dd00b60168105008e434c0048dd91ada108c03881b7008a05dc00983f70236093c3eb87eb00f64d4c77e407b8116041487493250e7a02b4083865721ad01c600c912b080611b40ca8065012222740a583a6805b00b40829325015a041c24e90d6805b0414023951721a6006400690cd000a4c94038801b007e140401640718032022c044803d0a0201fa023c56700e20024082808d00f605ec9a9804700c901ee046800d219a01ec0dc8045030a07740b2863a80f73d8c7df865f2146066409c8e6906fe03b464b4071820a35b4004856701be023c05a807100f502d6047856702fe019405e812901da519417e915e811f159c0c280bd036901ee7b1808d1f7e428c0cc8e6901da113c09484f103a202f2038d0a3031622740324009801203cc0a281a500e2061c4754071820a006400480f3034a3efc89580650302197c17e909a8013041400c808f1f7e06c40d980650012110c8954009820a031403d90d702c6108c0a284672166008c4e9821d001201c2047c423020a01140bc818307ee3d8c75d808f0c5641aa047c1791ec6060c75d80ff071e03dc76290cd089e05240a290c127e242ca045c545018e02d4047808b2242050c109805d018e04840ca81930222042c5dd831b00564f5205ad3250962031c2a280b5008a06540c882e1024e33d40a140b5818e4c9405a40398dd6159c07a400f801e00e2024c00f009102260078088823f003cabf410f801e06fa082c00f025d03ee007853c8167003c05940eb801e1212074c00f08b5039e00783e28007003c00140e1801e118a06fc00f05a503760078972819f003c32040c9801e18e205dc00f13c102e600789de8163003c5a640af801e2c12054c00f16d9029e007857e8147003c54840a1801e2d5a04fc00f162502760078ba08137003c2f84097801e1792040c00f166101f60078ae480ef003c527406f801e29ea036c00f14d501a60078a6080c3003c53c405b801e2d8a021c00f179500ee0078b28806f003c1bf81be8033006401b4035801e0034001401980324c943034019807600d400c9325160e0dfc021803b160e0d1c09d8858806b003c2514019806a00ec02d801b264a2c1c5428697081219c4117801880b74c9400783470c5201640864043a5de0544049801a8077003c0218037068e016c1029325027600d458d86e5002a5bec58f860715f618a400b803b0c9a08dc58b88cb10de07ba02dc00f008600dc9928b1f0c0e0ab45214043a64a010c303405186fe0542021c04300da003c58f96fb15f61bfc01b803516360dd429e936102e205b446c886f00a213f44a182bf0bba07dc58b4051801e5bec29e816d0ab2123402180030932513c0bc91bb27aa0f6c0e08e668087003c01b803500822c6c58f837527ed0106b7d8007801e001a01bc005264a2b6201ad3251629001e0378006806346f41a786a0805b15342a3861080431534b3d92e8803f194c2a686e8801f003c0ac40198ea20b8a007c00f00261e9c00c800f0ac61d6c34096f90afa1e3c2bd801f298a00b401880211c7d00c6a628f8d033200c47a6402dadf215f42b180190f4e15ec00f94c50d021d6c0168031a6a6042c1b281972bc100b601696f90afa) (q (ReplayFast.packedGroup 6 0x1ed42b38034800f002c0118005003a003c99280cf0c8e000400d8025003215343b688c522d60234016803102ce1334003809e806302dc2298112805b04e41d18693006d0096002801d001e4c9406780010f6a004a005d6fb000a00740079325019e002c01186470002015c4a585dd006e0a8c15c82b700d6006c070876d230e22a2011c023000a00740079325019e06ec00c84a900021bac4a5851109161774b3e83bb1a8e291402d83bd21d2010a011c005003a003c99280cf037600642548045035e191c000802b000e029c81990552102008c05988c6804708340a781bb0032007400780010e2a034404e806d017602e427f82ab22a5007600083390e0e20e400e82b304620dfc01b82211b2e134c0db81b903e20354011802d12de03e40298024805b007415995e7001e00b200ec01d2df64c94018401da64a007400780ae805b0204016803a8063000441c8019000a003c03e80a30a5a027a016c0011072006400182f10bbe006cb2591f4803b0074001804a803b00b4323803f0ece23148b580010202006c26380010032001c933801c805b1b9c992800f00750076075800f8002012c026801d0006003c37f96010e72236c370932510fa01642d8801a801f00c4007802d16f1000e2a68002803b00c4026802d0cd24c94002804f003a2902027c02d006200e69928ad68063012c027800f801e0dbc0008705009a191cb4c88db10fa1bac28880630bba5912007c4c700c200e4018804b003601342a686470cd2000438a804726de099c5f4868d036206cc42d887d07e6142c630964710d64c94107800f23b100c601c806100024c9437585110916159c9b884bb024e04841e3805d009a00b400280470cde5a644d688d70062122201cc06100021c14342806900e21bac288848b0ace4dc425d8127078e01cc01c80bf192a14c2038c04d0096006c2a6826710fa50bc2ee80010dd614448ab4069809a012c0008005005a0a8c15b82b3057201a4992894b00d619bc2ee801b0a9a09da035c4290dd6122c2b39371252e01e44a54069805a00041a0839b0cde004a030c04d009657d400d854d0cd2000413390e910fa133c5ba404786ee011a026c04d005a015699285d4809b015401680612bea0134322828a809b013402b800104461a32030c00100ae0134b4c88db10fa006c111942e809b009c1ba802d0c26013430d85b30c31013602584c70002009c0168375009a184a02bc33900010156025804f800201362c08006805b0014016804d007e0064065804f0a8e006a027c0010dd6013c2ee9157001b1444006404f86ea032c04590df0d19013699286188097006401fc8390001002e0058000805b00fc002800106ee09b441c802d003100fe01f86fd000a4c94025804f001a0154026801880ab126c000404f809600fc37e9325000a000402680190376138a025c03f0dfa4c94049801b000a14a4025804d0ae60062026cac90401012e23480a6807f024c00d8001000a0ce4383803f15ba1be41bf81f921b619fc8da83df00ce076404c403f80022b2400c81bb018500b699280010a924d3407e801b11ae04048de960b25824b7c2448cb31489002603b82a50145000e045801a80031204016800300120134977801b0126012c3238001009e0dd401f88db11b221f4437932503760dfcaf3958521ea2c2a027c2b3000a06ec1bf95e72bda0884acb8adc809b4c940168481001219a400186472c0a236c43e804d003a1114345404d8096000c000802d00121204b0288d910de236c43e8647000a09b40dd843906fe15948d78122809701ac0014009800601ac001802d00960ddc01f80090546191c46d887d0cd21a3a025c02d008e00fc46d8669264a01fcaad843c808f009c1ba86f8801300b433480030c8e00041bb803f11b6236446b881710fa21bc8de960b09021bdc02680471ffa022c00d80932ab60abc34780550012013c025827f045e43d44b54055a64a24f2026c02d00060ddc01f88db10fa19a432382a50d1d002615382a90b0217dc14486a5009a0154004961680ab06ec1c882fb0ff23dcc2298216809b06ec032859925a61c5c7c44047800a000c0168377007e120446d887d102e19a415785dd0bce011c9928a3b148e0f348b84047a64a239a01fd699005b12049928001021200b40018001084601340408047007e43d430680e8807f1b8c335803e808f1b8c00290f50c1a011a026c02d000a000c32380010cce179c0268055288622f202ac6e3037656ac190825d00c9013605186670dc600fe117803f21ea027a01fc16900a900b6001800103760dfc24086e3005a579c15982210742078c190832f11120202016c0030002120401f802d0035011e0509255016100b61bf8005008e00b437180cf009a43d4036854b24aa1764034860d00c1013637196d9119a216c448803b2ace55c487a824d2736027a023c5dd279a047a01fc469000100b6998802d1a1d000e001802fa64a025a001c003090100b68a281e48007000487a9325005a179c014837528e223743fd88d72222466c001802f10b205a401f85d30c6e0db42e688352bce18bc9918833059a0b3c2068532807f013402581ac805f00b42f7828a805b0004234801b00520dd467b947080534c940028618801317e40dd858105520a242cc8f9e80070014000864b00060dbc1ba83770872) (ReplayFast.packedGroup 5 0x49c43378022801f0004009801911ae46f49748020800f0004004813d0032005c0098007008e1e1446b91bd25d2003c00d400780024c94004813d01e2005c0098005002a0dfc003802303de054441b881f254623143369198800f4c94002800b000e00f2012c52b02a9008e0008009027a005c99288b7116a46f487392ad046d00760008009027a005c00291790f022b7433881f90df1003e0008009027a0122005d6fb0007004c00e800b00061bdc00c83750f0a235c8de93250baa1b8c92d800d0035002e00180050071000e001801d0032032c01480010006004c371801d0dee0064149886f0016032c002801500464ccc06681ef0df1002e001801d0032032c00980290016059c0038047269a003a011c8d7237a0582001c0010032000c2a38021821a006a001c0190042000c02a402180aa0074002932515ae19bc28f8b08803b03ac00e8005264a01f200ec02f0032152400280d1264a033c00380a32d262314b38803a80270004004813d0901001e99280068023184c8d5861a80171bdc371854925f50026000800b0012006409a810d003615343298011035e0014009801d0a9a00842c48a5100de220c4408375237a439c92d86af0f09007600081af002a073c1af80328027002427780010026004400281af0012043400d865300321534005801d008e1d8c240401d804202a2009c001002206bc086801b0016002400c8355004201fa008c001022e0004032811907f5002e000930f0a2200ac201806502320042004c001040a4c9400580090ba9003e09f801a80130014000800f001223644378019001a006c0098065064200541d3802f0c3e21e4266816713522ddc35a86b12356187430d871d0e260bf402f84fd1cba117c47f4013805e187c3e18547035e1622007c001001a4c9400a802f06de009c023827100ea0ea419a81db03860fdc0f5865b271226ea006c0010219002eb7d8001040a0004af58015005e006400b813516e64c940b385d700fe18641ba850107ee1e1446c88d711ba21bc88887c30016174cb508be5049e1acc61891c906421774032815d0056374a005c0010262005400c81350232086410183fb00ca06bc0db82810b12087c2a2848d07b5002601791790f0a4ccc9b086050dfe193a003c05100030004007802e8003002c0079325002600fc00c8549003a0584462916b119a205c006866b000e0004004807700764e5c11585dd0bbe020438194ff0cfa4cfc0f18edd015e09ec0d3949080271b9c01d400d801e001c99280a28017000400587b5001e4c9404f80410001002e000800d261e0002003c005003a003c99280cf0002008c00580070026))) (q (ReplayFast.packedGroup 3 0x5c00993250a02003c3c288d910de00142ee82290e31001600080050032002409e8017001e1e1446b919b000e4c94086801b1352175400580fb02da05c40fb800700264c9400c8025000e4c942e64005800200640058009027a005c007878511b221bc0038013264a00140a391c90bba043400d801101f605b40b881f715ba14ac052400f800e00640099325000a19841ba8147001e236443791c902be0292007c00106ea0014003866106de04d400a9179003a2b7414b954903aa034c06a83df07f6019a003c0010032002409e801700264c94002801501e2001ca2b800f0f0a45e41b78375008e2b74b4895e703de) (q (ReplayFast.packedGroup 1 0x14057800100261bec00c850100062dcc0b8816d000a00bc9928009027a003400d801f0bba07dc06e4005800e002c99285d70002001c00c8009027a) (ReplayFast.packedGroup 0 0x30002040a001c00b264a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34924 : (runProg 6 (evenMask 217) (s34924,get4 s34924 0) p34924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h94 h96 h103 h104 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,Z7576,(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4688 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5867,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,Z6923,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z166 68),Z3758,(R (R Z7760 u47 47) u94 94),(R u68 Z166 68)⟩,⟨Z1158,(R Z5196 u26 26),Z1158,Z1158⟩,⟨(R u104 Z2076 104),Z6214,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7079 u47 47),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4176,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),(R Z5387 u26 26),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,(R Z6484 u47 47),Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R Z7247 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4414,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5686,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2454,Z6734,Z2454,Z2454⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7434 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3581,(R Z7633 u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4724,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6002,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),(R Z6958 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,(R Z7793 u64 64),(R u65 Z208 65)⟩,⟨Z1181,Z5255,Z1181,Z1181⟩,⟨(R u106 Z2166 106),(R Z6290 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2900,(R Z7125 u47 47),Z2900,Z2900⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4258 u26 26),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1394,(R (R Z5403 u26 26) u114 114),Z1394,Z1394⟩,⟨(R u106 Z2281 106),(R Z6554 u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3077 u64 64),(R Z7286 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4502,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5795,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u104 Z2495 104),Z6797,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3295,Z7459,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R Z7666 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5080 u26 26),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z1964 104),Z6070,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2752 117),(R Z6996 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z264,Z3866,(R (R Z7831 u47 47) u64 64),Z264⟩,⟨(R u96 Z1222 96),(R Z5302 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2186 106),(R Z6348 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2930 121),Z7177,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4292 u26 26) u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1433 96),Z5531,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2346,(R Z6618 u47 47),Z2346,Z2346⟩,⟨Z3098,(R Z7333 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),Z4612,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R Z5817 u114 114),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,(R Z6839 u94 94),Z2613,Z2613⟩,⟨Z3331,(R Z7488 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,(R Z7717 u64 64),(R u4 Z146 4)⟩,⟨(R Z1123 u94 94),Z5164,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2022 103),Z6134,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2788 117),(R Z7031 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4126 u26 26),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5337 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6418,Z2225,Z2225⟩,⟨Z2946,(R Z7199 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4385,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1496 u94 94),(R Z5575 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6694,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3158,(R Z7394 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z916 u114 114),Z4647,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1805,(R Z5842 u114 114),Z1805,Z1805⟩,⟨Z2668,Z6901,Z2668,Z2668⟩,⟨Z3384,(R Z7527 u94 94),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7587 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4692 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5954,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2710,Z6934,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z170 68),Z3763,(R (R Z7765 u64 64) u94 94),(R u68 Z170 68)⟩,⟨Z1163,(R Z5203 u26 26),Z1163,Z1163⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2866,(R Z7085 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z422 65),Z4186,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1379 91),(R (R Z5391 u26 26) u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2264 u42 42),(R Z6494 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3036 121),(R (R Z7254 u47 47) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4420,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1594,(R Z5693 u114 114),Z1594,Z1594⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6750,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),(R Z7441 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R Z7643 u94 94),(R u65 Z27 65)⟩,⟨Z1023,Z4729,Z1023,Z1023⟩,⟨Z1933,Z6022,Z1933,Z1933⟩,⟨(R u117 Z2739 117),(R Z6972 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,(R Z7802 u64 64),(R u65 Z218 65)⟩,⟨Z1192,Z5281,Z1192,Z1192⟩,⟨(R u106 Z2174 106),Z6302,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2904 104),(R (R Z7134 u47 47) u94 94),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4268 u26 26),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R Z5407 u26 26) u114 114),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2295,(R (R Z6568 u64 64) u94 94),Z2295,Z2295⟩,⟨Z3086,(R Z7290 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z722 15),Z4510,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1657 96),Z5800,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u104 Z2500 104),(R Z6805 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3301,Z7469,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7682 u47 47),Z88⟩,⟨Z1081,(R Z5084 u26 26),Z1081,Z1081⟩,⟨(R u104 (R u103 Z2005 103) 104),(R Z6090 u47 47),(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u53 Z2756 53),Z7004,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,Z3875,(R Z7845 u64 64),Z277⟩,⟨Z1231,Z5308,Z1231,Z1231⟩,⟨Z2198,(R Z6362 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R Z7185 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4300 u26 26),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1448,Z5556,Z1448,Z1448⟩,⟨Z2351,Z6638,Z2351,Z2351⟩,⟨Z3102,(R Z7350 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z854 65),Z4624,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u114 114),(R Z5826 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2639,(R (R Z6847 u64 64) u94 94),Z2639,Z2639⟩,⟨Z3352,(R Z7502 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R Z7729 u64 64),(R u4 Z154 4)⟩,⟨(R Z1127 u94 94),Z5170,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6160 u47 47),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u53 Z2808 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4135,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1334,(R Z5355 u26 26),Z1334,Z1334⟩,⟨Z2232,(R Z6440 u47 47),Z2232,Z2232⟩,⟨(R u121 Z2973 121),(R Z7212 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4390,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1509,Z5583,Z1509,Z1509⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6702 u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3180 u64 64),(R Z7408 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z940,Z4654,Z940,Z940⟩,⟨(R u4 Z1822 4),Z5848,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,Z6906,Z2672,Z2672⟩,⟨Z3413,(R Z7538 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7602 u47 47),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4700,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5970,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2716 u114 114),Z6941,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3780,(R Z7773 u47 47),(R u68 Z174 68)⟩,⟨Z1172,(R Z5207 u26 26),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6246,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7104 u47 47),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1386 91),(R Z5395 u26 26),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2271 106),Z6514,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7262 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4486,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1639 96),Z5698,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2483,(R Z6778 u64 64),Z2483,Z2483⟩,⟨Z3256,(R Z7449 u94 94),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7648 u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z5057 u26 26),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1947 u40 40),Z6034,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2743 117),(R Z6979 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3837,(R Z7814 u64 64),(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5286 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2178 106),Z6318,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2917 57),(R Z7151 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4282 u26 26),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1423 91),(R Z5411 u26 26),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2320,(R Z6590 u47 47),Z2320,Z2320⟩,⟨Z3090,(R Z7297 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u15 Z765 15),Z4594,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1689 65),Z5807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6820,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u96 Z3306 96),(R Z7480 u47 47),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3645,(R Z7688 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z5112,Z1093,Z1093⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z6100 u64 64),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u53 Z2760 53),(R Z7013 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,Z3879,(R Z7849 u47 47),Z310⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5312,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2215 u47 47),Z6386,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2938 121),Z7189,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4306 u26 26),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,(R Z5560 u114 114),Z1470,Z1470⟩,⟨(R u106 Z2375 106),(R Z6650 u64 64),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7360 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z887,Z4632,Z887,Z887⟩,⟨Z1789,Z5831,Z1789,Z1789⟩,⟨Z2658,(R Z6875 u47 47),Z2658,Z2658⟩,⟨Z3359,(R Z7509 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R Z7737 u94 94),(R u4 Z158 4)⟩,⟨Z1134,(R Z5182 u114 114),Z1134,Z1134⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6170,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u53 Z2821 53),(R Z7043 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R Z5359 u26 26),Z1338,Z1338⟩,⟨Z2236,Z6450,Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z7229,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4395,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1567 15),Z5676,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2430,Z6714,Z2430,Z2430⟩,⟨Z3195,(R Z7420 u47 47),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z948 91),Z4666,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1834 4),(R Z5856 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z6912,Z2678,Z2678⟩,⟨Z3420,(R Z7560 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R Z7627 u47 47),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z4714,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5986,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2724 53),(R Z6945 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3799,(R Z7788 u47 47),(R u1 Z186 1)⟩,⟨Z1177,Z5233,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6278,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2895 104),(R Z7115 u47 47),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4236,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1390 91),(R Z5399 u26 26),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R Z6530 u64 64),Z2276,Z2276⟩,⟨(R Z3073 u64 64),(R Z7275 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4494,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),Z5705,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u104 Z2488 104),Z6784,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3260,Z7454,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3603,Z7655,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z5071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1954 104),Z6050,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2748 117),Z6988,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3860,(R Z7826 u64 64),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),Z5291,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2182 106),(R Z6338 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2926 57),(R Z7169 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4286 u26 26),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5415 u26 26),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2336,(R Z6600 u64 64),Z2336,Z2336⟩,⟨Z3094,(R Z7306 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4604,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1706,Z5813,Z1706,Z1706⟩,⟨Z2576,Z6827,Z2576,Z2576⟩,⟨Z3311,Z7484,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,(R Z7702 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z5133,Z1114,Z1114⟩,⟨(R u103 Z2016 103),Z6114,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2781 117),Z7027,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5333 u26 26),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2221,(R Z6400 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7193,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4311 u26 26),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z5568,Z1485,Z1485⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6682,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z911,Z4640,Z911,Z911⟩,⟨(R u103 Z1797 103),Z5837,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,(R (R Z6882 u47 47) u64 64),Z2663,Z2663⟩,⟨Z3376,Z7520,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R (R Z7745 u47 47) u94 94),(R u68 Z162 68)⟩,⟨Z1151,Z5186,Z1151,Z1151⟩,⟨(R u104 Z2068 104),Z6190,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2836 117),(R Z7065 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4166 u114 114),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u91 Z1370 91),(R Z5382 u26 26),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2240,Z6462,Z2240,Z2240⟩,⟨(R u57 Z3001 57),(R Z7238 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4406,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5681 u114 114),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2439,(R Z6721 u94 94),Z2439,Z2439⟩,⟨(R Z3207 u94 94),Z7429,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4676 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1853 68),Z5863,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R Z6916 u64 64),Z2684,Z2684⟩,⟨Z3427,(R Z7566 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7577 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z4689 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5868,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2700,Z6927,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z167 68),Z3759,(R (R Z7762 u64 64) u94 94),(R u68 Z167 68)⟩,⟨Z1160,(R Z5200 u26 26),Z1160,Z1160⟩,⟨(R u104 Z2082 104),Z6218,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u117 Z2847 117),Z7080,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4178,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1376 91),(R Z5388 u26 26),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2250,Z6486,Z2250,Z2250⟩,⟨(R u121 Z3027 121),(R Z7248 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4415,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1588 96),(R Z5687 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2467,(R Z6738 u94 94),Z2467,Z2467⟩,⟨(R Z3233 u64 64),Z7435,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3582,(R Z7640 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z4725,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6964,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3826,(R Z7794 u47 47),(R u65 Z212 65)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨(R u106 Z2169 106),(R Z6292 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 Z2901 104),Z7126,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4265 u26 26),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z5404 u26 26) u114 114),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u106 Z2282 106),(R (R Z6558 u47 47) u94 94),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3083,(R Z7287 u47 47),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z716 15),Z4504,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5796 u114 114),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u104 Z2497 104),Z6799,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u96 Z3297 96),(R Z7460 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,(R Z7672 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,(R Z5081 u26 26),Z1070,Z1070⟩,⟨(R u104 Z1965 104),Z6074,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2753,(R (R Z6998 u47 47) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R Z7832 u64 64),(R u78 Z268 78)⟩,⟨(R u96 Z1223 96),Z5303,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2187 106),Z6350,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2931 121),(R Z7178 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4294 u26 26),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1438 96),Z5551,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,Z6622,Z2347,Z2347⟩,⟨Z3099,(R Z7340 u47 47),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z843 65),Z4616,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),Z5818,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z6843 u94 94),Z2623,Z2623⟩,⟨Z3337,Z7499,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3722,Z7723,(R u4 Z150 4)⟩,⟨(R Z1124 u94 94),Z5165,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2023 103),Z6138,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2789 117),Z7032,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4127 u26 26),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R Z5338 u26 26),Z1316,Z1316⟩,⟨Z2226,Z6422,Z2226,Z2226⟩,⟨(R u57 Z2947 57),Z7200,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4386,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1497 u94 94),(R Z5576 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2389 78),(R Z6697 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3177,(R (R Z7396 u47 47) u64 64),Z3177,Z3177⟩⟩,⟨⟨Z917,Z4648,Z917,Z917⟩,⟨(R u103 Z1808 103),Z5843,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,Z6902,Z2669,Z2669⟩,⟨Z3385,(R (R Z7528 u47 47) u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7593 u94 94),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1881 53),Z5958,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2713 u114 114),Z6935,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u68 Z171 68),Z3775,(R (R Z7766 u47 47) u94 94),(R u68 Z171 68)⟩,⟨Z1165,(R Z5204 u26 26),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6230 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7092 u47 47),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4188,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1381 91),(R Z5392 u26 26),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),Z6498,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3037 121),(R (R Z7256 u64 64) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4478,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u91 Z1597 91),(R Z5694 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6755,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3243,(R Z7443 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3587,(R Z7644 u94 94),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1942,(R Z6026 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z6973,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,(R Z7809 u47 47),(R u65 Z219 65)⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨(R u106 Z2175 106),Z6306,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2905 104),(R (R Z7136 u64 64) u94 94),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z493,(R Z4277 u26 26),Z493,Z493⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5408 u26 26),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2316 u47 47),Z6570,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3087,(R (R Z7291 u47 47) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4512,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5801,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2503,(R Z6815 u47 47),Z2503,Z2503⟩,⟨(R u96 Z3303 96),(R Z7471 u47 47),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,(R Z7684 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z5085 u26 26),Z1087,Z1087⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6092 u47 47),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u53 Z2757 53),Z7005,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z3876,(R Z7846 u47 47),Z281⟩,⟨Z1235,Z5309,Z1235,Z1235⟩,⟨Z2204,Z6370,Z2204,Z2204⟩,⟨(R u121 Z2935 121),Z7186,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4302 u26 26),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,Z5557,Z1450,Z1450⟩,⟨Z2356,(R Z6642 u47 47),Z2356,Z2356⟩,⟨Z3103,(R Z7352 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z859,(R Z4626 u114 114),Z859,Z859⟩,⟨Z1765,(R Z5827 u114 114),Z1765,Z1765⟩,⟨Z2646,(R Z6853 u47 47),Z2646,Z2646⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R (R Z7731 u47 47) u64 64),(R u4 Z155 4)⟩,⟨(R Z1128 u94 94),Z5171,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6162,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u53 Z2810 53),(R Z7036 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4142,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1335 u94 94),(R Z5356 u26 26),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,Z6442,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7214 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4391,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5584,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u78 Z2394 78),(R (R Z6706 u47 47) u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3181 u64 64),(R Z7410 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),Z4656,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z5852,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,(R Z6907 u94 94),Z2674,Z2674⟩,⟨Z3415,(R Z7545 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4702,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2717,Z6942,Z2717,Z2717⟩⟩,⟨⟨Z175,Z3784,(R Z7779 u47 47),Z175⟩,⟨Z1174,(R Z5229 u114 114),Z1174,Z1174⟩,⟨(R u121 Z2121 121),Z6262,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7106 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1387 91),(R Z5396 u26 26),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),Z6518,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7263,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4488,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1640 96),Z5699,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u104 Z2485 104),Z6779,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3257,(R (R Z7450 u47 47) u94 94),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z7649 u47 47) u94 94),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5061,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u40 40),Z6038,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2744 117),(R Z6981 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3854,(R (R Z7816 u47 47) u64 64),(R Z250 u14 14)⟩,⟨(R u96 Z1210 96),Z5287,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2179 106),Z6322,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2918 57),(R Z7155 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4283 u26 26),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1424 91),(R Z5412 u26 26),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2321 u47 47),(R Z6592 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3091,Z7298,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z767 15),Z4596,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1692 65),Z5809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6824,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u96 Z3308 96),Z7481,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,(R Z7693 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,Z5113,Z1103,Z1103⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6102,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u53 Z2761 53),(R Z7015 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3880,(R (R Z7850 u47 47) u64 64),(R u103 Z317 103)⟩,⟨(R u121 Z1268 121),(R Z5328 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z6390 u47 47),Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z7190,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4307 u26 26),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,Z5563,Z1471,Z1471⟩,⟨(R u78 Z2378 78),(R Z6652 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7361 u64 64) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z888 u26 26),Z4634,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1790 u39 39),Z5833,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2660,(R Z6877 u64 64),Z2660,Z2660⟩,⟨Z3372,Z7510,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3735,(R (R Z7738 u47 47) u94 94),(R u68 Z159 68)⟩,⟨Z1135,Z5183,Z1135,Z1135⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6174,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u117 Z2833 117),Z7048,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4160,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1339 u94 94),(R Z5360 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,(R Z6454 u94 94),Z2237,Z2237⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7234,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4396,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1568,Z5677,Z1568,Z1568⟩,⟨(R u103 Z2432 103),Z6716,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3198,(R Z7422 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z952 91),Z4668,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1838 4),(R Z5860 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,Z6913,Z2679,Z2679⟩,⟨Z3422,(R Z7561 u47 47),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7629 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4716,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5990 u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2725 53),(R Z6949 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3801,Z7789,(R u65 Z202 65)⟩,⟨Z1178,Z5250,Z1178,Z1178⟩,⟨(R u121 Z2128 121),(R Z6282 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2897 104),Z7116,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4238,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1391 91),(R Z5400 u26 26),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2278,(R Z6532 u64 64),Z2278,Z2278⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4496,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1650 96),Z5706,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u104 Z2491 104),Z6789,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3261,Z7456,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3604,(R Z7657 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5074 u26 26),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1961 104),Z6054,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2749 117),(R Z6989 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3861,(R Z7827 u47 47),(R u78 Z256 78)⟩,⟨(R u96 Z1217 96),Z5296,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2183 106),(R Z6340 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2927 57),(R (R Z7171 u47 47) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R Z4288 u26 26),Z546,Z546⟩,⟨(R u91 Z1429 91),(R Z5416 u26 26),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z6602,Z2342,Z2342⟩,⟨Z3095,(R Z7319 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4606,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨Z2581,(R Z6828 u64 64),Z2581,Z2581⟩,⟨Z3317,(R Z7485 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3675,(R Z7704 u64 64),(R u4 Z143 4)⟩,⟨Z1115,Z5134,Z1115,Z1115⟩,⟨(R u103 Z2018 103),Z6118,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2782 117),(R Z7028 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5334 u26 26) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,Z6402,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7195,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4312 u26 26),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z5570,Z1487,Z1487⟩,⟨(R u78 Z2383 78),(R Z6686 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7380 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4642,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1799,(R Z5838 u114 114),Z1799,Z1799⟩,⟨Z2665,(R Z6883 u64 64),Z2665,Z2665⟩,⟨Z3378,(R Z7521 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R (R Z7747 u64 64) u94 94),(R u68 Z163 68)⟩,⟨Z1152,Z5191,Z1152,Z1152⟩,⟨(R u104 Z2070 104),Z6198,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2843 117),(R Z7067 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,(R Z4168 u114 114),Z387,Z387⟩,⟨(R u91 Z1372 91),(R Z5383 u26 26),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z7239,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4408,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1581 96),Z5683,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2441 103),Z6722,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3208 u94 94),Z7430,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z966,(R Z4678 u114 114),Z966,Z966⟩,⟨(R u68 Z1854 68),Z5864,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,Z6917,Z2691,Z2691⟩,⟨Z3465,Z7567,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7585 u47 47),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R Z4690 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5871,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2701,(R Z6929 u47 47),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z168 68),Z3761,(R (R Z7763 u47 47) u94 94),(R u68 Z168 68)⟩,⟨Z1161,(R Z5201 u26 26),Z1161,Z1161⟩,⟨Z2083,(R Z6222 u47 47),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7081 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1377 91),(R Z5389 u26 26),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2259,(R Z6490 u64 64),Z2259,Z2259⟩,⟨(R u121 Z3028 121),(R Z7252 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4416,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u91 Z1590 91),Z5691,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6745 u47 47),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7437,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,Z7641,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z4727,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1929,Z6014,Z1929,Z1929⟩,⟨(R u117 Z2737 117),(R Z6968 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3827,(R (R Z7795 u47 47) u64 64),(R u65 Z213 65)⟩,⟨Z1186,Z5257,Z1186,Z1186⟩,⟨(R u106 Z2171 106),Z6294,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u104 Z2902 104),(R Z7127 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4266 u26 26),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R Z5405 u26 26) u114 114),(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R u106 Z2284 106),(R Z6562 u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3084,Z7288,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z717 15),Z4506,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5797,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u104 Z2498 104),Z6801,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u96 Z3299 96),(R Z7465 u47 47),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,(R Z7679 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R (R Z5082 u26 26) u114 114),Z1076,Z1076⟩,⟨(R u104 Z1966 104),Z6082,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2754 53),(R Z6999 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R Z7843 u47 47),(R u78 Z269 78)⟩,⟨(R u96 Z1226 96),Z5305,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2188 106),Z6354,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2932 121),Z7179,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4296 u26 26),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1439 96),Z5552,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,(R Z6626 u64 64),Z2348,Z2348⟩,⟨Z3100,(R Z7342 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z845 65),Z4620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),Z5821,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z6844 u94 94),Z2634,Z2634⟩,⟨Z3341,(R Z7500 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R Z7726 u64 64),(R u4 Z152 4)⟩,⟨Z1125,Z5167,Z1125,Z1125⟩,⟨(R u103 Z2029 103),Z6142,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2806,(R Z7033 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),(R Z4128 u26 26),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z5339 u26 26),Z1328,Z1328⟩,⟨Z2228,Z6430,Z2228,Z2228⟩,⟨(R u57 Z2948 57),(R Z7201 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z595,Z4387,Z595,Z595⟩,⟨(R Z1498 u94 94),Z5577,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u106 Z2391 106),(R Z6698 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3178,(R Z7397 u64 64),Z3178,Z3178⟩⟩,⟨⟨Z924,(R Z4650 u114 114),Z924,Z924⟩,⟨Z1815,Z5845,Z1815,Z1815⟩,⟨Z2670,Z6903,Z2670,Z2670⟩,⟨Z3388,(R (R Z7530 u64 64) u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R (R Z7594 u47 47) u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5962,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2714 u114 114),(R Z6936 u94 94),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3776,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u68 Z172 68)⟩,⟨Z1166,(R Z5205 u26 26),Z1166,Z1166⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6232 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2881 u64 64),Z7093,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4190 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1384 91),(R Z5393 u26 26),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2269 106),Z6502,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7260,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4482,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1637 96),(R Z5695 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6761 u47 47),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3244,(R Z7444 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7645 u94 94),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4731,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1944,(R Z6028 u64 64),Z1944,Z1944⟩,⟨(R u117 Z2741 117),Z6977,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3833,(R Z7811 u64 64),Z225⟩,⟨(R Z1203 u32 32),Z5284,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2176 106),(R Z6310 u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2907,(R Z7142 u47 47),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z500 15),(R Z4278 u26 26),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5409 u26 26),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2318 u47 47),Z6574,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3088,(R Z7292 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4590,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1659,(R Z5802 u114 114),Z1659,Z1659⟩,⟨Z2507,(R Z6817 u64 64),Z2507,Z2507⟩,⟨Z3304,Z7472,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,(R (R Z7686 u47 47) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z5086 u26 26),Z1088,Z1088⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6094,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u53 Z2758 53),(R Z7006 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3877,(R (R Z7847 u47 47) u64 64),(R u15 Z289 15)⟩,⟨(R u57 Z1253 57),Z5310,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2210 u47 47),Z6374,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2936 121),(R Z7187 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4304 u26 26),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1453,Z5558,Z1453,Z1453⟩,⟨Z2362,(R Z6644 u47 47),Z2362,Z2362⟩,⟨Z3104,(R Z7353 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z864,(R Z4628 u114 114),Z864,Z864⟩,⟨(R Z1787 u39 39),Z5828,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2647,(R Z6855 u64 64),Z2647,Z2647⟩,⟨Z3355,Z7507,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3730,(R Z7732 u64 64),(R u4 Z156 4)⟩,⟨Z1129,Z5173,Z1129,Z1129⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z6166 u64 64),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4144,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1336 u94 94),(R (R Z5357 u26 26) u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2234,(R Z6446 u64 64),Z2234,Z2234⟩,⟨(R u121 Z2976 121),(R Z7226 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4392,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),Z5585,(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2428,(R (R Z6708 u47 47) u64 64),Z2428,Z2428⟩,⟨(R Z3182 u64 64),(R Z7413 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z942 u27 27),Z4658,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),(R Z5853 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,Z6908,Z2675,Z2675⟩,⟨Z3417,(R Z7549 u47 47),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7615 u47 47),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4704,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z5978,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2718 u114 114),(R Z6943 u47 47),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3787,Z7780,(R u1 Z176 1)⟩,⟨Z1175,Z5231,Z1175,Z1175⟩,⟨(R u121 Z2123 121),Z6266,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2891 104),(R Z7108 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨(R u91 Z1388 91),(R (R Z5397 u26 26) u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2273,(R Z6524 u47 47),Z2273,Z2273⟩,⟨Z3052,(R Z7264 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4490 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1641 96),Z5701,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2486,Z6781,Z2486,Z2486⟩,⟨Z3258,(R Z7451 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3598,(R Z7650 u94 94),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5065,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u40 40),Z6042,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2745 117),(R Z6982 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z3858,(R Z7817 u64 64),Z251⟩,⟨Z1212,Z5289,Z1212,Z1212⟩,⟨(R u106 Z2180 106),Z6330,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2921 57),(R Z7166 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4284 u26 26),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5413 u26 26),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2325,Z6594,Z2325,Z2325⟩,⟨Z3092,Z7302,Z3092,Z3092⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4598 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1698 65),Z5810,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6825,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u96 Z3309 96),(R Z7482 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,(R (R Z7694 u47 47) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,Z5130,Z1105,Z1105⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6106,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u53 Z2762 53),Z7018,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3881,(R Z7851 u64 64),(R u103 Z323 103)⟩,⟨(R u121 Z1270 121),(R Z5331 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6394,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z7191,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4308 u26 26),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,Z5564,Z1472,Z1472⟩,⟨(R u106 Z2379 106),Z6674,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7365,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z895,Z4636,Z895,Z895⟩,⟨Z1793,Z5835,Z1793,Z1793⟩,⟨Z2661,(R Z6878 u47 47),Z2661,Z2661⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R Z7739 u94 94),(R u68 Z160 68)⟩,⟨Z1137,Z5184,Z1137,Z1137⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6178,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u117 Z2834 117),(R Z7050 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4162,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1340 u94 94),(R Z5361 u26 26),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,(R Z6456 u94 94),Z2238,Z2238⟩,⟨Z2999,(R Z7235 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z651 u79 79),(R Z4398 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1569 15),Z5678,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2435 103),Z6717,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3205,(R Z7424 u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z954 91),Z4672,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1848 68),(R Z5861 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R Z6914 u47 47),Z2681,Z2681⟩,⟨Z3424,(R Z7563 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R (R Z7631 u47 47) u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4720,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5994,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2728 53),Z6950,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R Z7790 u64 64),(R u65 Z206 65)⟩,⟨Z1179,Z5251,Z1179,Z1179⟩,⟨(R u106 Z2163 106),(R Z6284 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2898,(R Z7117 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4240,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1392 91),(R Z5401 u26 26),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2279 106),(R Z6538 u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3075 u64 64),Z7283,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4498,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1651 96),Z5707,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2493,(R Z6790 u47 47),Z2493,Z2493⟩,⟨Z3263,Z7457,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R Z7659 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5076 u26 26),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z1962 104),Z6058,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2750 117),(R Z6991 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3862,(R Z7829 u64 64),(R u78 Z262 78)⟩,⟨(R u96 Z1219 96),(R Z5300 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2184 106),Z6342,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2928 57),(R Z7172 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4289 u26 26) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1431 96),(R Z5417 u26 26),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2344,Z6610,Z2344,Z2344⟩,⟨Z3096,(R Z7329 u47 47),Z3096,Z3096⟩⟩,⟨⟨Z811,Z4608,Z811,Z811⟩,⟨(R Z1734 u42 42),Z5815,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2582,(R Z6836 u47 47),Z2582,Z2582⟩,⟨Z3321,(R Z7486 u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3716,(R Z7711 u64 64),(R u4 Z144 4)⟩,⟨Z1118,Z5135,Z1118,Z1118⟩,⟨(R u103 Z2020 103),Z6122,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2783 117),Z7029,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3885,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5335 u26 26),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z7197,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4374,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,(R Z5573 u114 114),Z1490,Z1490⟩,⟨(R u78 Z2384 78),(R Z6688 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),Z4644,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z1802 103),(R Z5839 u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,(R Z6898 u47 47),Z2666,Z2666⟩,⟨Z3380,(R Z7522 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3749,(R (R Z7753 u64 64) u94 94),(R u68 Z164 68)⟩,⟨Z1153,Z5192,Z1153,Z1153⟩,⟨(R u104 Z2072 104),Z6202,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7071,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R (R Z5384 u26 26) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7244,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4410,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1583 96),Z5684,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2444 103),(R Z6728 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3209 u94 94),(R Z7431 u47 47),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z970,(R Z4682 u114 114),Z970,Z970⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5865,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2697,Z6921,Z2697,Z2697⟩,⟨Z3470,(R Z7568 u94 94),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7586,(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4691 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5872,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2709,(R Z6931 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z169 68),Z3762,(R Z7764 u94 94),(R u68 Z169 68)⟩,⟨Z1162,(R (R Z5202 u26 26) u114 114),Z1162,Z1162⟩,⟨(R u57 Z2095 57),(R Z6224 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z7084,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),Z4184,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1378 91),(R Z5390 u26 26),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,(R Z6492 u64 64),Z2261,Z2261⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7253 u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4419,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1592 91),Z5692,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6747 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7439,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,(R Z7642 u64 64),(R u65 Z26 65)⟩,⟨Z1018,Z4728,Z1018,Z1018⟩,⟨Z1931,(R Z6018 u47 47),Z1931,Z1931⟩,⟨(R u117 Z2738 117),(R Z6970 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3828,(R Z7796 u64 64),(R u65 Z214 65)⟩,⟨Z1189,Z5278,Z1189,Z1189⟩,⟨(R u106 Z2173 106),Z6298,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2903,(R Z7133 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4267 u26 26),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R Z5406 u26 26) u114 114),(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨Z2293,(R (R Z6566 u64 64) u94 94),Z2293,Z2293⟩,⟨Z3085,(R Z7289 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z719 15),Z4508,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5798,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2499,(R Z6803 u47 47),Z2499,Z2499⟩,⟨(R u96 Z3300 96),(R Z7467 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R Z7681 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R Z5083 u26 26),Z1079,Z1079⟩,⟨Z1975,Z6086,Z1975,Z1975⟩,⟨(R u53 Z2755 53),(R (R Z7000 u64 64) u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3874,Z7844,(R u78 Z274 78)⟩,⟨(R u96 Z1228 96),Z5306,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7183,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4298 u26 26),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5555,Z1447,Z1447⟩,⟨Z2350,Z6634,Z2350,Z2350⟩,⟨Z3101,(R Z7343 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z849 65),Z4622,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),Z5822,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,(R (R Z6845 u47 47) u94 94),Z2635,Z2635⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R Z7727 u47 47),(R u4 Z153 4)⟩,⟨(R Z1126 u94 94),Z5168,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6158 u47 47),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u53 Z2807 53),(R Z7034 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5354 u26 26),Z1329,Z1329⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7206,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4388,Z599,Z599⟩,⟨Z1499,Z5582,Z1499,Z1499⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6700 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3179 u64 64),Z7402,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4652 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨Z2671,Z6905,Z2671,Z2671⟩,⟨Z3412,(R Z7536 u47 47),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R (R Z7596 u64 64) u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4698,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),Z5966,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2715 u114 114),Z6937,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3778,(R (R Z7768 u64 64) u94 94),(R u68 Z173 68)⟩,⟨Z1169,(R Z5206 u26 26),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6234,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7094 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1385 91),(R Z5394 u26 26),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2270 106),Z6506,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),Z7261,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4484,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1638 96),(R Z5697 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u104 Z2482 104),(R Z6763 u64 64),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3247,(R Z7448 u94 94),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7647 u94 94),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1946 u40 40),Z6030,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2742 117),Z6978,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3835,(R Z7812 u47 47),Z228⟩,⟨(R Z1207 u32 32),Z5285,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2177 106),Z6314,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),(R Z7144 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4280 u26 26),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5410 u26 26),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2319 u47 47),Z6582,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3089,Z7296,Z3089,Z3089⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5806 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6819 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u96 Z3305 96),(R Z7473 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3644,(R Z7687 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R Z5087 u26 26),Z1090,Z1090⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6098 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u53 Z2759 53),(R Z7008 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3878,(R Z7848 u64 64),(R Z304 u39 39)⟩,⟨(R u57 Z1254 57),Z5311,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u47 47),Z6382,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2937 121),Z7188,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4305 u26 26),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,Z5559,Z1469,Z1469⟩,⟨(R (R Z2373 u14 14) u42 42),Z6646,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3105,(R (R Z7359 u47 47) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z885 u26 26),Z4630,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1788 u39 39),Z5830,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2649,(R Z6860 u47 47),Z2649,Z2649⟩,⟨Z3357,Z7508,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,(R Z7736 u94 94),(R u4 Z157 4)⟩,⟨Z1132,Z5176,Z1132,Z1132⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6168 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u53 Z2819 53),Z7042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4154,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1337 u94 94),(R Z5358 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2235,(R Z6448 u64 64),Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7228 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4394,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨(R u103 Z2429 103),(R Z6710 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3183,Z7418,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z945 91),Z4660,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1833 4),(R Z5855 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,Z6910,Z2677,Z2677⟩,⟨Z3418,(R Z7558 u47 47),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R Z7626 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z4708,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5982,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6944,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3789,Z7787,(R u1 Z180 1)⟩,⟨Z1176,Z5232,Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z6274,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2893 104),Z7113,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z440,(R Z4230 u114 114),Z440,Z440⟩,⟨(R u91 Z1389 91),(R Z5398 u26 26),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2274,Z6526,Z2274,Z2274⟩,⟨Z3072,(R Z7269 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z706 15),(R Z4492 u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1642 96),Z5703,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2487,(R Z6783 u94 94),Z2487,Z2487⟩,⟨Z3259,(R (R Z7452 u64 64) u94 94),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R (R Z7651 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z5069,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z1951 104),Z6046,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2747 117),Z6983,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3859,(R Z7824 u47 47),(R Z253 u14 14)⟩,⟨(R u96 Z1213 96),Z5290,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2181 106),Z6334,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2922 57),(R Z7167 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4285 u26 26),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5414 u26 26),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2334,(R Z6598 u64 64),Z2334,Z2334⟩,⟨Z3093,(R Z7304 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4602,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1700 65),Z5812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6826 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3310 96),(R Z7483 u47 47),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R (R Z7696 u64 64) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z5131,Z1108,Z1108⟩,⟨(R u103 Z2014 103),Z6110,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2763 53),(R Z7021 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,(R (R Z7852 u47 47) u64 64),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R Z5332 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R Z6398 u64 64),Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7192 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4310 u26 26),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,Z5565,Z1473,Z1473⟩,⟨(R u106 Z2380 106),(R Z6680 u47 47),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z901,Z4638,Z901,Z901⟩,⟨(R u103 Z1796 103),Z5836,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,(R Z6880 u64 64),Z2662,Z2662⟩,⟨Z3375,(R Z7512 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R (R Z7740 u64 64) u94 94),(R u68 Z161 68)⟩,⟨Z1146,Z5185,Z1146,Z1146⟩,⟨(R u104 Z2067 104),Z6182,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7052 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4164,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u91 Z1368 91),(R Z5362 u26 26),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2239,Z6458,Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z7237 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4400 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u15 Z1573 15),Z5679,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u103 Z2438 103),Z6719,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3206 u94 94),Z7425,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4674 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5862 u114 114),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2683,Z6915,Z2683,Z2683⟩,⟨Z3425,(R (R Z7565 u47 47) u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z7632 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4722,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z5998,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),(R Z6956 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3806,(R Z7791 u47 47),(R u65 Z207 65)⟩,⟨Z1180,(R Z5252 u114 114),Z1180,Z1180⟩,⟨(R u106 Z2164 106),Z6286,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2899 104),Z7123,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u78 Z472 78),Z4248,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1393 91),(R Z5402 u26 26),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2280 106),(R Z6550 u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3076,Z7285,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z711 15),Z4500,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1652 96),Z5794,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u104 Z2494 104),(R Z6792 u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u96 Z3294 96),(R Z7458 u47 47),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R Z7664 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5079 u26 26),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1963 104),(R Z6062 u94 94),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2751 117),(R Z6992 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3863,(R Z7830 u47 47),(R u78 Z263 78)⟩,⟨Z1221,(R Z5301 u114 114),Z1221,Z1221⟩,⟨(R u106 Z2185 106),(R Z6346 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2929 57),Z7173,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4290 u26 26) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1432 96),Z5530,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2345,Z6614,Z2345,Z2345⟩,⟨Z3097,(R Z7331 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z814 1),Z4610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5816,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,(R Z6838 u64 64),Z2585,Z2585⟩,⟨Z3327,(R (R Z7487 u47 47) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3718,(R Z7715 u47 47),(R u4 Z145 4)⟩,⟨Z1121,Z5136,Z1121,Z1121⟩,⟨(R u103 Z2021 103),Z6126,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2787 117),(R Z7030 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5336 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z7198,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4376,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1495 u94 94),(R Z5574 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 Z2386 106),(R Z6692 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7392 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z915 u114 114),Z4645,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1803 103),(R Z5841 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,(R Z6900 u64 64),Z2667,Z2667⟩,⟨Z3382,(R Z7526 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R Z7759 u94 94),(R u68 Z165 68)⟩,⟨Z1155,(R Z5194 u26 26),Z1155,Z1155⟩,⟨(R u104 Z2073 104),Z6206,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2845 117),Z7077,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4174,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1374 91),(R Z5386 u26 26),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2247,(R Z6482 u47 47),Z2247,Z2247⟩,⟨(R u57 Z3011 57),(R Z7245 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4412,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5685,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2450 u79 79),(R Z6730 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3211,(R Z7433 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z973 4),(R Z4686 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z5866,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,(R Z6922 u94 94),Z2698,Z2698⟩,⟨Z3471,(R Z7575 u47 47),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34924 ok34924)
