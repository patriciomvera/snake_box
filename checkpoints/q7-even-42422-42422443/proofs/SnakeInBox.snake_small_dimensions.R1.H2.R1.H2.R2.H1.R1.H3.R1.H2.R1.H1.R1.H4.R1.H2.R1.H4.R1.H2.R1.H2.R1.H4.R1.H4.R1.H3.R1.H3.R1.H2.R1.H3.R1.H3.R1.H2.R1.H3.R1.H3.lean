import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s24940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 954858784151945262) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 1130511268005314572) (lf 5436465227) (lf 5436465227)) (node (lf 8892402629997261095088) (lf 140747018305550) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1646737) (lf 981883680853491719) (lf 1646737) (lf 1646737)) (node (lf 11879702673) (lf 9372062981116543303732) (lf 11879702673) (lf 11879702673)) (node (lf 5839052823) (lf 124805575901216) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 855768595756974106) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645284720644) (lf 981901276059746388) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1405189058262794264) (lf 1080983764853276748) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1040463) (lf 104460248924220) (lf 1040463) (lf 1040463)) (node (lf 3383707) (lf 936849882932019256) (lf 3383707) (lf 3383707))) (node (node (lf 516119) (lf 8043564137036567134252) (lf 516119) (lf 516119)) (node (lf 55531042086981) (lf 9372026969911710318676) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 7674584201973245181964) (lf 909387) (lf 909387)) (lf 3342661))) (node (node (node (lf 1204359) (lf 95666437472263) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 981880382990008366) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716465226405969936) (lf 1022425976594284558) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007267) (lf 738671705165398036) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 102263641899066) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 8043735281518988918842) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 17181925408) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812360888) (lf 101159096746016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214797333) (lf 981902375437156438) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 981901273039798350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859779) (lf 1022424880303865918) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 1153049061109858372) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 94563235102764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 9298276023513268551766) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1663147) (lf 8560262104693537964044) (lf 1663147) (lf 1663147)) (lf 3260753))) (node (node (node (lf 1220741) (lf 94567060504620) (lf 1220741) (lf 1220741)) (node (lf 61027123601455) (lf 7896044232040197341236) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 1130511268542185492) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 1153029266679037972) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957263) (lf 126452897726540) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1116994970223149114) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885001) (lf 1022413883576811558) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347516) (lf 792723698397610020) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111123) (lf 126452763508836) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 1144034160575987790) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 140754334302278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440941)) (node (node (lf 11745419427) (lf 8043744281021662281772) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 1117019159478976612) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8117243010447808053262) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 598033) (lf 95666437914670) (lf 598033) (lf 598033)) (node (lf 8781505959783715651726) (lf 9371900851529957670964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771141) (lf 1044959918186889238) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523817079) (lf 1044917583901622294) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 126450682937351) (lf 3422724115) (lf 3422724115)) (node (lf 16577405079) (lf 139646433083468) (lf 16577405079) (lf 16577405079)) (node (lf 1810651) (lf 936845486160740400) (lf 1810651) (lf 1810651)) (node (lf 17249067249) (lf 7674737337554715590692) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214813711) (lf 1144040758115811430) (lf 2214813711) (lf 2214813711)) (node (lf 17181425848) (lf 8043744303011894837332) (lf 17181425848) (lf 17181425848)) (node (lf 108807751488355205487591464) (lf 6124958620587021942796) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309881)) (node (node (lf 11342766245) (lf 810743597149618222) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 9372081028500401651824) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 6789140487533087719438) (lf 17114718383) (lf 17114718383)) (lf 3457387)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 11745452171) (lf 1080959575597367342) (lf 11745452171) (lf 11745452171)) (node (lf 5436465167) (lf 140752723214348) (lf 5436465167) (lf 5436465167)) (node (lf 974965) (lf 7305793436785970806798) (lf 974965) (lf 974965))) (node (node (lf 7379454317793767374980) (lf 1035926879402246196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686289) (lf 102261292892218) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 124806918242336) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 828752495148040224) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295441557) (lf 1035944471588290644) (lf 14295441557) (lf 14295441557)) (node (lf 1515689) (lf 126450683117644) (lf 1515689) (lf 1515689)) (node (lf 17248755921) (lf 124807857881148) (lf 17248755921) (lf 17248755921)) (node (lf 3260681) (lf 882809985133166652) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 810742496161595436) (lf 2885984291) (lf 2885984291)) (node (lf 954873085387358340) (lf 9150566962934502342742) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958125) (lf 1153012773467504652) (lf 1958125) (lf 1958125)) (lf 3293511))) (node (node (node (lf 1335435) (lf 783720902088310828) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 9298140893534214635566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1044959917650018318) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 140747420729364) (lf 2023651) (lf 2023651))) (node (node (lf 11611021453) (lf 1144016568860000314) (lf 11611021453) (lf 11611021453)) (node (lf 31339638579237) (lf 9371900854828492554298) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384981) (lf 1022418281489170468) (lf 14564384981) (lf 14564384981)) (node (lf 9445854496202495295672) (lf 882809985133166624) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5972959257) (lf 1080981567239487574) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 1144030862041055310) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280612) (lf 1044959920871243838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 1153049061915164752) (lf 3277089) (lf 3277089))) (node (node (lf 6641602578041397330052) (lf 1116987273641558060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1080983764853358682) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 6051198666989325418510) (lf 7584194637) (lf 7584194637)) (lf 3490133))) (node (node (node (lf 122887) (lf 1135001673023848492) (lf 122887) (lf 122887)) (node (lf 91277957880799342247591950) (lf 954862082686812212) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 51133264076869) (lf 1022435872601735188) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 6493947550754970746902) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288604689) (lf 138547391594572) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 9372026955618059157562) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584816600607743361050) (lf 1022424878693253158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606975724) (lf 1153018272636338212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 981886983751221386) (lf 131950455947364) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 138546787418190) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498697) (lf 140752723771472) (lf 57731273498697) (lf 57731273498697)) (lf 3457327)) (node (node (lf 8486285992611741450374) (lf 9298140892434703007788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 1135039055815114852) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 7010456380421731205134) (lf 7584210991) (lf 7584210991)) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 1116988373152940039) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 9150566944242804670516) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 1022407285701640218) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 131950455947342) (lf 10403094675) (lf 10403094675)) (node (lf 16577454231) (lf 1035944469373550668) (lf 16577454231) (lf 16577454231)) (node (lf 1810645) (lf 140752723509296) (lf 1810645) (lf 1810645)) (node (lf 17249050873) (lf 6789194543922755797030) (lf 17249050873) (lf 17249050873))) (node (node (lf 4228128791) (lf 1144046255673950320) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 981901273710936148) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803241) (lf 1152999579327774732) (lf 136905372803241) (lf 136905372803241)) (lf 3440955)) (node (node (lf 11879653541) (lf 7896044228741662457902) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1022395190134030348) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 1153011674090078222) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 33538393350187) (lf 8043735274921919152174) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523156041) (lf 1022407284896333838) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 1153030365788028942) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 1135006071070359604) (lf 9597722763) (lf 9597722763)) (node (lf 8855234388183685070992) (lf 954865381221711930) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108004270019068054) (lf 138001460477984) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775325369) (lf 140748494503968) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777027746147745798) (lf 1117009264746889300) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 139646433263692) (lf 12416622745) (lf 12416622745)) (node (lf 17181638864) (lf 124809065988156) (lf 17181638864) (lf 17181638864)) (node (lf 3244301) (lf 990899676335603772) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 9150395803058917769260) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1117010363385938006) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941675) (lf 1153018271025725452) (lf 1941675) (lf 1941675)) (lf 3457357))) (node (node (node (lf 1597603) (lf 837764097616855084) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 1144009971320258606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1022407285298987028) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1153012774004375572) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 116553870311431) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 9371909862027747311674) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885015) (lf 1130511269615927332) (lf 16711885015) (lf 16711885015)) (node (lf 1007707) (lf 140750776483872) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 1144031962022789206) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 1080981565829988430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709)) (node (node (lf 810742502202318980) (lf 1116987273641574444) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028807) (lf 9150621008329054142554) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 5682272792713718054926) (lf 7315693613) (lf 7315693613)) (lf 3293529))) (node (node (node (lf 1171591) (lf 810743599364210734) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 981883680853704756) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632900) (lf 1022401787874983958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 1153006177068728342) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456911) (lf 116557292929102) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296319124) (lf 116553870327884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 1022435873809694758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 882795691481989156) (lf 2089087) (lf 2089087))) (node (node (lf 14832279693) (lf 138547391594596) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 1135033558256894030) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227529) (lf 140752723837016) (lf 62129454227529) (lf 62129454227529)) (lf 3260721)) (node (node (lf 3825541159) (lf 8855473077860397006892) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1144052852273938532) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 828740400520101902) (lf 8523735119) (lf 8523735119)) (lf 3408231))) (node (node (node (lf 1384583) (lf 98964972601396) (lf 1384583) (lf 1384583)) (node (lf 62125695672337) (lf 1116991671688265780) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406036) (lf 124804905009178) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130775) (lf 1153035863883120662) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 136348502523982) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 1144030862041055308) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8523571287) (lf 1022424879901212728) (lf 8523571287) (lf 8523571287)) (node (lf 17249018097) (lf 8117423167627042734118) (lf 17249018097) (lf 17249018097))) (node (node (lf 516129) (lf 1144050653720461432) (lf 516129) (lf 516129)) (node (lf 13624713411) (lf 1035944469373681748) (lf 13624713411) (lf 13624713411)) (node (lf 1117020816129196200) (lf 7231799293808627335180) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3350935)) (node (node (lf 15637815465) (lf 9297996778346138517550) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 1022407284762116108) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507191877809) (lf 7010555459613533536270) (lf 132507191877809) (lf 132507191877809)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 9371900848231422787630) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 78071969841166) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 1153042460416114702) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 102263641718842) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1080966172667134010) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 124809065988128) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 936845484885409824) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1677910037) (lf 1144030862041055237) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1117024657037197388) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 127558583386172) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 1153049060707205182) (lf 3277077) (lf 3277077))) (node (node (lf 55528357437477) (lf 7822257251347178405932) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 9371981935014948159574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 7231979437793722482700) (lf 1958059) (lf 1958059)) (lf 3490127))) (node (node (node (lf 172037) (lf 954857687928700972) (lf 172037) (lf 172037)) (node (lf 26941189349391) (lf 9372062977818008420398) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 81370504724500) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1153022669609173012) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 119855693643852) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 9298140900131284402234) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368585) (lf 1022435873675477028) (lf 14564368585) (lf 14564368585)) (node (lf 2056411) (lf 140753058463776) (lf 2056411) (lf 2056411))) (node (node (lf 972878684850667668) (lf 1117012563281772634) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723570810925) (lf 1035947767908483150) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 1022435875957178438) (lf 135805189808295) (lf 135805189808295)) (lf 3227943)) (node (node (lf 10847144904496058220550) (lf 8486457131592242069548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 9372026973210245202010) (lf 5973352521) (lf 5973352521)) (node (lf 16980517101) (lf 675618013457858574) (lf 16980517101) (lf 16980517101)) (lf 3440987))) (node (node (node (lf 204807) (lf 954858787440328750) (lf 204807) (lf 204807)) (node (lf 131403519221903) (lf 8043735278220454035508) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530389) (lf 1022425977131155478) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 855766396733489174) (lf 16980549845) (lf 16980549845))) (node (node (lf 14027202705) (lf 119855693643854) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 126450682937420) (lf 12416606359) (lf 12416606359)) (node (lf 68725718605909) (lf 140754334040102) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153061709118619838) (lf 7674728330355460833316) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14765211788) (lf 1080990363332509798) (lf 14765211788) (lf 14765211788)) (node (lf 17248542897) (lf 1144046255204073550) (lf 17248542897) (lf 17248542897)) (node (lf 66528037642313) (lf 140753059471464) (lf 66528037642313) (lf 66528037642313)) (lf 3178809)) (node (node (lf 7046766629) (lf 9372062976718496792620) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 9372063008604333998182) (lf 6107553867) (lf 6107553867)) (node (lf 17114734831) (lf 972855590743441422) (lf 17114734831) (lf 17114734831)) (lf 3309929))) (node (node (node (lf 1384581) (lf 954862082686615559) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 9150620987438333214772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 1022431474957811738) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 140747823382554) (lf 2089207) (lf 2089207))) (node (node (lf 46732801155093) (lf 139646433083399) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1117010363385823308) (lf 1515577) (lf 1515577)) (node (lf 1040475) (lf 1022438074040942648) (lf 1040475) (lf 1040475)) (node (lf 3162371) (lf 1044931877553012784) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 1144052852877934716) (lf 221199) (lf 221199)) (node (lf 8338874188302428700867) (lf 8855473099850629562452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 990868890009731084) (lf 893027) (lf 893027)) (lf 3195205)) (node (node (lf 3959791659) (lf 981880382318805038) (lf 3959791659) (lf 3959791659)) (node (lf 100344827885064449117683724) (lf 76972458213388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314353) (lf 1153022669206519822) (lf 141303419314353) (lf 141303419314353)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 12550774955) (lf 963865983540903982) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 1022425976460066828) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107209818288) (lf 7231979438893234110478) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1384601) (lf 98964972798004) (lf 1384601) (lf 1384601)) (node (lf 16174686383) (lf 9372080995515052818484) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 124805710135328) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 140747823611930) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147925139) (lf 116557158842452) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289616048152) (lf 1117012562409111628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832836817) (lf 107758783856700) (lf 14832836817) (lf 14832836817)) (node (lf 3178761) (lf 140749836877880) (lf 3178761) (lf 3178761))) (node (node (lf 516111) (lf 9150368781461153497132) (lf 516111) (lf 516111)) (node (lf 97926090784102505085681668) (lf 9372062998708729348180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 1153011673955860492) (lf 811051) (lf 811051)) (lf 3162439))) (node (node (node (lf 1335431) (lf 8926117895) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 8486484154289517969454) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948553) (lf 936826794463068174) (lf 16174948553) (lf 16174948553)) (node (lf 2007251) (lf 792714901499150356) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 1080966174076698682) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824099) (lf 954865382295502906) (lf 12550824099) (lf 12550824099)) (node (lf 12691760790363645214744) (lf 1022408385884373028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445854497302812229816) (lf 140749836845088) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3825410069) (lf 117656670470230) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 116554944118862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859747) (lf 936853182742134846) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 8117504250012521594950) (lf 3178785) (lf 3178785))) (node (node (lf 88255274414891845003001860) (lf 963864884029259820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 9372062999808240975958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023323630321834) (lf 1153049057351761932) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342673))) (node (node (node (lf 1351813) (lf 1080958477495304236) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 837768493448773684) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 1022425976996937748) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 7674737328758622568468) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214731789) (lf 131950321729612) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1135009369001066554) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 1022418281623388198) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675216444) (lf 7010555471708161441828) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627467) (lf 126452897726564) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 126450683117646) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1022435876628267088) (lf 1908841) (lf 1908841)) (lf 3457325)) (node (node (lf 127005338427555) (lf 9150548925446248644652) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1135033558256894052) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 8559964868217642598414) (lf 7584211047) (lf 7584211047)) (lf 3514795))) (node (node (node (lf 335897) (lf 1035923580733145134) (lf 335897) (lf 335897)) (node (lf 8781505959783715618958) (lf 8043744285419708792884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 140754333909014) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 140747554947094) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 126452897726542) (lf 5570207763) (lf 5570207763)) (node (lf 12819259543) (lf 963886874261880908) (lf 12819259543) (lf 12819259543)) (node (lf 14832853205) (lf 936845487771353136) (lf 14832853205) (lf 14832853205)) (node (lf 17249067249) (lf 8560262117887677497380) (lf 17249067249) (lf 17249067249))) (node (node (lf 4228128795) (lf 1144040757645852679) (lf 4228128795) (lf 4228128795)) (node (lf 17181425840) (lf 9150548947436481200212) (lf 17181425840) (lf 17181425840)) (node (lf 136905372803303) (lf 7010402336126691033100) (lf 136905372803303) (lf 136905372803303)) (lf 3326265)) (node (node (lf 11879653543) (lf 9297969756748374245422) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140427) (lf 9372081032898448162936) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974385) (lf 738668408241160206) (lf 1974385) (lf 1974385)) (lf 3506539)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 1116988373153202222) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 1022399588314824718) (lf 5302181903) (lf 5302181903)) (node (lf 958563) (lf 7674728318260832927758) (lf 958563) (lf 958563))) (node (node (lf 1006739467) (lf 1080962875541815348) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 1116994970222952506) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 6644269088) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 90163980304416) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117110136316053) (lf 1080980466318344197) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515673) (lf 131948912345164) (lf 1515673) (lf 1515673)) (node (lf 14765719760) (lf 114355853721660) (lf 14765719760) (lf 14765719760)) (node (lf 3293449) (lf 990896377800671292) (lf 3293449) (lf 3293449))) (node (node (lf 3422855203) (lf 7822230229749414133804) (lf 3422855203) (lf 3422855203)) (node (lf 116561454579844) (lf 9371927891819419615318) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941731) (lf 7010555458514021908492) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 1597579) (lf 810742494416699397) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907620) (lf 9371927869829187059758) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 140752723230734) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 6493992585651732906004) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 8926117964) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 8043744288718243676218) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441764553) (lf 90166597746724) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056315) (lf 140750239547424) (lf 2056315) (lf 2056315))) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 981902372551442510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789)) (node (node (lf 774711505958748292) (lf 1144008871808434220) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4899528773) (lf 1117012562409193562) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 7674512145478718750734) (lf 7584194605) (lf 7584194605)) (lf 3178841))) (node (node (node (lf 188423) (lf 1144008871808172037) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169870) (lf 963869282075770932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076821) (lf 1044959918052671508) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 7010456384819777716246) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436088337) (lf 139646903238732) (lf 5436088337) (lf 5436088337)) (node (lf 134702322458773) (lf 9298276008120105762874) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867820241098) (lf 1022425978204897318) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153060609606975708) (lf 8560118002699601379364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094669) (lf 136348368306276) (lf 10403094669) (lf 10403094669)) (node (lf 1564847) (lf 139646433263694) (lf 1564847) (lf 1564847)) (node (lf 57731273498665) (lf 140754334384208) (lf 57731273498665) (lf 57731273498665)) (lf 3522863)) (node (node (lf 1384489) (lf 9371927868729675431980) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1144046255204073572) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 1153006176531857422) (lf 8523735143) (lf 8523735143)) (lf 3457381))) (node (node (node (lf 1106053) (lf 1135002772535476270) (lf 1106053) (lf 1106053)) (node (lf 62125695688745) (lf 9371927873127721943092) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 1022408385213284378) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 855766396733718550) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 136347495546885) (lf 10403111059) (lf 10403111059)) (node (lf 16577257623) (lf 1080980466318344268) (lf 16577257623) (lf 16577257623)) (node (lf 2072797) (lf 140754334122032) (lf 2072797) (lf 2072797)) (node (lf 17249050865) (lf 8117360117232259432486) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 1144046255204073479) (lf 270359) (lf 270359)) (node (lf 5033746499) (lf 8486484175180238897236) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664621465800) (lf 6493920523659648335884) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473723)) (node (node (lf 12416524453) (lf 8043618181331607306286) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 1022399588180606988) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992432) (lf 7674593210272011567118) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 33538124898341) (lf 954858785225736238) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434573) (lf 1022408384407977998) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 8117504219226196017166) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 1144013270325116980) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 981886979388588090) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 124807723647008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956283625) (lf 140748628738080) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429659287) (lf 1117009263874179079) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1080990361923141708) (lf 16711622837) (lf 16711622837)) (node (lf 140752254075088) (lf 120952923586620) (lf 140752254075088) (lf 140752254075088)) (node (lf 3260685) (lf 140750642249788) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 9297969755648862617644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1144031961552814166) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 7674674273965792755724) (lf 1958115) (lf 1958115)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 8855473078959908634670) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1022408384810631188) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 7674638249566820237332) (lf 2056371) (lf 2056371))) (node (node (lf 79174434898054) (lf 117653516156933) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 981886980059775034) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 1022425978070679588) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 140751447654432) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1144031962157006934) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 1117010363385823310) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326245)) (node (node (lf 1368103) (lf 1135001672419491884) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9298194960918998990938) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 675618011578810382) (lf 8389501005) (lf 8389501005)) (lf 3342681))) (node (node (node (lf 1237127) (lf 837765197128482862) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1080962874132250676) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726246480931749908) (lf 124804636344342) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980582645) (lf 792716001010778134) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026940559) (lf 117656670355534) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 117653516173388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 1022438072832983078) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 140748494700580) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10335977612) (lf 138547525812324) (lf 10335977612) (lf 10335977612)) (node (lf 17114325167) (lf 1144040757645852750) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227497) (lf 140754334449752) (lf 62129454227497) (lf 62129454227497)) (lf 3309873)) (node (node (lf 7046766631) (lf 9371981911925203976236) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9298240003512342544486) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 78069352366094) (lf 8523735087) (lf 8523735087)) (lf 3424615))) (node (node (node (lf 1646727) (lf 98964972617780) (lf 1646727) (lf 1646727)) (node (lf 11215841098488869093392) (lf 1135006070466183220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 1022421579353014298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040055) (lf 792718200034033690) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 138547391594574) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675349635222) (lf 117654455763020) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 745559) (lf 936849884207251512) (lf 745559) (lf 745559)) (node (lf 17249018097) (lf 1153049059096592422) (lf 17249018097) (lf 17249018097))) (node (node (lf 1812127759) (lf 1144050653250650119) (lf 1812127759) (lf 1812127759)) (node (lf 14161584323) (lf 1080980466318475348) (lf 14161584323) (lf 14161584323)) (node (lf 9150666052579047833768) (lf 1153003977374351372) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 15637881001) (lf 9371783754641110941742) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 1022408384273760268) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 7674638246268285353998) (lf 132507057856689) (lf 132507057856689)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 8043744282121173909550) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418129) (lf 124804099702798) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 1153049057485979662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476787339) (lf 954865384510095418) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1116994970222968890) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 124809334456352) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185273) (lf 972874282441244704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214797335) (lf 1144030862511161428) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 1144046255204073548) (lf 34638710399003) (lf 34638710399003)) (node (lf 811075) (lf 17180680252) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 7674737355146901635140) (lf 3293461) (lf 3293461))) (node (node (lf 55528894308389) (lf 837764095402262572) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 9150666042126304673878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 7674701295563557027852) (lf 1859787) (lf 1859787)) (lf 3178833))) (node (node (node (lf 303109) (lf 963864887183458348) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 9372080992216517935150) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 124804502355988) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 936830091722719252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140973581) (lf 8926298188) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 9371927876426256826426) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885013) (lf 1044959919126413348) (lf 16711885013) (lf 16711885013)) (node (lf 2056379) (lf 8560036937906308562980) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 1135026961791287386) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1080983764853276750) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1022438074980466758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863)) (node (node (lf 10847144907794660253702) (lf 9150539918246993887276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047094345) (lf 9298276025712291807322) (lf 7047094345) (lf 7047094345)) (node (lf 16175177901) (lf 7010438366023221690382) (lf 16175177901) (lf 16175177901)) (lf 3473755))) (node (node (node (lf 598023) (lf 963865986695086126) (lf 598023) (lf 598023)) (node (lf 7010555477762724118670) (lf 954862083760619572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 117112149942421) (lf 1022431474689376278) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 936831191234117654) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 119855827861582) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 131948912164940) (lf 12819308711) (lf 12819308711)) (node (lf 68725718605901) (lf 96763667513392) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 8117450188125295378468) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120956615032972) (lf 1080990363466727526) (lf 120956615032972) (lf 120956615032972)) (node (lf 17248493745) (lf 1135043453861691470) (lf 17248493745) (lf 17248493745)) (node (lf 66528037642281) (lf 5534662810227242549260) (lf 66528037642281) (lf 66528037642281)) (lf 3211577)) (node (node (lf 3825606697) (lf 9372080991117006307372) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 9372081023002843512934) (lf 6107521091) (lf 6107521091)) (node (lf 16175194287) (lf 990869989521358862) (lf 16175194287) (lf 16175194287)) (lf 3342697))) (node (node (node (lf 1646725) (lf 963869285229969460) (lf 1646725) (lf 1646725)) (node (lf 11879702701) (lf 9371981916323250487348) (lf 11879702701) (lf 11879702701)) (node (lf 5973401671) (lf 1022435873004388378) (lf 5973401671) (lf 5973401671)) (node (lf 16577781975) (lf 1153011674895384602) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836929063844724740) (lf 139647037456462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119913) (lf 1135024762163740748) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523538511) (lf 1044959920468590648) (lf 8523538511) (lf 8523538511)) (node (lf 3416479) (lf 140749300006960) (lf 3416479) (lf 3416479))) (node (node (lf 516123) (lf 6641611587432091074604) (lf 516123) (lf 516123)) (node (lf 1613893) (lf 9150621005030519259220) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 140746883858444) (lf 893003) (lf 893003)) (lf 3227973)) (node (node (lf 3959808043) (lf 95664223125550) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 124803965485068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789224625) (lf 855761998687207438) (lf 132506789224625) (lf 132506789224625)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 11745452195) (lf 981880382318821422) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 1022431474018287628) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 8117423154432903200782) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1646745) (lf 98962757812231) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 102259816497210) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 124806381305888) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 1153025968546758682) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295408787) (lf 116557293060180) (lf 14295408787) (lf 14295408787)) (node (lf 1515701) (lf 1135026961187029068) (lf 1515701) (lf 1515701)) (node (lf 17248788697) (lf 124807723647036) (lf 17248788697) (lf 17248788697)) (node (lf 3211529) (lf 7674728341350577111096) (lf 3211529) (lf 3211529))) (node (node (lf 158331889188880) (lf 9371729710346070769708) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926681115941660810297348) (lf 9372081013107238862932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 7010510422517748121612) (lf 614443) (lf 614443)) (lf 3227975))) (node (node (node (lf 1597575) (lf 119855693643783) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 8855419035764380090414) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948497) (lf 1022431474152505358) (lf 16174948497) (lf 16174948497)) (node (lf 2007219) (lf 828743699054985236) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 1116994971095728186) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 8855392020763685584954) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 792723701014855716) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9187586568371679461560) (lf 104457765879840) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5972893717) (lf 117656804687958) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 1117009263874179150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 1153035867104346182) (lf 3211553) (lf 3211553))) (node (node (lf 99517413499043) (lf 981879282807177260) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 9372081014206750490710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 5534689832924518449166) (lf 7584194661) (lf 7584194661)) (lf 3424597))) (node (node (node (lf 1613957) (lf 1080958476085460999) (lf 1613957) (lf 1613957)) (node (lf 61027123585039) (lf 9371783757939645825076) (lf 61027123585039) (lf 61027123585039)) (node (lf 48933972369429) (lf 936830092997951508) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131061) (lf 1153035863748902932) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473613) (lf 136348368306252) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1144016568390025274) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150562459341049888920) (lf 91266109374502) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852565098911132447113276) (lf 7674638258362913259556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 131950321729636) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 131948912345166) (lf 1564859) (lf 1564859)) (node (lf 62129454243941) (lf 1022438075651555408) (lf 62129454243941) (lf 62129454243941)) (lf 3522861)) (node (node (lf 15503515811) (lf 8855419034664868462636) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 1144040757645852772) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 1153003977508569102) (lf 8523751535) (lf 8523751535)) (lf 3375461))) (node (node (node (lf 598041) (lf 1080959577006932014) (lf 598041) (lf 598041)) (node (lf 8781505959233624260750) (lf 9150548929844295155764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 124804904779802) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147479) (lf 7674584207470803320854) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 131950321729614) (lf 3422773267) (lf 3422773267)) (node (lf 12013854871) (lf 981901273039798348) (lf 12013854871) (lf 12013854871)) (node (lf 16980353243) (lf 1022438073504071728) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 1153040262869221412) (lf 2105599) (lf 2105599))) (node (node (lf 270363) (lf 1135039056419192944) (lf 270363) (lf 270363)) (node (lf 140750240546992) (lf 9298122900026426048596) (lf 140750240546992) (lf 140750240546992)) (node (lf 132506789404841) (lf 7305550241306580729868) (lf 132506789404841) (lf 132506789404841)) (lf 3359035)) (node (node (lf 12416524455) (lf 9371756733043346669614) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 15234719776) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489)) (lf 3539307)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 1135002771931119662) (lf 12550758539) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 1022401787338113038) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 1153029266276384782) (lf 958515) (lf 958515))) (node (node (lf 1812045835) (lf 1116991672560844852) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 1135009369000869946) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068102) (lf 15234203680) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466033208) (lf 990882084149297184) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14295670933) (lf 1080980467727859796) (lf 14295670933) (lf 14295670933)) (node (lf 2039993) (lf 136347495727180) (lf 2039993) (lf 2039993)) (node (lf 17181671640) (lf 124808529051708) (lf 17181671640) (lf 17181671640)) (node (lf 3326217) (lf 1044939574134423612) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 810742497637990444) (lf 2886000675) (lf 2886000675)) (node (lf 116561655931012) (lf 1035945568885309526) (lf 116561655931012) (lf 116561655931012)) (node (lf 2056429) (lf 7674638245168773726220) (lf 2056429) (lf 2056429)) (lf 3162443))) (node (node (node (lf 1335443) (lf 810742499852582956) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 1116988373153382446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 140754333843470) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 8560027921910960783380) (lf 2023603) (lf 2023603))) (node (node (lf 3154255887) (lf 9060335692) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 8855401027962940342330) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043093) (lf 124805576097828) (lf 136903762043093) (lf 136903762043093)) (node (lf 1024123) (lf 990899676335603744) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 1117010364258517078) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998013082) (lf 117654455763022) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 1022431477776384068) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 810740302977712260) (lf 954857684640317484) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 1135026961187111002) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 8559955861018387841038) (lf 8389501029) (lf 8389501029)) (lf 3211609))) (node (node (node (lf 319495) (lf 1144008872278605868) (lf 319495) (lf 319495)) (node (lf 91277957943850287122137102) (lf 981883680853688372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 140752723279892) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7674539171474529533974) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436219409) (lf 139647037456460) (lf 5436219409) (lf 5436219409)) (node (lf 828761849185206420) (lf 9372062984415078187066) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126020867820241050) (lf 936839988602601510) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153060609606910172) (lf 1153022670682914852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14832328853) (lf 136347495727111) (lf 14832328853) (lf 14832328853)) (node (lf 2089151) (lf 1080990361923141710) (lf 2089151) (lf 2089151)) (node (lf 66528037642343) (lf 1022438076188426328) (lf 66528037642343) (lf 66528037642343)) (lf 3211569)) (node (node (lf 2751782949) (lf 1135001672419672108) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1135043453861691492) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 738668406630514702) (lf 7449927759) (lf 7449927759)) (lf 3539301))) (node (node (node (lf 1187975) (lf 1144009971790233646) (lf 1187975) (lf 1187975)) (node (lf 62125695688721) (lf 1035926877187637300) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834406084) (lf 1022418280818081818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 140747555176470) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 136348368306254) (lf 12013723795) (lf 12013723795)) (node (lf 855785096216887446) (lf 1117009263874179148) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16980353237) (lf 101161714024504) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 8560081975002093977638) (lf 17249050865) (lf 17249050865))) (node (node (lf 4228128783) (lf 1144046255808168048) (lf 4228128783) (lf 4228128783)) (node (lf 97322144410151951708749891) (lf 9150566961834990714964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1117024664621465768) (lf 7674512144379207122956) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506491)) (node (node (lf 15637749925) (lf 837765194913890350) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 1022401787203895308) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510795824) (lf 8117315068041846112270) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 8855392014166615818286) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 1022413881966198798) (lf 44535523155985) (lf 44535523155985)) (node (lf 811091) (lf 1153035863346249742) (lf 811091) (lf 811091))) (node (node (lf 11476770955) (lf 102263507484730) (lf 11476770955) (lf 11476770955)) (node (lf 1482931) (lf 102261292908602) (lf 1482931) (lf 1482931)) (node (lf 1108004270018969750) (lf 124807857881120) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905641238745) (lf 828759092217905184) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642899) (lf 1117009264881107028) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 1117019159478976588) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 124809334456380) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 140751447654460) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 9371756731943835041836) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 8855473100950141190230) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 855760899175579660) (lf 2056431) (lf 2056431)) (lf 3359055))) (node (node (node (lf 1089541) (lf 94566926090284) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 9371981913024715604014) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1022413882368851988) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1153018271562596372) (lf 1859795) (lf 1859795))) (node (node (lf 95667176464518) (lf 117653516156935) (lf 95667176464518) (lf 95667176464518)) (node (lf 33538661720085) (lf 8855419042361449857082) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043081) (lf 936838889090973732) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 140751984590880) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 119855693725786) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 1144031961552699470) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 140750642700356) (lf 128108608413863) (lf 128108608413863)) (lf 3162407)) (node (node (lf 56628003282983) (lf 1144008871808450604) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286981) (lf 9371981937213971415130) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 6493929531958414721038) (lf 8389500973) (lf 8389500973)) (lf 3359067))) (node (node (node (lf 1368199) (lf 95666437718062) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 1116991671688085556) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400518164) (lf 82470016352278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712114389) (lf 828744798566613014) (lf 16712114389) (lf 16712114389))) (node (node (lf 11879456909) (lf 117653516173319) (lf 11879456909) (lf 11879456909)) (node (lf 1098977826827436180) (lf 119852807864396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 1153061709118619886) (lf 8560145024297365651492) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120956615032972) (lf 139646903238756) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 1117024657037197390) (lf 12819308721) (lf 12819308721)) (node (lf 66527500738633) (lf 1044959922884509788) (lf 66527500738633) (lf 66527500738633)) (lf 3424565)) (node (node (lf 3288670245) (lf 9372026947921477763116) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 9372026979807314968678) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 855761998686978062) (lf 7449731119) (lf 7449731119)) (lf 3457383))) (node (node (node (lf 1187973) (lf 98965106835508) (lf 1187973) (lf 1187973)) (node (lf 91882494582086001678942224) (lf 1144013269855141940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 84666422132762) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 138547525812302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 1035945568885194828) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8523571279) (lf 1022431476971077688) (lf 8523571279) (lf 8523571279)) (node (lf 2105593) (lf 8560118009296671146032) (lf 2105593) (lf 2105593))) (node (node (lf 4228079639) (lf 1144050653854679160) (lf 4228079639) (lf 4228079639)) (node (lf 13624729795) (lf 1117009263874310228) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664621220008) (lf 738667307118886924) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359043)) (node (node (lf 1400875) (lf 95662746730542) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1022413881831981068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057660081) (lf 8117360104038119899150) (lf 132507057660081) (lf 132507057660081)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 9150548926545760272430) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396576851988690042896) (lf 1022421578547707918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 675621310113693716) (lf 2023669) (lf 2023669))) (node (node (lf 13624270987) (lf 963872583764852794) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1135009369000886330) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 127558583386144) (lf 48934106603545) (lf 48934106603545)) (node (lf 136904835801273) (lf 1044931877552914464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825410071) (lf 1144030862041055239) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487963) (lf 1144050653250650188) (lf 33539064487963) (lf 33539064487963)) (node (lf 811043) (lf 17181728828) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 8560262135479863541828) (lf 3326229) (lf 3326229))) (node (node (lf 55528894341157) (lf 9150422824656682041388) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 9298239994716249522262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859755) (lf 7674737324360576057356) (lf 1859755) (lf 1859755)) (lf 3211601))) (node (node (node (lf 565253) (lf 981879285692973100) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 837768491972378676) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1022421578950361108) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 140747420958740) (lf 2007157) (lf 2007157))) (node (node (lf 2214731791) (lf 9060515916) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 1035930175722520634) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564368537) (lf 140752723410980) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 1153012775078117412) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 1144034161046044762) (lf 6107389979) (lf 6107389979)) (node (lf 4228341807) (lf 1117012562409111630) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 1044959921408114758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326247)) (node (node (lf 10847144907794593103878) (lf 9298113870836938735660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047159881) (lf 9372063002007264231514) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 7305586271203111387150) (lf 16980484269) (lf 16980484269)) (lf 3490139))) (node (node (node (lf 204817) (lf 963865986829303854) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 8855392017465150701620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 1022435872735952918) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 972859988789952534) (lf 16443416757) (lf 16443416757))) (node (node (lf 1543675923) (lf 8926298190) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 136347495546956) (lf 12819308695) (lf 12819308695)) (node (lf 68725718556749) (lf 124806381404208) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249067261) (lf 8560172045895129923620) (lf 17249067261) (lf 17249067261))) (node (node (lf 14765162636) (lf 1135033558861054054) (lf 14765162636) (lf 14765162636)) (node (lf 12752191664) (lf 1144050653250650190) (lf 12752191664) (lf 12752191664)) (node (lf 108807456308923179341512744) (lf 639588115048153100) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227961)) (node (node (lf 7046832169) (lf 6862999539014284247086) (lf 7046832169) (lf 7046832169)) (node (lf 99739700883462732043010058) (lf 9298276037806919712880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 1044913185855111182) (lf 17114718439) (lf 17114718439)) (lf 3359083))) (node (node (node (lf 1253521) (lf 963869285364187188) (lf 1253521) (lf 1253521)) (node (lf 132503030849709) (lf 9150666023434607001652) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401623) (lf 1044959918455324698) (lf 5973401623) (lf 5973401623)) (node (lf 2023655) (lf 1153018271965249562) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 963886877550231636) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405154423310975000) (lf 1144031961552699468) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 712783) (lf 140752723574840) (lf 712783) (lf 712783)) (node (lf 3514795) (lf 8117423173124600873008) (lf 3514795) (lf 3514795))) (node (node (lf 4228046863) (lf 6862972516317008347180) (lf 4228046863) (lf 4228046863)) (node (lf 55530505183301) (lf 9371981933915436531796) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 738667308729532428) (lf 892971) (lf 892971)) (lf 3260741)) (node (node (lf 3959775267) (lf 1116988373153185838) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114897932) (lf 1022421578413490188) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9445818464107210014928) (lf 936826793187835918) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 95664223141934) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 1044959917515800588) (lf 7449747535) (lf 7449747535)) (node (lf 9445818463007429755056) (lf 1153025967741452302) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1646761) (lf 98965107015732) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 963872580610654266) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415255) (lf 138000520839200) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 1153035864151556122) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147957909) (lf 1035944471454072916) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 1144034160575987788) (lf 12416622745) (lf 12416622745)) (node (lf 17248788689) (lf 108858295500860) (lf 17248788689) (lf 17248788689)) (node (lf 3227913) (lf 1153029269094957112) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 810742496027377708) (lf 2617548835) (lf 2617548835)) (node (lf 109964384813188) (lf 8855419057754612645974) (lf 109964384813188) (lf 109964384813188)) (node (lf 109412288176133264657432618) (lf 7674593209172499939340) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743))) (node (node (node (lf 1204363) (lf 138547391594503) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 9150566940944269787182) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422724240) (lf 1022435872199081998) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056439) (lf 81367887249428) (lf 2056439) (lf 2056439))) (node (node (lf 11610988683) (lf 1135009369605242938) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 9150539925943575281722) (lf 1482805) (lf 1482805)) (node (lf 12691900403601361141784) (lf 1022413883442593828) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 9445854497302006923448) (lf 17180360736) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3825475609) (lf 1035945571099918422) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1135023662652096590) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 1022435875420307518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 1153042464174211142) (lf 3244321) (lf 3244321))) (node (node (lf 99517413531813) (lf 94564711497772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 1035947767908565082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389533805) (lf 666610812324053006) (lf 8389533805) (lf 8389533805)) (lf 3473749))) (node (node (node (lf 1105927) (lf 1116987274514333740) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 98961281613876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 1022431474555158548) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 693636808134836246) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 136348502523980) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 9371981919621785370682) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586635) (lf 124805710315558) (lf 6107586635) (lf 6107586635)) (node (lf 9445872513900345131228) (lf 8560081973902582349860) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 131948912345095) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 136347495727182) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045)) (lf 3408175)) (node (node (lf 15503581351) (lf 9150566939844758159404) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 1117024657037197412) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 693632410088325134) (lf 7584211023) (lf 7584211023)) (lf 3391845))) (node (node (node (lf 598057) (lf 1116988374025961518) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 137999044313114) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 1153011674626949142) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 131948912164871) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 116554944118860) (lf 12819161239) (lf 12819161239)) (node (lf 16980353237) (lf 1044959919931719728) (lf 16980353237) (lf 16980353237)) (node (lf 17249050873) (lf 1153049058962374692) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214780943) (lf 1144046255204073477) (lf 2214780943) (lf 2214780943)) (node (lf 17181376688) (lf 9371909876321398472788) (lf 17181376688) (lf 17181376688)) (node (lf 136905372803273) (lf 7674485122781442850828) (lf 136905372803273) (lf 136905372803273)) (lf 3391803)) (node (node (lf 15637749927) (lf 837765193437495342) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688581) (lf 16845135932) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454063665) (lf 8560027918612425900046) (lf 62129454063665) (lf 62129454063665)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 1144009971320078382) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 124804099473422) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 8117459183229922230286) (lf 974947) (lf 974947))) (node (node (lf 2885787659) (lf 1116991671687872519) (lf 2885787659) (lf 2885787659)) (node (lf 16174686353) (lf 1144016568389828666) (lf 16174686353) (lf 16174686353)) (node (lf 972895731106496662) (lf 124807320944672) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956300009) (lf 1044925280483049504) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7822230218758660702340) (lf 1080980466318344199) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 138546787418188) (lf 12416622761) (lf 12416622761)) (node (lf 17181671632) (lf 118753900298300) (lf 17181671632) (lf 17181671632)) (node (lf 3195149) (lf 140750239547452) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 8486313016404165951532) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1080981565830103126) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 8560081960708442816524) (lf 1941707) (lf 1941707)) (lf 3375437))) (node (node (node (lf 1597587) (lf 810742494416699399) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 1135002771931299886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 124804502126612) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 1153011674492731412) (lf 2056419) (lf 2056419))) (node (node (lf 5301985295) (lf 116557158711372) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 9150548933142830039098) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 1022424878559035428) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 140750642249760) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1135024762768031830) (lf 12416393367) (lf 12416393367)) (node (lf 1126002723126591642) (lf 1035945568885194830) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273252903) (lf 1022435875822960708) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 810742502000967812) (lf 94564711514156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973286983) (lf 1144034160576069722) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 1153002877996924942) (lf 7315693645) (lf 7315693645)) (lf 3277145))) (node (node (node (lf 581639) (lf 1144008871808172039) (lf 581639) (lf 581639)) (node (lf 91277957943849737030778894) (lf 1144013269854945332) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 140754333892628) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 8559982887014198624278) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956877) (lf 116557158711374) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 9372080998813587701818) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020867820175514) (lf 1022431475763118118) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1139548161054703836) (lf 855774093315112996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14832328845) (lf 136348502524004) (lf 14832328845) (lf 14832328845)) (node (lf 17114325167) (lf 1117019159478976590) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 1044959922616074328) (lf 66528037642341) (lf 66528037642341)) (lf 3244337)) (node (node (lf 3288670247) (lf 1144008871808630828) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1144050653250650212) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 792711602964267022) (lf 7449927727) (lf 7449927727)) (lf 3359079))) (node (node (node (lf 1253511) (lf 837768495663366196) (lf 1253511) (lf 1253511)) (node (lf 62125695672361) (lf 1080962874132430900) (lf 62125695672361) (lf 62125695672361)) (node (lf 8117540287063797563540) (lf 84669039607834) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130791) (lf 1153025968278323222) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 136347495546887) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270054) (lf 1135023662652096588) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6107619407) (lf 124806918275128) (lf 6107619407) (lf 6107619407)) (node (lf 2105597) (lf 8560118003799113007142) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 1135043454465704056) (lf 270351) (lf 270351)) (node (lf 13356277955) (lf 9371927890719907987540) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 675616912067182604) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3522875)) (node (node (lf 12416589993) (lf 8855274920576303972398) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 124803965255692) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 1153012773601722382) (lf 132507192074417) (lf 132507192074417)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 9150539919346505515054) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434513) (lf 1022418280012775438) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 1153040261392826382) (lf 811059) (lf 811059))) (node (node (lf 13624254603) (lf 102263507501114) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1035930175722340410) (lf 12550840499) (lf 12550840499)) (node (lf 1108003719927611542) (lf 124808529051680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641107641) (lf 855780690384781344) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963853893275631750) (lf 1135023663256404052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622809) (lf 1144040757645852748) (lf 16711622809) (lf 16711622809)) (node (lf 827491) (lf 127550328954940) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 1044956066809086012) (lf 3195157) (lf 3195157))) (node (node (lf 29140078370853) (lf 837764093925867564) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 9150621006130030886998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 140746884087820) (lf 1958091) (lf 1958091)) (lf 3457359))) (node (node (node (lf 106501) (lf 94566926106668) (lf 106501) (lf 106501)) (node (lf 26941189349415) (lf 9372026949020989390894) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698602707) (lf 1022418280415428628) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7674674278363839266836) (lf 1859763) (lf 1859763))) (node (node (lf 95667109314694) (lf 117656804573260) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987297813) (lf 9150566947541339553850) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043033) (lf 1022431475628900388) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 140752253059104) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 1080983766262743130) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 119853479051342) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407143297191) (lf 1022431477910601798) (lf 131407143297191) (lf 131407143297191)) (lf 3211559)) (node (node (lf 10846892702916925472774) (lf 954857685714108460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 9150666044325327929434) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 6789077437138304417806) (lf 7315497005) (lf 7315497005)) (lf 3391835))) (node (node (node (lf 1630343) (lf 95666437734446) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 1135006070466002996) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530437) (lf 1022424877619511318) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712114357) (lf 82467398877206) (lf 16712114357) (lf 16712114357))) (node (node (lf 14026940557) (lf 117656804573262) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296204436) (lf 6711525452) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398294605) (lf 140752723427366) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445881521099734106302) (lf 1153025969217847332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14765211796) (lf 139647037456484) (lf 14765211796) (lf 14765211796)) (node (lf 17248542905) (lf 1135039055815114830) (lf 17248542905) (lf 17248542905)) (node (lf 66527500738601) (lf 140752723869788) (lf 66527500738601) (lf 66527500738601)) (lf 3473717)) (node (node (lf 3825541157) (lf 9298276000423524368428) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 9298276032309361573990) (lf 6107537483) (lf 6107537483)) (node (lf 16175194343) (lf 936826793187606542) (lf 16175194343) (lf 16175194343)) (lf 3211625))) (node (node (node (lf 1253509) (lf 954862085975212084) (lf 1253509) (lf 1253509)) (node (lf 11216124826914795094032) (lf 8855473082258443518004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834291348) (lf 1022424877887946778) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783959) (lf 855768595756744730) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 139646903238734) (lf 1220629) (lf 1220629)) (node (lf 1107989973884518550) (lf 1080981565829988428) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 745551) (lf 1022435875017654328) (lf 745551) (lf 745551)) (node (lf 2105585) (lf 855780690384879664) (lf 2105585) (lf 2105585))) (node (node (lf 221207) (lf 1144052852743716988) (lf 221207) (lf 221207)) (node (lf 14161600707) (lf 1144030862041186388) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 936825693675978764) (lf 909421) (lf 909421)) (lf 3178821)) (node (node (lf 3154485291) (lf 963865983540887598) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 1022418279878557708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419314385) (lf 1153018271159943182) (lf 141303419314385) (lf 141303419314385)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 9371909855430677545006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540187664) (lf 1022424877082640398) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056437) (lf 1153003977911222292) (lf 2056437) (lf 2056437))) (node (node (lf 7453250302387237781643) (lf 102263507681338) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466531) (lf 1144016568389845050) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 17181728800) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360920) (lf 140749299908640) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5972893719) (lf 1144030862645379156) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1144052852273938508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 17181925436) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1153042464039993412) (lf 3162391) (lf 3162391))) (node (node (lf 88253503491431971867082756) (lf 9371783753541599313964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 9372026971011221946454) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056363) (lf 1153035863212032012) (lf 2056363) (lf 2056363)) (lf 3244369))) (node (node (node (lf 1155205) (lf 94566926286892) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 7822257255745224917044) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1022424877485293588) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 7674728321559367811092) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473615) (lf 126452763508812) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 1080966172667314234) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762026697) (lf 140754334023716) (lf 136903762026697) (lf 136903762026697)) (node (lf 14020088513050675347548) (lf 6789194542823244169252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 1144034161180262490) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 1135026961187029070) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 140752723689542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375405)) (node (node (lf 15503532199) (lf 9371900847131911159852) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 9372081016405773746266) (lf 13490512069) (lf 13490512069)) (node (lf 138554573168812) (lf 7969669057857863204878) (lf 138554573168812) (lf 138554573168812)) (lf 3539291))) (node (node (node (lf 335889) (lf 981880385204600878) (lf 335889) (lf 335889)) (node (lf 8781442908838841073806) (lf 9150539922645040398388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007239381) (lf 1022438071759241238) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135043461982617780) (lf 990874387567869974) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1812111379) (lf 126452763508814) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 138546787237964) (lf 12416508055) (lf 12416508055)) (node (lf 14832853205) (lf 1022424879364341808) (lf 14832853205) (lf 14832853205)) (node (lf 17249067257) (lf 1153029267752779812) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214813719) (lf 1144040757645852677) (lf 2214813719) (lf 2214813719)) (node (lf 140750240546992) (lf 1144052852273938510) (lf 140750240546992) (lf 140750240546992)) (node (lf 108807751456828358694338600) (lf 6051171644292049518604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277113)) (node (node (lf 7046897705) (lf 8043591159733843034158) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 9372063014101892137072) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 140747018076174) (lf 16040911023) (lf 16040911023)) (lf 3391851))) (node (node (node (lf 1384593) (lf 981883683739484212) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 9372026952319524274228) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 140752723329050) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 1153022670011826202) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840614172431630340) (lf 981901275925528660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405189058262892584) (lf 119853479051340) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1040471) (lf 140754334187576) (lf 1040471) (lf 1040471)) (node (lf 3547567) (lf 1153025970023153712) (lf 3547567) (lf 3547567))) (node (node (lf 188431) (lf 7822203208151649861676) (lf 188431) (lf 188431)) (node (lf 55531042054213) (lf 9150666041026793046100) (lf 55531042054213) (lf 55531042054213)) (node (lf 909411) (lf 7010501415318493364236) (lf 909411) (lf 909411)) (lf 3293509)) (node (node (lf 11745468587) (lf 1144009971320061998) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139655) (lf 1022424876948422668) (lf 44535523139655) (lf 44535523139655)) (node (lf 9445818464107210014896) (lf 1044913185855340558) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p24940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c2ca459f861a19cc3504595807e010c1194317853a0bba18ac315007e010c42083170b3e16542fd822d0ac61ae435b8cb119b216bc02080450a86145c35c86b70d5618c435d861f0c8e310447f4cff8fe21f2a658c8cb117322e427a88aa8b2b0c5402080451082158c2a183170a2e1ae435b86ab0c62165435d861f0c0633642d6864705160a0c65888ff99d6226c41c88af1236241c47f833703f2172c1eb84db1f6132c6323804100861ae435b86ab0c661aec30f8c41119622fc44a883511722154333833709b210ac19f8f55052621c418682d29883191c2d68041007e010c02285170d5618cc30f838109ba149c6008c4119621f24400880f0d8a087415a82d5105933ae25d847299b324ec4bb84f511e5318e2e585308e0f1fe4383806890bb107c7f380688e9b1f24400880e8acf04bc044431590821d3442e85950c06159c313861f051e3f8c18a84c30d45094e12981c88e3f201438f4a438986022242ec05100ae33fc34e885d18c6290a3fac80d0fea186a631cd4b1a8210146164a438c62014c02b86270926235c6a9847f1a8121760298c628e9b21042b384250c4e187c52186a30bf61d3418a47098e1201a23a6cd5319d618c4313859f0b2a014c028805500ae318c6168cd904be3504249823d08fe217238bc8070e2d1c3e387874d04f13fbe4ca8fed866a267a7f5c8a10e093fa6393818494871a742b48cff1485347e240840b11ad33fe02a80530c4e18cc1794a43898629ca4e6c05300aa0bda3fbc8010fee186a4cdc4d7163d26363ce88a1900e1c3a443c337066a20b2420c61f0c4e0c3435043178ace1654420831703de15a42ff45678c4e165430f85670bfa0f3434f431790820c5c45089cd0d76347c14788869143210418b859f0b2a1aec3018cff1a3e221c06b822f062622844cd8a4291430cd44c648878626221c18a889f066a220a443c8a1066a221a67fc95112a629ce212808890830c5c313861f0d4215a42b38840939b25444a98fe29083347c67f884106660cd453989cc99ff1aec7f48366908318cc2cf861f131a0b44020884112a6313a420c337008229cc4208c4f9fc60d9a539c28b06cd26364438a7311060cdc0448fe3131a02a411743178c66189c35d861f1a3e0c5c3518cff026a0b4462782b114e6290c1b38337051626324cdc33913353fa6450889f1fc51c2638480fd0fce1c627bfc0691efe1eba7f3c7070ff21e7a397c7f90e5d255e4aa895701113f9609b80889fc70a3c14680889fc307e419b83229fbf09f42ed826088ef1ad42768f3288df11bc31184768edf1dbc3b987be9fbb1adc33a85dd0dad1e663e187989fb703640444fd98ee61dba7ebc27b04c11f563f887d49fab29545404817902e1d94369c6af0da6184c18f4fd39ea220227e8c5eb04ce09727e7c3951a7d1e5640c87949f9b166c31a84d09f5b0e542984f498d76081c7a44f3181a202ca797c5b90dda1b22197c3cb01110a9635d8f2f065e3cc415182a51f593f2e7bf80689e5f1aec2d0820b041a3cba7e4c7270ebb1fe43ae47618f821d827e3c5350ae13f162ed86028fc31f842c34a5f8cee1b52198c6bb09c2051c26784cd0b4218e4198480b8c92297a37dc6fb10153f0e20985ec8e031c0440486c09f831b9454047b590321ed27dfc65909da1b2a7dec3450d760a741954f8180d23e04181432d8d760cb27ddc2f904ce0d7224ac433086a00ca247c4950c56123a7dcc6af0cce172c3694fb78952142a7dac51f0a4607227d9c30b06c11f7638087dd0b0d3ec636287bd8b0e202440c87dc8dfb1bf43de4faf8d760cba3dbc80d0f6d3eb61f083df00653eae2a285329f531f4c40e4fa78a42148c0194fa590221e463f887909e930d1c7a44fa38bd63e86405880d0fd53e7e79a87e89f3b17147cdc6af0da53e667c488168e9702bc12746ff8dfe1d2a194c29d06511f4e40087d29f2f07ec1234f9583ee09a41234f938b32162411547df8fbe161a7c8c0af04913e3e20785ec8f77161c3dd87f10fc10ca62cc8595068a0ca27c6c28b045529562808a549f171ed47c4c81910111d263f887489f0f1d243f8881e9f0b039c0874f83860201a47c0c75f1eff1f9c3844f7d854218ec07782f09ef70dbc1d142d7808607840c781ac859b0b3431282d69ef310dc2664f77852e0ca27bac67f022d3dce14a82f09e5b19f47964f718782109a7b7c18f03553db629083869ed7078c0f0822a801f003c0008217033d3da60ed82fc9ecf003c00081d7033d1d36403874c9ecb015c1e280889ec70d5c1aa8e9e9ec30f3c34d85f70ae51cb6403872c8f0720143c14f5f8d6e19b42f0834f0dad3d7635a84eb0ca61b2a18ac315062e02227adc30d1eb30d2c1b04f57879e02227aacf550d8a202438087650fe60c7c2c1861a9eab15e42be861b063e1fdc40087688f271e4c2c386fd0fc53d4e33884b509193d4640c87649e87145c32785b11e853d3e14b82d49e9b0c4c1684f4b8c9616d419c86c09e930a741944f4790361d9e40687669e8b0a4c18f4f43833a14aa7a0c29d1e7f1aec1944f3d8b0e206c3efc80d0fbd3cee31f85b30d813ce61b783bf0caa0e2279bc6b1027a0c8a79ac819102d3cce32c86ce9e63134431c832e9e5f134421e843f00653cb628f85df038e1502795c6790db515b60fd81f9130515ae2b580870ad9) (q (ReplayFast.packedGroup 6 0x37823f3c6b31ae91f9628c8c628fc716ec6a947e18b763aea129c05504a51f6e14e8cd88f9f1acc7f047c78b923e52007c1d5001d0c8e35983228a4f145c29340fb807203ea298c5190a61068601d81a0834700ec0d1419f8076067a1c1c03d07050e1601e8384814700dc05140a5806e0292088c04b022103fe01c80fe837301340dc41b7809a06da0dec04d0379040601c8100837701340dd40fd807203f21ccc04f07310e6e027839a872f013c1cb439d809e0e72299c5190a651f0e40687c68c37206430d436d90320db23d0c8190f9d1df63f3877c8e631f9c39847138fce1c4a3a8c7e70ea11e1e3f387a08f0b1f9c3c3477b8ff21dea39cc7f90e711dce3fc87848e8b1dcc3a247a98f861ea23ecc7f10fc11f263f887ee8f8320043ff475590021d523d2c8010f491e0640087c88ee31dc43c047b38ee21f6a3d1c7710f651e363b887a28f171dc43c547798f821f623a9c7c10ea51cee3e0873a8eeb201c3bc43dd900a0f7200bc805002d1cd640287348c371fcc30d45878fca161a386c7e30b0d0f763c683dc86db1dd41b640698e1a01a2385c70b00d11c1638280688e071c0c0344f3b8b8614647d5431f8d660c7a193c6b3064d0c863598320864b1acc19246bf8d5a1afa362c6ad0d893b5e3568f3a89931ac426445298a2e14a2295c5170a550dd602b8374813b014404e4d4b8a423b5a35bc6b71a953cc60288f308d57147c35543158d6a0c527dfc1ff1fbd3cbe35a8f2e94bf1adc52f4f7580a63dd2799c6b51e653e1635a8fbe9ef701047c24f7980ae3dea7bbc6b91ef13dbe35d8f769ec307847b74f5d83e63d820e4c05503910e9602b83a4874f015c1d343a380ae0e8a1d0c05707411b6635b86d88daf1adc36b46d58d6e1b5236dc6b70db53cae35b8f2a8357010c0d544cf8d72133a266c6b90999134e35c84d289971ae426544d18d721342365c6b50d95064e291819286f314841bc40b780a202da2a0c51f0a81045e0298116816b014405a40b180a202c2059c051016502ae01f80aa821f0104087453f8a3e14fa29ec51f0a7914ee28f853a8353010c0d441b1808606c20d6c043035906be02181ae870f01141c3438b808a0e2a1c4c04507110e36022838c86571aec19546e78dce3d727a5c6ad1e951b3e35a86ce8d9b1ad436646c98d6a1b22363c6b50d8d3d160288f449f6b1ae47e64f6d80aa3ed27afc0451ed91b7e36f8f5e9e73011479c46f98436085c6c140178df2005a7f3c06901f61c5c3824fb1874a14841bb863a9f131674106820b0c7610ee21c843b00653d560ae8157012602aa7a7c5cb0a653d16069809c86eb0dd41d1409d813a02ca12fc05100aa097a784c5b1033a087a756c057091d37360898dcc9d1b19c432a84ad0d4533ae75685251d191aa632a8cea8d4f1a9c30e86a89daf0f0c1e48378948713045214dcd896e123a380c6ad0e0101ae035828312bb0c34336c34b06bd03e679a87c480d70104021895d062a03e40358f091b9a19b476b8851110621bc44985ad1e1b191c781c1fb1dc53b5e18a8dcd0cda03e40358f090c963c0c2da8ed710c2227c4aa81f71dc70cfc7864ed7862a03e40358f091b9a3c0c0ce866d1dae214c43683411dc53b5e18a866d1dae0cf41a188a89daf010c0ce8ed69e0700fc0218f4f00d63c0c19e8f449b9b03e40358f091b993d3e6a988289e8b00fc0218d5310613c2601f80431aa6221c43783391061373619d806b1e1216d46e68851110621bc0fb8647069a224c786c5d3102f1ab440b4da9808201146d44dcd861a3732784c03f00863c246a9882c9e130cec781c06b007e010c6a9864b0d5a20a4418883f1aea16b43804de18c46120c351406b80d601e400d807b003a3782771c0431dad3b7632385ad0d831ab43604ebb8516080c1164de18ce60c3414e834519b20bc47da81c90ac6175c353853b090a0e82336c66d1a951d5e3ab87438fe21d0a6e6c04100863b4c71e82b31e0536a625d846e8d871ab43614d7583f63d126afc19d1da5205e3608f89102d1d963b28f0c8f2f1fc43cb47658a4a3c22380c7010ec9354e1458232996300fc0218cb081f303e4141834b06c53506020804312b91f2e02080431e9d165615c87cb0fe21d5a07cc041008621ac2ca8c4112a203e42a1830d06ce193c28b8267051621242d881f70a521f244008741043e0ccc1b08345114d165602080430b2a3106448895d86260b322cac951033a165442449178b32180a47fc3b90335209e0ce8cac81f303e40218827197921060e68cd483373fac03440f981f221044ae859f0cae224432a8917008a2544020806b0036010c03c854b033638b476e844d1dc61a5c76581d118823aea07cc8ff01f13366186834505dd32c6101823091ff209c47f863100ea006403580b091ff23fc01f80431abe030c6e648ff807e010c47f48278b3e195c4488cd912a103e64a8859f108232c432b8d411aea354c2cf86571122195448b8827046a01d40208035003201ac0218681061a02c46d48de101f23e0a6bac89119b30674424828b19b135066a08d538c6221aa6a5c5d90dad350605788f299b300fc02185ff0b3208b2658c95d0caa245c022854906fe3c82620c631039123fe05e80bb1ae921062cf861d0bae14ec035801d00f60e84258830d0d4d1aae2eb853c8c63176c14185fe8b2b) (ReplayFast.packedGroup 6 0x36ba02dc05906ee01346f7804f1c22014c6168c2b05d60b9416f8df900b612142458e8d1c2e0b5c34a8de90216386a02dcdf9009a37bc0278e110ffe383425f865505ae37a434a8e1b0216149470b888508ca016a34ac1e70d2912fe0278e110ffe37e40268def185a3ec41e183c5097e385c16b8e1b1c1a25346f44695878a15c2085c655129a1a1c706888f08d6016e1598dae80b301346f78c2b185a013c70883770cba25cc1bb865d009a37bc0278e11185a30ac02c8695025e04c48658df91c2e14d43438e1a80b30ddc1538441000e016434a810b00b636bc3d6871701fd1a561bb865d009a37bc6168c2b05ce0bac16f8f7d022d016e1bb844100b2016c09884a71c2d0dde0268def009e38441bb82df1bf21a5432b8f391c2e3f1c1e283bf1c36244c7064fc78cae01346f7804f1c22433c7068fc71c36244e343894d122637a422682cb1b5d3ce6098848510f30f0c2624695809a37bc16f8df906ee013c7088f7b1b5e21e470b8131090a0f0c2628f390d2a383416b907d1c3521e67bd8daf009a37bc16f8df9009e384443c844d1c1a0efc8684879809a37bc43c82b305ae37a2868c04f219e38427e3c1e71f8d253634385251299433e1b78388a19b1df43d7507d9bd2407e159852511090dde0268def009e38446168377026212141e184c500a60bac17282df0d4214d47d8448b8912122c31d4377809a37bc0278e11185a30ac1bb89738912122c83e48698e4a1c5c07d43779c2e01346f7804f1c220ddc29a901f1c360b9c16f81c71c0e3f746fc868710d20d0c4b94377809a37bc0278e11185a30ac17582e50c760ddc1d350cb810a0e941bb82eb20f9407e29a85390d3d3dee0968f7a85470a8c80f50a98c8242a2303cfe30c0b181c2c486048fe714643f946538ca63cba0bec17d1ba543267c584c8a18f1afc7facff50d113ff62e385190a9a3ff2862c7a11011430e40887c90bd1430621b848ca17f07141794fe98e0e3fa285ec54f0d1142ee37985630b3d42e60e482eea14f429c34444458eaa1f043fb82bb088a1a3285bc68b0f821fb22ecc5d914bd416e82d8f9a836307b40d850b587960e1a859c2950c7542c60fc831ea15f150c13385eaa15b19f431d4f9f8b8a19842a78f9f1f353fe640f881d19fe1f04294868b032a3fe284fd09f103d42ae3e187eaa0cb419440e50a98a9e149a853c7c30ff9429679a8f9aa1470a6c08182d0a1431514293509f8f9217aa84ec64b066a1b027cfcf9f0bd11a4634e869105be14f2076c0ef01da18ea84dc5df04b942668488702a0ff04c483f466f8ade19bc2ba509781f6425617e871b8ec21c6a849c031070d424639a81b7046a02c2847c037018e1c0a846c2c5021d422e34e83d10ae1422628285030c05421e1b483828ea7177436d42758e161d4c13a50858a8a2e5a7d1c5a71f45420e1d887068c5b19f42ef81c70a790bd62c785a104550bb617a862d05d9420622b84610c7541a60679068801b03ec00680a2a0ff121408b507d85ca18ea07ec0df01f941ee0d1907983721cd439550778122033c05946d39e6a3d4436950758c6e18a417950738d6641cc3ec876b103e1b4a839c60f0c2e41c67cd8f479e8e0c7a837c1e903593e8e7d186bea0db07ac0d5432f808a0cba835c3b901962172834c0910155419e21b8490a0cb1f0434550638aee3e6a30dc68d0c361fea74cc0bf017a3a62830c0cb0182373a0ddc1cf0375417e1dc8d4699a334e4668852f1a9d41762da86490d813ea621d84908fcb199c7dc8fa90fc91ffe1df87fea0b71f0440e5059830e067a82bc2270355415662582b51975414e31f86c29f5719247d550518b5e40ea827c3d707f540d63399034a09b071c17b504b81d6045a79fc29d068a3cfa824c19d0c9e14a23f3c3350fcd411e1a29045860a0d82821c30d06c1408e1828295204541061868e8ca07f07fc117503d827a0c9281dc3810a55408e0869022849f02bc1ea824f0dfe161a818c64b0b6a40c281cc09100650d3e2f0834e8cdf19bc2a04a338ba628ca1a3c347040d40de13d8362a06b195c18986a2a0670a5c7d7503186721b12195c297065520062ea8800a05f150c29e4207840e3dba816c0af0baa092a815c61b1011185630a87d89e9b195c7a650298b4208ba813c65d021a11c2812c3bf070d408e32e82d0a0430d6479f501f84163cfa1a7c34f0db5407638b8704a03715ec35f501983f20a4c192501788521142101c2031e7d405637d86bea02716b432386be8137026c05b501184063dba807c3730711403633a85dd0da93e561a38f94a0171dcc3cf500989321a227cccf990d81401e19c8d5e9027051c15247a98f52204a802c6c11fa60c82801c3d10a7539be0af8e6ea00303ac7ba4fff87061dc40344ffd8fe61a247fdc7a10ff53fe617c82ce9fef026405844bf8caa12fc3514ff58df61ff27f9c6410a8e1a2a7f8c2031f5d3fae3a9870a9fc3026405b4fdf9d723ad43438ea284ef1c2c3a982769f9b151c406c5af10193eb67c586c49f5716d43624f95840e3cfa7a7c09901650a06140827f01113aee21884ca9bc316cc35f4d7581a602d26a9c4e1099533660f8856e98c70a241428088903310dc265480d8702149a403c1fb064d201606880b4900307dc3ec47ff86de0e923fcc49b0d111fce3358fac8fe314647a747ef8c56))) (q (ReplayFast.packedGroup 6 0x16ec2d1516189c2204a8afc6cd0d96162430e86d6a2bb0c9c30c84c8a16f42dc2f5476986661da28a6c33903ee09a47a58f09227f1d1440a4f999f323e6a539c42314e542c684e8fd30fcd1dae149833321611da614981f9063e1dac3b487430eaa193c0ce8f090572099c17c835ea1c7153c871424f8baa093a79ec6af1e7943361da90cc858304cc16050858b164212001c04f0005437e2c590dea12f048c84b506b825241aa7c4c6bb1f113ec602b8fb0a02f192480b50ad9eda42b2845c1f32115129e1de84a6a22b0f1c8a64b8b860a2e2a881c123220543860e690e0850f16ec1434ff38cc63fca1b6c51b06d944060969114a1df07b4880445d8792117282cc1cd20b142a62d290a8a11b162c8775061826642323f9c5cd0fe5415e0f490569d33030474c494d819a41823f8c6670fe1094e0f182528fb719cc3ed4059809201623a9c3c91299163633a875286eb0f041ba43158b1a0c527bcc3bf1ef13d860218f609e7b146479e8fb885370a6c89f45778aee15f4838515b8cfa15027f2c1ef1fc945660f481a8a2af0ee4066870288d70f3426243cb879615c222dc45b08d618ea29fc67b0a7d4556025811f0e0d06860c381a0a2a701540e28032a2a3034c7a7514f8962123a253c12b0d0e129a005c03d0ef61c1c0058382a24303447fb50938bc6109a0d8c1ed00ca1c5c849820f036206ac153803122420402849c1ed00ca01841d4800d054e424c0d6514d808a035c044914b804a0e1a8a4c7510e51451e06980b0a28b035c0554f5783e23d5a8a1c16f1b71450606c81f10bf60a4289fc299006544f62d983d709b60fd2866d0cd070544ee0a1813f1f4d405e26e9016a2730f541fa4b8b852a0b3a3f7c48f0ce21fbc2464b3587820e8a131c263166a13dc5c5426389fa13cc5a0425b84c6166412d51378b92092a89ac5190b861f72899ca391e5a2f62101c29d068a080a295c81119fe14aa1c4c521071142862d290a0a2630c147b9512f8c4a0bc27fec66b09363ff2896c5a721391b8e2eb853a8d6f1b8c35b512b9f961ebc252512987e2449e04580bb014944962018396a247061c0db511d87860222119c08d223908a61148591046542b601681c9054242b2434c8690309433686684a2a2431104884511f826e1a741e884c486df0dbc1df8388a23b031c1f780a4a23702340524397875a0e5a076c0ed022d446617182e90c750e861e183a0a22f1c940c2511581ce045a889c1ed1ec9444633c86d8a21f10c42665083809e420a163c019003e022215fc2c7057e18ea886c3ad08061072006c8a100191c6e09182b11ed21c6c080510b83e615c2160c10f05820b2431d4097824203f204ac095012e168a884c3cb07111c2601c8708a20f00e409283b90e114416098904a933718fc360425993362efa128c25104b2168a881c0df056603ea880c3cb0ae943fe02690fd8e161d8417e50fb8e7606e23c2c1d705f912b621784ad0caa11ca001c7851f96000c1cb4f5781b23d5a87cc47f18c13dae7b5825305e143de04c8fa6a1eb0e0469850ef8b3a43ba61dc05300aa41d261bcc3b195233bc15a8c36a1e702f461250f18dd21b22877c23120de08ba876c5e7192d43ae61790e9824a3262873c5bd21cb188427586cea1c715345b8507d829e319258cc2b1024603ea538c51f14e241f41c08b19162b151458a4a718a9e151c589838116f129be28f8a6d14e2153453750d38eb60bf285cc3592171328e8698d310766351a420cca3108232ea870c2b520b117e62fc856a989304a40908c48a1bf167486e86350c6e188402a82d71f4e0b4416f80f4986b033c61a50dd808600fc11850858b3a18dc2918621045e08ac2459084a1b73f2c343875f0605436606190d7811a028a837c52320dd421616881ac94fb147c5cd9085172129e653e8a789877435c61d82af1861435e15882b31959328e0ec81d31945435601e803b195d434e1dd83b71a59434606180cb1809433e38387050e22003638b800ca197119c1c55081858a1a42621c04d0092304a61ac0910161244e2f38912986730cc67381cf19a930ce0ee81d319812d3628f8c4b188e30d461985e71886100c2978b4c99cb08f46144b979a8a179c6724b958a3e2e345cb854f17293e7e2d28f9e987b30f42268d20a0fb147c5bf8b7b96ea15145bd501f95da2ba42a38ae694fb151453e46918a461a427f5ccf519e20fbc5fb4fc78a4a324a7bfc04f009631626a8cd591aa21a1c67e4f7d8a463ce60f681ac9d1b34cc2268d5092e7324c2268c98929b148422ec45d07111de63bc870a922708f413a488f878e0e1a143c28703e617fa245c041091522162a287ff9976312c1598cfa8f5b427c7cd469f9fd609ca34ac2d704b91a460f581ac8a73322464082b3185d14de13e85fe897f078c0e4448b81d2024c7d34141828a050401943778b8a19847cd4059809601646e2410b9efe128a02dc3972016107202cc04f009a38446f7805b0a6a14dc29c810b00b21a7c34886a080b301640268def05be37e40278e1100b614d470d82d71bd20ddc70b8687111e0abc7004377809a37bc02c82d71bd230ac616804f1c22016c29c810b0a6a386c1bb82e50c76420422c848a8217013c708804d1bde016c29a8e1b0a7201641bb8c2d1856189416f82d71bf237a40858e1721021194245ce0d203e) (q (ReplayFast.packedGroup 6 0x364287520189c2143428784af084d45a68b4868aa3cb17ac2f491570d11470e0749192a2d3150c5398604a1bb099c1b342f58a022cea12fc58f0b4243742cb827b05ea097c0d29168a2e7169c35f880f0f821a2c7dd8fa2a157190c2a782a521561a242f4849922e51b0e2e19200863b1bec3db831d0d85005e00b908e8f7709a43dd87c68aef15dc7cc457f885615fa852c1fb1fa508860fb826904410a9632191e4852f051c8e182a5214a056400f806d052e02aa852c1472386055c152802124453f4e18f87f59fa61b122bfc4d90af31fd42bc857f214a1afa8eac5bd0d99459e8ea9166a2f3153c8bc5227a3221502912c5a70d7d488e037810ea4431ed48c2521f80fa0a42815c5172056404a8afc14723e20cb236ec6dd22bd3cde79b83768887110c1bb428783d63e4c143503b851640ea90ec783072d070e10281c2a02b40543fe50a983f62052853c54f214e42a270ec3d51c393f363218fcc8feb1ab43fa87f71036203c831521b8a9a14c290cc51f0ad6356236cc34d0db1485e1a18f9a9f8b0a0c7e25071867e174c0fd90708553153c2d286610c86207c40e844319fe1f0429482a90d15110e2a785170cc21abc321881f103a33fc3e084430fed48561a08376a07716bc81d880d032a150c7c985fea4270e04134919aa42316e437686cc9fb30a5418282ee9f5705bc6fd4f3790361d9c3b548158baa0f543ee476d866e1f3c7d5436586160d9237ec13d09b23cdc3b68fd90dfa205490851bd87b246f2908c6c50af64612907c599045d483631c82a107be134a831d0630d7d45be21e916f099505160a283e109a53cc60e08f30a417151c3f851f38b7608ba827c28b0b763efc0ff91f2a03714648274ee3866e07e42da8ee28f6f1edc37d901b2309482613d835ca40f3d2415181c8a40b051c7de52038a9a3e8a900c54d235e3eec2f5505d866e417284dc1ff04f6426a8ffd0150e8d47f67a8903ca3f7055c0ae8093029147e619e90b09ec318847b082cea3ef19e435bc34d0d6d47d626e8de085430a7c150517583fe45d28f9d077045d1f3e7e987cea3e3168426851ef8086010416a40f986ee03e48d251ed8ba63e6a8f5cf3506ed47a60f081c8a3cf17142d38f98a3cb153c85484490d11429685288089c0338040b78ea68b47176c2d151e3828e0caa8f0c6770db1477e0508228a3bb04f473051db836646da183c295020e0c1c16851d98bba14ea8ebc3c907191e4e3c99138a3ab08a40a882cca3a71a242248526a3a319f417746838f4a19243568517101a0e043fb868308a1473e11382cc9f1319fc7c451cd893211428e5c4dd09b22c1a8e4c3bd2255471e51581c7176945ce207850aa0cf12c43389066a15f00a40c8c29f22e607040c885971e61070e0e190aea38b1dd43ce51c3807e01040aa518589b24612693c381227130f661e8d26a383273c2a289d2849b0134024824ca37f0f543ec51bd8baa1f62221c689088642a28ddc05500ae15024c6c98d083946e60c782f2a36f170c2a686630a6546d60e284cea36713840a38f76a36300e401e8452a35f1534331868aa3030d448c0466b8a3219aa8d6c413227117961c0864d0a2e0f5c26b85a919fe1e443ec880d0bca0fd28d5c5190b9a1f628d4c4370c75413e2e687dc8ff3135c82742a1854200ca264c6430ff10c8e26485850645469e2e3919ca34b0e0485451a38cca1a2a8d0c1c705dd1fe633287f8a33b104c2f451438b8e153c2d28381082642a4884d0ab0bd140be1c7840c8cd719ac3fb47bb8bd606cc817429983660be41774201853208022c1c42b0b9207ec35985a91cc21eec30786170b053fc62ee86750a791efe0d982f922fd1ee6074810e8b071acc3dc87bf0fee3f642c18326888b190c2224e6189ae46723ddc4d707ae1eea6eecddd02fe3982100c2011fe13f0e0e181929e57010c01f822886a717841a98f2a9ce70f942f64df182de37c21b9c37322112c3e2d485a5161d397e0e1867b0d55397606a80aa8f771eec8ce4e559ce605dc7294e1d8b6e1f626ecce5d02fe37626edcdd302fe395a6e8cddb02fe397a6dbc16b2285369e6d38e5502fe37426d3c16b02de36da6b7ce1d02fe369a5eecd5d02fe35ba5e9c5c71f852f265ee8bc90a8e2f4a5ebc54f17ad467e262850aa33b10ac1eb84c8a33716942a790a9215617aa1b8c371071546662e485eaa32f057406a8f54a32b13847bb5193826a043a8c8c057073e00ca801c1e5039121e626288792005463e1cf848ca31b15145ed518b8f421fa28c4c131022d426e0e3909aa09b19f482651878a9a2f128c2c42b0991460e5de8b5d09de2e8a798c25d1e6209928c0cf410b323caa8bfc6630b8615342998ffb0d151ac6358842b0fe93ff63218ffca2fb0a2c8bdc5bb0c0545e667f87c90a52085c2f55177852a06948b950af8bbe0974857853ca2eb176c13e85bb0bfe08ac2a1819522e145ce10281c1032545c62d686470a51133e270843f887a050426684cf087e45be1f08032a2db07140c9443d887a0f7c2654ff1834a064a484c51f12123e9a14bc2971fe145ae2d2854f19fe1f2485483ed0bd145a61ef83e1028200cc0818156a2cf0b3417a8229029613428b2c54f20cb41941bb509f8b8a16941bb854f213d3f462ef862d038e150c7e851638bb607fc13e85bb04ba0b5c11545a383fe) (ReplayFast.packedGroup 6 0x2e9c5d786630b9e0cfc5878f9a863b18f429689a715860d7c2bf831d07b61bdc2bc43db8b9e198c28c84d908561ab42d3854d0f5a272435f8fa30c8601340da84a11022203c11b87d50f9246f43ec87a50f8214c42f483db236248748f24579979615e455f457f8c3a0c141a28fd9240e078c1ae435f8afe0d142bf861d1fb20c1490381e306bd15fe37e90448af30cfc2bf431d89b210ac5e28abd0cc2174c19f8579063a3e6a517c2671f2d1bf619d8ac30a5a1bf45448ac48dfb1bf419d8ac3134e14b40fd8b37178a19842e98a2f1f352cde4d381fb0dfa0cec561852d0c462cdc18285cf0a3213841b38267169640b43a386ad09962c441e985b30fbd2cde4d385cf03f61bf419d852d1f7228be40f881b0e921bec82e833b060a28bc1b38267205a26ba517c3050c4a1874270836704ce0a2c900824703660bcc88091cf02b91bf619d8ac3134e14b431e8a2f0dfa2ebc5d38fb9161f206c37d91f515fd1bf60fd833b09b22c3c2e7857f0dfa0c141b382670516480c5e5457f8cc615fc7dc831d863a206a587c4f917891bf619d89cf066e1bf2517cac5145e2aca4fdc6250c46051c7d785a109a5269e4d389fb14622b0e30e86e50db127ee1a9834b134e14b431e861d178a3f640d989fb17961eb4000904493f71bdc82249a793f60d2c4d34a2f89ea2a524d3c9fb145e269c296820715132af45448fb8934f13e4561852d10361bec8fa8aff0a5a206c37d905d23ea189430e89cd1176269c8bb84ce958719847dc8f9b0ba22d0a18ec4d9063928be2808a2e9513206c37d91f5151128be4fd8341068e2a524fdc501140d272633185a70a9a431a3d6c5a7236e431435f4739823a43f2296c65b0c3a14b45e8925b0db114b632d850116910f761b584dd0dee2c2a1b5c65b0c3a00041ee836b0e7217142968fd9060a06cc1ae826706820ddc40f87490faa46dc5e181c71f2e28ba296c52d24291ce637280010e720f723cdc4f716bd1ce632d923a8a5b207c40e8cff0f820a921b5c3dd0002196c26a86250c460dac2e2852d1f2a40448af873909f22c1239cc4d7145227249098bac8a5b2c3c2e2866109aa2b0c546916b100642aa1b5c6e50cb60f7400086250c46496c4bc8977159e16942a78f9520223dbc195813f0546050c51d89db0b4200cc2e4826906d6466c331866506f62f6c5d2919106f10f7600086570cb61b945f182c98cae196c2808b5a80031b9432b84dd00022c742808adc80030b242d384dd0dca0f742e186630a9a00041ae852d04ce0daa000c63d000114b62a691e30b4e0d74133852c87bb0f7426e86e5162e140456c43dd860a0f72397c5c70b92283a1eec2c90dca169c26e861d06ba099c1ee91e309aa14b439788cb119a3f640e2843e8e5f19842e2836a8a5b2c4454486610b8a0d043d643dd8dca0d7413391e30c3a150c2a78b11151219842e283411f36207c7ec862d0e9206cc7cb89fa8593136426e82c907ba153c57f43dd89b2137432b8b028593136426e865716061b94164850123950dae2f5919b0fda11243e090bc85931b948e585c50cc2136431e82c90d161a2417c844906ba099c8cd8b36859317142d388030f9217ac133830506b908463fd90aa831b2dcc5bf854716f1016e8718b7a801f188c30e84cb0b2e1b6a000c2f922fe1534331852d0cae178c2b585a70b860a9c31e86230c42187c30e82f905920afc1ab91af216e200c3fe81cf0f921bec00085e90d8206341088237019a09cc3a78739036d000633185a70a9a170c85b91af10061f242f480cd0ffa1bec36087d50a62146435687d906d645fc0e7804d22e6016c26e84d91ffa0e4c20e879f0f361e3439783dd0002003c0348e8f024238b202dc5a70b8614643568663235e153485b9173100613743ea87c90fb214c42f4836b075a0ffc066805aa4b71b945e84bcd8a9a15145e65259897619543514779842a0fea2b0c7790ac10a9633082a4a4af1b9480a51f3851647ca888c27703b607743454ac781d602640a44a97a2221b9454b8ac6a4ab077c7f45111952e2b1c80ac34d22212a5e2808a968c87190c2d384d9202a1322929c3c9008a01440688fe48d2f1a5c241863aa4a33abc75a844d1c5103fe09280df01fd43668b8874d2025066e0cd90d8a49f03743844f618c6e3d8284dc34b213541463269050a3eb19248fa480d8c9a2032587c5a7161d45b614f916ca09316c48245099809a42627fcc6411ff143fe01d90fea49b150c2a3853b17b5492e03f85748b2b16c4824819d0b293cce27685bd1e6518ae31584caa4930d9c301830f2039491e26c84dd1601476633a91d8850f0a2c14352458666276a531c13d14c5490e27586ca94bf1b9452f85972483138440c523f82de38323c9c3d50f2548ee58f923b16bd48e63779238a47b170c2f445d98dc217625e9c5a917a548ee8a18bd0a47313ac36645378b76176c29b52379e8a098291ac5d11c39418e3fe87fb0df63cd4831523388e211d425c8386a37f16cc8df51698dee0be4187831122d148c635985d303f61f62365c65b0d95484627592108e671e8c399522f8dde3e12916c6b303f216ac3ec50bd8c8242f2915c3c908e948a632085af0a5140761888a7281ff407407f4565a2fa17fc2b28a72a44701dc083919688d711ac09b850ca4031384911920088d71434235850ea447)))) (q (q (ReplayFast.packedGroup 6 0x5c32b86f706da000416485ad0f221ccc28b86ad0e96195c32e86230c3a3ee43a38b4f0b02170429d83fb06de087478947478fb20f4c1eb8d53167915b631e8001002e33fc3a3880d0a860e0432b89b10f22000416485ad0d5a005c28b86570ba244e48df840f208e18144ce82830ad91d2e3c883d50ef248d23a3c5bb20751cce2c287788db7195c36d904715151b6e32b8cff00020b242d686ad002e145c36d8add0ba21f641e983d91606138437ec81909f62be236dc1f903f626a48ba89fc8c23000432b863d085613d4228838115b9000e164800110361bec76e9013002e1b6c30886f70592206c37d91f50cae2c0c40d86fb00020b2480991f509aa005c32b865d0c46188430f861d118e231414b8a8b20ba26a414580030bc9184632b865d16da005c32b865d0dee244448a82c90c46188430f861d22c22a9c19b89bb0516000c30846db8cba195c164861789b2136c57645e58b761792308c5bb122a24442f2c28b24910b2632b865b05922f8c2a9d1f7002d15462b8860488a710ac1c084d708a512762dd8f930c0510a63b28ece863b1cc43af418b860a3d620c4c4e10a1d005e32e8657002e0c74047c5011649005e00b81890cae1b6c59e40178db6000430b85ad063a195c31e801708f2023c2f28add1022203c404838119fe1f243d28f350a4e150c2a985450aa22d3c0c5836d86820d0c54d83471415062e26e88ef11d617147cd861108a2114c3168125141644ac136841b0bd9023e36d865716a9005e36d865716aa1b6c32b86fd1666000430b91f5102233fc828803b101a15442a98809101e1e941c084dd063a171436d85ad0d5e145c32b863d0c4619a421490172056114c24e847b031603846a9879107a61f641fa83fb06da23bc04780168dfb0c7432b84ff15f11b6e280831c8c2f0b2418e44a58b4a13741c084a523e9179632b865b16b647d456e4189863a195c32e818909ea2c922ccc8111db906262cc84d900020c7432b82a70c7a13d45aa901309e2062456e45998cae196c27b8b5a8aff07dc1349136863b2b0c18e452d81b2109a252cfa523590f7627b8b548313203c3d288110f2233fc26c842b0b5a1ab41c085e520a220343fc845308a206242a98551042a04940cf873309490c76000865717be169432d8be30cba2e0c58e84dd070247d4408879106390d4609e8206864f1374406874d0d890c768d68b5c801f151491e400386ce0afc7c940018c4a000432b800f179e0d3430e830505de06cc8fb8bc7063a2eac9028003158220445a387490b8e0d3c516833d03f61d2a18ec0010cae13dc5a340038cae000432e8b75000614b2007c657000214045a34003a3ea2c32000c0010cba003c551800316ee0d447b785990c3a0f72001c65d000215fc50983430cba00042bf8a130ba6198418e8b69000614b431e8f9b10361bec35f84db15cd0c7632e8001001e4814551400f801e197400086db001e04ec311831c801f000432e86fd16d22b9c296857f1426000c356863d067a0c9c6f084d51646003c2808b76801f0d34007432790123d440fd83270c2e205459146fd80021974573852d0afe284c00181fb0c7a136c1eb86bf10121bf43da8f5122b91bf632e80010afe0cf450940038cba0004001852c8db704f45b44643901e1f0440887d50cc618f4312861d0a660a64345457f8cba00042bf8b770c3a0d3a2bfc65d0a5a000431e81b506962dc42bf85a70b6a2dcc82789b68aff0d1c5518305069619841a085cb068e2a8c7cc8337241226da001c5b315cd000600186610afe202479a80010b9f174c90b40018afe202479a80010006190c19d85cf13da478c27c8a208c8719847cd85d1140d173e1a080028aff14b400191f50a022b5a000c001036b0c141a581b48af30f140f6857487bb0d2436d43db89ba136457f4003800600041b5c34d0b190d7e1a4858c84931bdc8be40038006188c1a28ac5049204ec09e8baf063b1384266424980060d1419d834b146214b456281fb0d5a2c442d991f510123d441938617102a2d2a103ce611f1647d20dac6250c3a4682001c0010c3a411400181b5158a0c147ec81b3038e28c437b852d0c7a2f2c10385a706d647fa103cbcb0b9228bc1ae41f58f9e41720dac003208a0004296863d0c3a081c8088f6f23c60cac51889cf0b322ebc09d85b509b21bdc3db8bcb0e8e1fac2e487ba80074114000852d0c7a1874001820720223dbc8f1832b1462273c0fa8baf0276136437b87b717961d1c7ec85c904d206cc0c1824880072b1419e8fd9038e28c2000cac3134e14b42bf8001178a2af433085d3067e3e6c40d86fb23ea2c22000c35f0dee0d7c561857f134e14b431e861d036a0c740018bcb1fb200041ed40038a5a18f430e800307ba0cfc55f8fd907b706cc3d6431d86be2b0c4d385cf0cc615fc296863d0c3a200c3fe87fb0faa1bec79a831d1f360f7419f86bf0b4e2afa18ecbcb23b63f620dacac3134e173c331852d067606d43fe87fb0df63cd48fa8f9b162106d619d8ac30cc60c744d3863d0c4618740018bcb0a9a1a2426484991726123427084cb06ea142a001c5cf0cc614b4153863d1f36206c37d91f51616173c3318f9b103e1f243ea85a70a9a46dc8d786890fca17ac2f484c9036a127c250823704da3da479e875f07fe000a18ec57f1586269c296831d1566) (q (ReplayFast.packedGroup 6 0x195c30e85bb0b1e1bdc2eb91bb0d56138440c861106ce18140f2901c8143187432d80030002153c0238be10a86151c5ed86ab0cba2e1437b80a10c0a099c2eb824913b606cc0fa836f050628ec2a78be10dee2c7c1af8b5f03ee16bc28b83d50baa161c37f8f9081430004023865b0006153c5f08b1f0b5e2d7c207865d0c3a07d41b785430a8e2f6c3558b850a2e188c05083471a4e1e3c1af862d147607dc40a435f870234d21a3c1b309ae2efc2a98acf0d6607e40e38a3b06570cf412740a1808e196c00180010a9e2f8458f8b5f07aa19745c283810b5e103c30e85430a8e2f6c35585d712ee25e44ed85bb0a6e17fc0f18a730656349c1fc84d50142041c0ae432b8cb6011c51d85d507aa1874001800103ea0e3c3c78795015e10320fac5470a9e2f845ed85d7249900ae26e83d500020e042d68003054e18f48099143068e20444078cff0f221e9440690511f9a0fec6938543032a031c0fa802b06561264282845108aa33ac216812110d10cae0008d27081e1384285402b80020e0432e802a83eb011c32e862306de0dc41c5838d1a96187424e8b9f0dc62e62015c4e11e3e0dbc1c5838d1e4e00ac04084050166386207cc04706d607d4583865d15e2000c07c8a8f0002196c58f88cb119a188c18281b513fe0cac58d854f06be204482e89ab099e0714100435f8b9216b467f87c922e217ac0ca826704d2459c4d541f586d607d2195c6f70bae011c1b58305119623341b384e103121794152c28d244629ca07cc65b01f2011c1af8b1e85331354578853b239503e61a280f883eb011c0e0c4f715c103e6023835f15c2011c1af865d15e200048f18b0707b20a94195880902764882023c6230532140402380f90682154c54240f981f2011c28084ff15a6190c56c40f9808e160407c82990c46070428086250c3a177c8dd88ab0aa613842678a85099a08147e1813b034a07d44d040478c7a000c33081c101f200041c084dd23ea203c3d287c10db6204467f9051101a155c2aa85431f9a1e443bc85810b5a0a64311850109fe1bf401d83fb07ea031c42e804711c2208c47388d51cbe133a36dc4a10d1a048c22a4581800603e400085ad0382140433087930b1e0f4c2cb8581070213748fa87791022202467f87911e6a20341fa85cf0a86103c50486f70bf9160614c879307a6000c07c80010b5a1404330851713ea173c40f923113f62a1207cc65b0002000c0e085010b021b6c3d48a9d16ae0d0407c47a98532188c3d48d530bb6163c2d086f705063f141a592368f531b6c00085810b5e000c28086610a2e196c54e8a0d0f260f4c918881f0b9d1e4e14c86231aa51bf61e98d528b0314042c046db93f60a62321c0030002151c330863d0c4618743c9434789361ea214cc4f905310a9626c901285331f3c28086db0532000c0e083470f9e000430e89eb069606d47ec8a970366151c2e5920b0c86062c3e887d520262ad43e1880305490a6628087cf05320d2c50242998a021f3c50283410532140437e43478f9e196c5148347069606d455c8bb306820a623e7c65b0fa6070400186610a021f3c2e747d38a022cfa3e7c81b0df647d456a47a9870247d43d490168f6f1ccc17e4779a34a185e3a691f48383000c33080010a2e197431181c10ef216b43db87cf0fa6174c19f8f9b103e206c91886fb07a6185c80947d38a0228023e7c7b70cba48143e747b78cba1eda3bcc65d0cb6140459341c18cba07041a3834b036a1de427c829906822a820e0c7d30cba189430e8305069606d417789cd03820a6448384ce85330a647dc47d3868e0d0432e87cf8a022a423ddc54f23391ede27c87a78a022c823c9c7e51f720e3c40e848d0f8240223bcc4f916d51d9627c84ff16c11d2e19f909e8e8f0894062821e8e67155c0eb91708dfb06d459c46db868e281230bc4d5099518462eb828d244629cc43c85128b8316c440045818cb62b7a2b6c6f7208d15968e9901285330a6440e455389c214ee0a391f120651276311861d09190a663e087d300060004312861d24160a647f942cb824e06147e482fc8593175c37b85bb1e5615920c5c6f703150a5e37b916906cd023e1458017860a0d9a001c5530cae000c00b808f13b1005e00b86f706d9023e31e865d0cae000416485530006023c5c18b1d070213744ba89710b5a1ab428b916109c22d7456683d5066e07e43628f11102220241b78801203644ca047cbbd09ee2d72001c0030cae1974047400380020b2400b86570cba000c3d388110dee0a5c165901286db195c31186210c3e18742dd828b1e560d9c15f830f062212747c98a73084617fc8dd85708597135430b84dd118e231458189a90bca165c37e8adc852f0b2400085ad002e195c32e863d0a76103c2118425071a15b414b84f906d90a5e16480010b5a195c32e863d0b021b1432e86570592160410780010b5a1ab428b84e1052e2a2c54d88a5070217447aa87930596084c76d458189aa137414b8a8a8adb083c19b86c509aa137446388c51eaa0c140838c4e8a770b2400085ad0c7a14ec36284d50a1d14ee16486570cba0cdc29d84d50c2e13745458297160514ee0c4851106da1264308436d8cae411c55b4003802e000c37b86da80070b2400b84dd00061bdc2b640038006000416485ad09ba0e0467f90510a2e1ab43a5880d0a86) (ReplayFast.packedGroup 6 0x170425fc4bf05dd170617c830d060a0e3453f86410a8e0ccc14985948b3315e42ce8f3f15922f2c28f8bd50c5218dc873828517c23db41778fd9061a29fc1c683350a8e34622c0c27b1ed915e628f856b061a1bd42b6c51f0ad618a431083670acb1a8c1e88cd88aaf03ac87b45558d420e342a38d588aa718a428f86210ad6079c35183d10add150611589d48a77339466a45378b3a3cfa299c3cf0549149e5408a750a8e29ea26bc26913a5071601881c5074513362d9863f0a9a430c6f044c988163c92250c63f1391115621b867f092d114e021911288a3361c6cd82db1b251046379859e866310448d98330887f014c02b8496885723a4472803286630cc4208842b085b13fc2808b30885725b44b49160882b137c887441186622b242808a9886630cc454c84fd14be2ab2198c3490662104455686e523c1104627e8a98880f015c88e43dd825e412a1c6c38d07ba2eda1fec33703f20cfc1fdc5d3052d0fe60f7829087ef136c6f0438d89c20e345ef850116a90e36372838d0b2e0fd633c86d4871b20645cd84fd16a90dfe1e083a486e30a4c3258fd286db07148ad435f84d22f4a1a3c5170b5a1ef476e432b8e020c92188c3fd0af60fda152c51f0ae10a668fa874d20a10a5e40b82970c1a3d1a14bcf9b0c12205a12fc5a70d81093e0f681aa848f37ec75281671cd508460498032836b1ae48d4418b8002010c02082d281cb15042bc853c808f0d348984003830e41e482c40019586197402380e515e2084432e80470cb603945c280030c7a188c00087fd0df6378476b84db16de1bdc2a9836d15520cdc4df402b8dee1442000c0010056202407280470cba06d450c818b16ce196c5c285ad0a2e188c123402b800618f401580470cba03940c58b670cca1a2424c8211123e246c32d8b851bc2135437b82970a260a2c152424789e62dbc2a98b2903ca2aa20dac003005618f4023865d01ca062c5b386650d160be40da821083170844000865d008e196c0728b850b5a00ac00182a70c7a11e437b818b16fa198c7f98689025612641239013102233fc293837d09461ec43b087b6848f135428641b58dee07d20c5c2110cba039402386f7031606d459441f585060d9a0dac3d50422175c000865d008e196c0728b850b5a1ab428b861d208e06d45548a19015e0cf42ea81fb049e1c340d98799205e15020c5c0e5008e197459480e5008e197423c82110002196c5c285ad123a246401580030a2e18f4208841503ea1a24345812b02161ccc3e286f7208e2aa40f2818b143107d61ea840f04220394023865d0006198c5be85d70cb62e1435680010dee45f482381b5137e2aa450c833703ea1662108c0010cba011c32d80e5170a16b40018b810422135480988110f922ca410ac5c70f75084632e80470cb603945c28003170200042d686ad0056145c31e862316520f542e387bb0fda1fac3f487810f821bec3ef92291bc23b5c109819509b626fc5b785531552079450c825f04f620648b38b6705f2468a0fac5170b81079635990a881f304ec7de40e58002196c072804701f22f840018b1f22862d7a07cc00103ca404c02391cb01ca000401580a103ca000c2d6901303ea1354023865d0c4603e45708b170b8e198c7fe8afd042a08420fac0471635079600085ad005618f44088cff0a4e0dfc8b8880f0f821f243ea80a101ca011c00182a7163603e458b86630b863cec7f986890bd617a40e684a1019a43fa072c02b00020394050800101ca16b40158047000618f407c8b170cc607943e287fb101215920f2c7a10006011c07c8b170cc6079400080e50b5a00ac32e863d0c4607d457e82152026203c3e08689093212741c785310b9a2b8210ac7a1119a232c35684d5053210fc40c8a8f15c20f4c2e6901b0a6607e40d98201135507d63f98ae083cb039401580470002472c809881119fe20340e08b0681cb00ac02380010cb6189458f880d0f8a1ed407281e5177e39848ee813b1f5e2b3a0f2c65b008e000c0158001163e203467f880309922e940f2865d06de475c24e41e58006000401580470cb62c7c4068cff100613245d292410002011c32d8b1f0dee0e04270850f1d5e3d1491f40e58cb6011c001800100562c7c4068cff100613245d285a101ca49045df40e58cb6011c3cd40a18c2e2032015c0030002153c02381e50c7a0a9c0508b1b0cba2e040728bb900562d620f2c1e509ee000431e865d0006011c05081e5048e03e41538b2901cb136c2d686ad0aae155428b842b070247d41038811101e33fc3c887a520a21a0c89e87f908a611448d880e5018e023409281f501f61c6438988f90146101c10a8e1c848f155c2a38555054e2c5c4b1895f16fa07d61c0842b09ae16b48fa82071022203c67f87910f4a1a0c89e87f908a6114407280c7024a3f9a0f2c0010006151c02381e516a6028400080030a8e011c0f28b170cba2df40158bb483cb000405085ad0d5a000c2a38543008e145c30e86ab01f207940fa856d15762d040d991c703f60caa0fac61d0bae150c8dd86ab014203e4023802b11ee46d20f2c0470cba2dbc023865d16521bdc023865d123618742eb85430d5606cc07c91bb000202842d686ad0a2e0f540f285fd0bfe18c4211826705163f8c50c89bf062217540fb85870dfe091c19d836083cb011c32e891b0a86))) (q (q (ReplayFast.packedGroup 6 0xa2c29385370a92273c19c8d1c8a93167c2a38a970a92274a2cfc9d9159a152619c85488a77150c03f8621082111de89d8fae84ff01fc310854317a2147c5ed854708222f8a127c6290c6e147c29182f104a641d2083cfc7190101fe28f862104fe01fc08385430c22167c374918d17a1041e0838523049e0a9c23b8cfb0a76439c0d786248a77041c23b8cfb049e0a9c31486370a760bbc16b862599760abc68c453b80fe0d14567807f12ee041c23b8cfb049e0a9c61d86290c6e148c2908d1905620abc1998c4b1976276c16b908d05e6029c32e4477849e0a9c083807f0c52167431b858b0a3e15ac36d8f7d0a760bbc3ed8c371ef61c0423b8359159e08ac2c0c14113b615561998cac8a770a9c7be81070db630dc7bd86832201093e08386290c6e147c310853b0ad6155412781f119b20f44351835905de16047b0424f820e062e61d8637031616742c585230c420b3c851824f1f4e029c11745558a3e15ac03f858b0c4243c4541453b820e30ec03f86290c6e147c291862103da25dc54182d1059e18940d3853b04f6155414481c9025a022417783592202167c5f184af1aa114ee03f859d1e7e2b3c4bb8d19020e30ec31486370b16147c2918ce7045e421463e831b1a520d2c0e48a3b05e614ec07380911f4d189631081070c6e0b3c03f827f0c52148c4ed8f6103560bbc0f4834b19ce09a451d41ed8b164392083c07f04fe162c28f8621061a0c14348856b0c2232ec0838a8321ce265468c86c9042e0d6c67341078a3e0c342b5827f0c220c143488cbb00fe16742c586211e7e346482a810702821b24367835706b605346948ce718fa085c18d899e82832f440ce89da820f34642ce858b21ce08ac1188979159e0d542458d29063631f203fc27f0b3a162c28f85a700fe0be418683050d2215ac30881070c963cfc68c833506722a5c566899f0b86198c1158267216d041e308851f0ad61a4417c85a70b3a162c53a8a7b1502191c2e19219235e0d6c4018d19045645e44ca407f84fe148c2908c3b00fe041c0f686250dfa33ec62581230e1a1ffc65d81d705fa425c3ad80db01be228438b8fa718fa04040a08143012602645358a45180e30a41a891268e1b148c290906f035a339c0438d190e360ac41c38a4f21ea29d237ec27f03da188430886e38dea167a32dc2930ed607e40b183248c4b147c021889312aa22144b0456d80f601e42b741ed83da15b22e6c2b3212d07b628f856b00fe18d429086210d3207b485a847283db01fc0838f7d0a8630dc53a8a610142293a083c6370c420b4203fcc3b0c52167431b858b0a3e148c3108041020e01fc2b586db01ce3dec7d382cf049e07b4053856f045e0f4413d90b90d4513361ac82ee80ff173437a807f020e2ddc13f851f178a170c0208c3b0b3a14843108611179e1bf479f8ac5066e0cd44e78a7521463e9c053838b1622301c69884dd07de13322e6c27f0c421892083c27f0c42041c2e686258b3e196a2e6c107204609fc2e6861119f613a43128c9c820f01fc8118a7504fe169c31486370a3e15ac36d91010d060bbc3ed833b06961b8a03fc6290a3e01fc08385530ad51a0e341851f0ad60104084863503ce15bc7b28f528e031b6c28f856b208244022a9c6f524b1041e03f81070aa633ec2e684e9193a4864312c1270a4614843128387010e0ea41df83c7035a34f46a38cbb009e032c337c03b03ae3fa2312cd550c6a147c290862108da34c425484b90a120e946a38d3d07da100c570455380fe09fc2e6861080ff041c13f86290b3a18dc2c5851f0a463dec17890750db60d2c12982d7039201fc041810f004e03a4058822b0aa615143128a7b229a28d22a9cc6118fa05cc6144107808230ec13f85a70c6e147c31082a720460b3c0ca81070ad618448b88cfb0f8a1e0464e87a10fda203c80984d50c86472c5c18b7d0b8646dc2f581d10dfd041e3108637059e041c31485930dea167c35185530d0607b422983d10cdd190e29185210c851bfe06482ca8dfb147c340856b1a311b8e51890b115891b6e314863705e241d41a586aa85730a4c19a82b88dab32f4674821918111ace65e8cfd05663132355c1e71ed91a0e28f808100fe15ba32ec0e70065196e90c86118a3e184232bcd47081230a2321c1411f69189628f91c08c2f0f241c446118c22153c2a28bd88c23147c8c38bce8c1b179c67445558c52167431b858b0a3e148c2aa45e58c5218dc12b825505dd1736314862109761a922e0c1e9035516665cb8d548af332748768c848aab3dac83a45498526193c0fc819d1e121d5c15c45418c6a148431083c908e20e2a0cdcc9317fe31dc0618121033509fe5e5851f17aa16742c585231e7e2b242bc827f0a920c2418285c1035a15022a4cbcb12ce25ac28f8bd50aaa33bc6468cdd1a32077c09380c90a8e15247c145558aaa29fc199833513aa439c5f0455586ce2f2c4b689690a3e2f542ce858b0c4215542a3838d0dd22f8419b89d5045e428c0538fa68aab18dc31082d1054e162c64e8cfb19ce049c0ed80c91ed21d7c3a88279066e086c5f08c0702a21b3a13fc5791796147c5ea86290c4209fc2cc835506b2155213fc59d1e7e2b245e5851f17aa18dc291862104fe09ec0d589d50b820b3c53f8333104d16662ce8f3f15922f2c28f8bd50c5218dc291859913aa) (ReplayFast.packedGroup 6 0x148c2908f7d035a34c404390830d351e560cd8cf101ee1d7c65786ab19be076c393875d02460bf23afc7270eba06ee09181d705660bf20cdc19b0376324c69983571a4205b41c947218116028a1c9d151183d0bde10e8d0484ef095c7fb41bb992631dc0908d0501be06ec38b80fb054e0ad43488cae833706ec39680390e42332402687930ebe337c0e78c93024209dc11a823d183e30d417b872119921d7c66f81cf009a0e4c01c8bff0f2a066a17bc75f19be1c846648039009a06ec3968793039e324c0908277047a307c11a8fe084ef34b417b839304ed0bde17b8d328f2b148c107821920da32ba3afc1bb0e5a1c84664879311421d7c60f879917fe022c051820f06e21e5465747998a46415c6578721199206ec39687171a0a0ad4870820f1cba024c63b80df01f60484649475f83761cb43908cc90f261e643af47a1856a03ea3ccc05103de06ec450852300861a440d59057054e083c5ff800d21ae046463b855718ad1d7e0dd872d0e423324657875f17fe1e56682821d21c11d7e834875f1a091e4e6968523019a03040638cdf183e2ffc82b90691a0a32bc3afc20f21c10e4e1d48392837706ec390c2df05b6315c690816919251a6e1d18d2a8727147c69683b9194634bc34e910a85ef147c2f185e71a621a6c2b541bb99921cdc0dd82dd05ee34c40e98393036e061c65783050d210e4e6908d3304760d6c66f42f79a4218a42c98d33199218d42ce851f0d363d7488585f91a5a0f141e88cdf04ba34ac2468d2f047611ec2018a028377332402687370e4200e431486370c5e147c3108c5705ee046406e811108f20d5466f81cf0f26020405c875f1f621c1460f8d2b047a0e4c0dd47938f26307c0b38c928ebf18a431b862f0a3e188404080b901a63ec43af87048f27324c0af8f4f18ed1e3e02681d30e091d7e69683ad1a551d5e15d8d2a8d5718dc31082d120dd18c61d483cb194518963128cfa8a6702f40648c148a2b16742c5851484f3164c2c582790a661aac2ff45338eae162c3188fc503ce14ca3abc2830de625723a8c5470a8a0e3238dc71b02be0584605474f8bd63e8412f47338a3e1bd437b856a8acb18a428f86210aca1a8238dcc5302e6303a074c0410a46148404c80e900651c4e0fc8fd28d931b24567924515051c362ce863720411b6e36d8c948e031c041de83bb1a851c0682f8d4e8dfb148444746db990614bc64e465d8cba3562295c5ad0c8e14ac80946838a3e14841d1465d99ae14bc69f464d92e630ba23bcd591a66149465e4107820e3272193c64d064d05062ce863708ed01fe03f81410c423cba30bc745044917061e883ca8ae307cc29943cb83e20a921b8c5230b8109fe65b8bf107de32ba0c5cc85042e32320a0c18b028207cc03f85e30b3a162c28f830d060a15c429983cb0d2202041e283d121aa1b6c79f827f0d9232b46868d111a12013c37b8fc50d56331c64681cd20d6101405a8c1a84ff062c1828a830d2201fc2ce86db1e7e0dc20a0c18b04fe050432e83050c2e346232ec18b04fe167432e83051a323cfc364465d831601fc2ce858b060a0a2c348822a8283062c13f807f0b3a18dc68c865d0d2232ec341814b1f5e1b6c364814115051b263648fee8db716742c58f8c8d930ce419b8a448d0709fc0c58691197634642ce858b180e08c410e89db132a3cfc7f6465d860a062a30bc69120aa2a0a1e5c51f03e60f2a308cbfb1a0a0fbc686459f8a420e2a193c5ad064d16067468c4c8aab31840af8c7c8a932fbc6428219190114ee11e8c828a6f3144606816718c914560538230899b320464482af191911160f18f6c86e3160456742798a3e148c13c42ef86f611ca13cc28d050607220c5c18b187609fc03f86290c6a167431b8621059e3cfc222824f051a0a2c141828f1eda0bbc19d8279139e276c4268995130a267c2d68c3703f60cd47bd812d06e234647f184d5065e0f4423642798c6e18a403f844505060a347b682ef06b20cec145859d1e7e062c13c8621031618dc1678a83148a0cdc68e444580fe1bdc1b3427984f22b3c0a0855484f33d2c19c8809195a3d440ce876b1589062e61d827f00fe178c31486370a461484021818b20de06b40d782d71efa072c10782f319f6339c8468d19193a09e4093874f0eba0bf415880a70cba312a0c5c07f0a46111403f85930b16062c29b44118bf60d9a13cc1db019209e213fc07f0c42150c208827e8577147c2908485074909fe29d827f179e255415d8543099a01fa13fc2bb0a8601fc28f85150a7609fc2668bd88a4f118c30b44cd8c5218dc14682830a923db42668d50888b07a414581aa84ff0aec29d827f0a8e01fc31486370a3e148c310828d05060a2c0d58f6d088a0bbc1a28acd059e0cdc41385268a93093c0988c3b0c52164c31b858b051a0a0c7f18f6d079a0bbc1ac85fc8a77150c03f85930b1614de37b85fe8a2b25842a38970857709fc29b82bb0a76162c2ce851f0a460c2418281ad0a4e08ac2228339104d11164ec854713a50aee2a1807f0c42104429b827f0a3e2f145e786630c7e150c2c5807f0b26180417c86ad0c6a167428a85230c420c24182830b035a149c79f822b158a273c19a82931e9632b466e880f04321d543e0844517f60aec3468b77222a03dc24c84728a6f0be413f807f0a3e099c29d830506b6)) (q (ReplayFast.packedGroup 6 0x1c7c0034467819643ca1f8c4050ead0f2601c803b18610e260038f5f0a82001c290838907150e5e6a790f91a790e2607480510a42148c0038045020a00cc12ac09102b10556813838a824b18d431b85230c42409c1678389010e06aa07fcc7b18fa1a1c63640db94fa2e542a68547171d026628f8a6f0b3e1d442a78a76802b001c64f8015181e148485a86fd193a03fc64081d90076014402285930b3a162c28f8c97077602642938c9901b632142bc860104aa0334092915518a6039c7d380910a9208b44e882df0a42409436d4125819a0144022879f02aa326c09284211f4e0fc40488bee82ab148486541258a4204141c540db8132325c02880450a46148406d80c717de024401980e706b6093a06dc0ff0ebe0264641804d0a4e326464e8c97077632040ec803b0a42036c7e587af06b632241c58441094d036e2938c9902560d6c6444099993a325c1dd8c2f01b62fbc06381550132048c0928c8924a6326204cc0ff19021d7c6418187009a32740ec803b0a421c1438b809918ca119c07e40998ebe320c06880992131055664b80db17de031c6178c9d077603fc64081d90076014402285930b3a162c2bc86010a9208b442281550aae314c2908467072d05564228bef185e319486b871102aa1c1c3a990e881b730bc29080db024a0f2464c40db80a214842918045012200cc06d8c2f192e327407f8c8103b219ac0668c850ebe320c0c3853901f61c64398819f041e41a229cc35b0a71033e640875f1906061c06d8091019e30bc8488c8d0e2a1e82335c66b00a214842918045012200cc06d8c2f193a325c1dd80ff190207641c584410e1119ae290804f204a325207fc66b01fe1c7a12acc89193a18a431084990d0e1a9412a40ff8cd603fc6448c9d0dfa18a429186210a4e03a464c86a50d0e095482b81588cd7327407f8c890dfa18a429086210ea63264352868704aa432c35542558b26162c2bc8601071903fe64e86fd192e0eec291852103d61a4484081ab054e30bc01c85fb1932049438f825520ae0e2c1c38c8508820efc83e80cd03ba325402780fe84ab00e410783bb0b3a162c5f7822f018e00343c782551905167e28f8a7914dd13b62c9858b0a3e15ac1e58602857713a42cf4015802a001c276851f1ef20aea2fdc52107930f241c3454b9a8e101469e44ed8dfa001a249c5b1066e3c3200ac0070a3e00547bc8c9481c32d244d7833715290056003801501c1119e220838a872f0464927408b8a3e022a070c521111e325a045c5fb19b100561c78049000e18a431a851f01820eb40458c9b0ea632643ca8c9d0b3e11042338015185e314c249812508fe493c596854b165d0056003808b19360e3c3ca8c9d0ea63264314851f0c4200545a186db05be32243528687168d0056003838f0116326c2338c2f09da11043a98795193a32645f280c1009218a428f8621002a2d4436d854716b60b7c3524015824a00e41d68647202614ac40781d9220e01a400a80e301c21e2c1cc866b072d1e5629090b48f27353423f8c5e8d3726cc19a899681170eb4003869b01151d5e51e8a57066e262238fc6350a4218841c58387079211c2045cc650e3e03045f7808b07e22634052471f842205fc629469b8d36135431a8521071618841c383c908e2323426a86350b3604ec268859d0c6e162c3108faf0d9e1c7c54e813d167d1c7e26d8a93021a0cd4528469b89aa18d42cd813b09a2167431b8faf150a04f456a46998a3e3de2306cd590c1a3522341cd3b0902317a23ec68308f611f462c46839a72120462e421180a603ac10843a58d3215aa15dc409081634da07bc3c30575001e649800701ed0e4e314863500a6015c249437f8b16188436742f780a240e20cdc0e71f4d001e0038c3f01d2307c0b78c9281d3014407441118a3e14841bf40f782ca31da003c007033633c407b81db03ae337c3558cae800f0e4c696819b19e2048c0038c5701ba1a6c07d8111019a093c66f411181ba012c696819b19e2048c01c851f0a421c5438c871f1f960ea41d68d2b074a11e40884007872634b40cd8cf1024600e402987570d061c643c98007183e0124382872d0f2a32bc159910301f631dc06d8013033e084417b8bfe8423148c290803f04211e561c98d2d0f261d5c0cd8007183e03dc31b862105a2066c07b86ab19be012467881230072148c16b8f7d035e3324698820f1225001e341871900a6066c6788123000e32bc021855718ee037c3ca80fa800f1a0c38c879919be0e4c69687930eae014c0cd8cf1024600e4159910301f631dc00380130aae1c1401f872d17fe08640cf4799833633c407b86ab195e440c63b85e522411e4e0658c928d070e4c69687310d060334060879319be307c664875f83c6095612a8f6c8d070e4c6968757033633c409180390c52164c2c586211f96013c02680491a56332460f8683010e0f0c1e28f6d1a5e34c435282550d0e337c30085e707191a0e01c83931a5a1d5c0cd8cf102463f2c02786831a551d5e1d483b9075a1d5c697439383360e4c63b80df19e21a6c3af9096811b023406280a28d37066c3ca8cf08727324c34d80bd07251e561588d048ebf147c0e581df03b634c466f85fb079e15ba34dc19b19e2048c0c2819b19e21c9c3af8caf0d360a9c3ca469b833633c407b86ab19be076c09180390a3e) (ReplayFast.packedGroup 6 0x17ec2808625a48246cc270858f0b36225c7bb859f068204ec4398557247223ca2abc2930ca213742d985568bf70d4c03f859f1126194492091b309c2163c2d0859711523ddc149813b247225dc26e85b3066a1b144048f51064a0c840fc833b1fae21322cfc67f00020a540da457789ba1db22abc3350fea0c822a0c467042202241a98541123623dc26f84fd099a24c22a0c4ff0a02234c46784df099914ce27484cd80820114254846e88cf0d4c108808908ce13e427b88f6890313e4279893088ff13ac8ea446786a624f428088d8889f0d0414983350aed0c6e000829523dd08461a9831b11f60d4c18d8210880b015402885a10b2e099218dc31b078713fc28088d68637015c029867f092e10dc17bc4f90a02236a108c05700a613dc27e893f08aa24ca0c5d127080a2632088c1e7078a14d42b741059ef61164232863a8207076c37f40e98816102478d40cf8cc21924831868a80bf03a404880070b3618d42ce86370b16148c310805f029605446328c9b0d9e13446468faf019e415c0c58c9701820fb46078111020a040c1088a8d0636129c6474211993e08441ad84cc8423293426c8a4883170244074805f019e052c108852320ae001c1bd808b020e18dc0a5859d1f5e32342c5862102a21b3c28f875f022214e436d8103152e29b419a8bc2819f03a402f814b012218dc2ce8faf02a2162c31086cf1936001c64280bf019a303c64b8111020a040c06784491932142464f40cf991a16742c580cf045632040c5898b137a0cd44cc40cf8c5218dc84082d705e5017e0748091000e0dec31a862105ee053c6178c9b08ea113c02f8c85017e41dc607405f8122323461780e9000e0dec31b85230c42415c02f8c8105aa033c60742f781d2024431a863701ea0444108c71b18c9033e15a80c114b6325c045810680bf148c07490570122017402f80cf022300fc291852105ed03a607480c50176031c04880070a3e08441e184670222140c6298c0f190a325464d808b0ebe12041f986db15e9119e0638091192d0f0e64b86290c6a14e424b42118c5218d424880e9012208441e18c9918a6031405d809100ba0184003851f181e321464a808b0ebe0da423f86db07362bd45c6878307021eac25143c381d202ec0638c5b184a02e40bb8f4f18f1084628f8521074d05561e183a281d32fac05c817702fe2fb47a78be88123030c05e809121a22fa40aa8beb22a203a20aac0c301220554868808b180e02f45f4875f17e614e4601852f08ce01442ab821088cf001c28f8043128214945f84211818602445f680910186055405e8be921a208440b18bfc8423095c6ba409182aa032c05c821108ce0144048875f1a1a333c2a0859f18f214cc0b18d248b3f148c82b8cb70916311c870820f0155150606582110a46055482b8cb708ce1d7c66781870122017c05c90910e5508462918155017a147c83b854104a630742cf821102c630322cfcc1d02d2302a2a0c0bd20ee150429c8c21000e05540458c290a46415c6088525182614bc2cf835b1855167e6138c290c52147c31086a5182e1a1c5e04541817a41dc29c8c21000e05540458c290a46415c6088525007e02e428f83cd0bf6167c609852f128615022fdc3cd000e02f483b853918420da40aa808b1852148c82b8c110a4a00fc03080b90c52147c02981310112078c609852f168617ec21386b70f1201fc27d839a8bf7061c02f90fa8b3f01542a0cfe5049d14e628f8521166914ce12b80b081170f3c045415582aa41dc299401581920612003c0070bf6005228acc2502ce316a253c25718690fc60808717222d0f262918c3320ae210213bc0d104ed0efe1828f7a85770e2416f8f7e802b001c15d8014871707740ea81db1976420467d438783e60cba1bfd10118b509ce28f854f0a9a250a0cdc053033500560038521216a00520d6c185229209ca00ac0070dfa00520aac0c901862fd207fc12902363172074c15f17d9005600a80070e0206b40aa80e908ce145407f8c271822129c1f840ff802a001c0d68155070e011431a852101fe04a408d837f1a8632e462e80530c863d7c1df838b1a72409c2028d11028203842cf819d0d3503fe28a80150a26001c0d6815501d2119c07f87010a720f240ec81dd06b6329a1e4c007035a05541e480491fd200521e4c03b079215040a58c688a2b005407480ff1852059c0b68c6105ba34a21f8c129007619aa1c3c0450a420e2c1c3871f00e6041428a8fa68713013c0268cca84ab1e4c69d40e9800e14841c58051000e011431a862108e2041407482551f4d03fe00381ad02aa0e2407f41ad810e3d7a0aac6350a4614840aa81ac81ff005423383f10e02001c07f8c29182e30440ef803b1fd2129e0278699184103fe253801508ce0fc4380853901fe1a443128c69055e31c2312c701002a0fc423384a70a721a4407f8049029618942a092548d23012467a8cf919f631b465481d9029600ec3828bf7114244a21f8c129024b049c67b40ff8092129c00a84670c421c0400380450b3a162c290853901fe052c3678231024a0e1c03983bf0c8644ec2a083f10b3e152c335c1d91fd1167e2c586210d9e291c3ab8a5714a2136c68a43f1996e32cc1f88cac8a8300ec01b8bf08a73058400a452783963db442040ff809231f463680ff18d2077c01d8f80894f))))) (q (q (q (ReplayFast.packedGroup 6 0xd4135896501c6084403a807908be0a421f4c03504d62594071821100ea01e41f4826705221bd44b7845f92a200d484f8447867e0fee10188a687d300d4135896501c60fa41bec26906f90fa601a80e30dea25bc33082ad0e9a1fa2156c03504d60ab44b2437d9e562122156c8c917a623ca135c37d006a0ab418d889104d6010c1f489510de6357a1f4c37d006a0c6c448826b07d20fae0ce895087d300d41be80e3055a0c6c448896f0cc20d1c4538043068a0d0c76742ad806a0df4156826b01c6085c10d86a5006a00fc0218333114e0d141a18d7e86fb0ab4135803f0dda0df41f482191b2d0fa613582ad0dda0f9e1be80431da50df601f80430df10d4e15782b11c5d0ae602080431d9a0ad471c42ada42200d4352803504d60ab419988a7008200fc0a9814709f224ea156c035055a0ae44a84347852641c215cc035055a0c6c44880e304d607dc2e986af0b62067478485410e821e0415c8f42857b0d0c76142b9807e010c6be83e911910ab618d826b0082010c02286ed0ca63cbc68d8ed31c7a3c4c31e8659055a067443b838110e10ab635788831296240c15982ad0cc21134223861a84d700d4908803f00861f8c4244199866a01da01ac0350a0222aa01ac6d10ca200d427c8501119e189446c40e38422140442b4077867e0fea01ac199006a01dc22f86fc80ef1cc42668352806b038c01a80770c7a489426a870080ef00d40718041007e16bc03b84f104d64894136c4d502b909ae31f85fb127101de2d784730082011449083f70c7e192c496887b057247ba01ac0e310123cd401a863d0c12192c23985af1f3a01dc19f826b113a1cfc43d426b89e20c6c43f40778422216c278885e806b010402285fb057a00d426f846f099a126403b892d09f623b203bc80f0f82038c368807700ea01e403d8661217a119a01ac80f0f8220443e4844101c6169c2e285e3042200d442f8939104a0d4c367866108f217ac2f486890d1609ac13684190256042a15ec5fb09d2038c27880790bc601ec2ba86bd0082011423784cd093224b42408922833311cc2d7835281c70664071890d057a14cc49442bd833213ec47242b98c721aa2112c3390b66145c0ce82251e860ae481888110e860af43ec42b987ce0fcc30b8586844b0ce42d987c50f9a1e043ee8745101e08941f590308333038c18d85bb0e26084415c819910b20d1c42f84f510ad0d1e020803f09c6051c0ad41998e260c6c07185bb03320d1c41c837d10361bec1fb873110790df63848041008a12b43c48846868f1c4c18d80e30b760ae40208045068e220c4818f4b10123cd42e786610cd2252c2568922868f07dc2e981990b661abc28b83470672124c3ec881107ee0df2249c3d510e50d1e0fb85d303321abc76e834710220f5467f849307d23d0c43944939dba20443a1819903ee174c357834707ae16cc112819d06fb481443f42b9833216cc15c849310620df444f4493910e3c0a1bec5170ba616cc35781f70dfe3b8c408886f19fe1d0c3ec8339033a3d0c15ec3e904490ae60718493033216cc108803510422144414886110a61d4c19c8f4b033a07e41498811101e33fc3a187550f823d0c824821f0e8e0ae415e837d03be048c8888f828927084442c88391206124c44d47538422010402286610cd2219c256885a8e2700fc02187e28333084401f804303320c6c461885510e220d43a9833f0e251d4e45d85ad0422215401f804321621c4e3f0889487f707ec1fd41998636066214bc337052d06660cc87128e9b3cd42e7471390e23d2c4048f35042223143c48854833306642ddc6470c96220a0ccc0e3033224342a9c673061a154a0ccc211003601e445788550caa3b8c85d889503921f6a071c6bd00861d4c3b686f300d6350407188bb0e9a401c43840e38eda350435e86f300d616ec0228041061a038c416883f05320e0472082b31e0d038e3b686bd0de601ac18685910c92084407188611dc63cfc44f40e3a3ea203c3d284dd0c92010402282990702028438981991c823c1c2a190970d4e038c8e6476d863608443c9878f0cc2219c44688c523ea20247a8876d114a080c423871312951e4e40d87670df647d418d821110aa21c43b68f4b112a080c41a478f84221e3c8f68f9b0ba2215a3c7c2110b9e0d0427c8853240a217a3a9c31b1116230c3a988091ea20844432876d1146080c421871312891e2633085ce8edb0cfc3f34753a3ea230a3a6c5bb10691cfe00087ca842301e403b807500f60842398c041007e13840ae471387021374389472b8e863c2238fc5c50bd51c4e818874d1e85139e2738da888cf119c4914709907613ec41b470789d61c06020803f02b91bfe7a586c1066e21ba239c041008a10bc25484728b5f0104022843109be11d2268c43109be1342240c54f0b8a16bc3208661007e42f485384f110061ff43e486fb0bd20fdc1f7892f095236821a9c6d109020d4a37ec041008a11bc26f88b88db700fc0228da31e420fbc79446cf926e153c49a46b780ee01d403c807b0a9e255a352c31b11211a6e0bb8db28d333a2415a8ea08d230874416466b8b6a1c4a2fdc4e91b51150628b87dd0e7e3c22233c95709f623721a9c92109f62362108c467042202241a982c70a8202cc32885fb1156140446546518ca2140427e89308ca323dc27f88d28bf7) (q (ReplayFast.packedGroup 6 0x1ec2138019016201040218de51b5608946f582b50d8a14bc861403f8e0e084443585b30c96010401f80431b3a390c77083f3056a1b1440887c90bd208e62928860833b084403580af10ca104c03a807b084e00d400e900d07461324108801900ea02c470a40af833a16dc0fb83d5006a03a40358707015e104c4b286ad1e9620448d5836b12b102be03a806b042201e4057829100f6109c00c80b101d200fc1228241043208e46b342458b6e07dc03a806b042201e405782910baa0f5403d842701d21c1c020804319c638cc7628ce1056e0ad43ef8e1d0fd620442f686c112c90676057806b0e0e210c0ce88488473010401f80431ada36046c682b3047e08f422840af848a08e419d80af00ea01ec0358427006a006410880b1007e0074022858d0746038c1f784031ac908e611c806b048a1c1c4b285b301d242c445180af006a006403a821101620d2401f80451c060fbc6b1424580d603a403a807b084e006410880b1008209040578dab056a37f2120c06b00ea01ec2138019042202c40218240847301d403d806b084e006410880b10086104c11c8241815e379211cc0e9008200fc02182391c8a08a471d835b055e38da11cc0e9056a0acc78080e9056a00fc021822906b63c520cec4130b5201d403d806b084e03a40208043008a1ab4325819d0d821afc11b83f31db20ad471f4237808200fc0218d6d056a3602112c03f008a382c1f98d66833b104c2d485d507aa01d403d806b084e00d400c8211016203a400d8079102220243cb87c90bda17a42a1819d081a308c1c7881523b208dc0e48dea833b104c2d48041008608fc11c823d102a33346918c45196a0b6c1598cf2806b00d4074806b12d223dc0ce880f0f82089448d88cb0e0e00d44bb84a512a90896383803512ee192c11284df09ee24f2112c035008201146d484cd08de25c449884990d6e1994344419d806a01ac4b480e9008200fc1368707006a25dc325922482b7169c8fc40e9806a224c37280e9006a1b6444940e9806a19e4449406b806a067407487070de601ac2c8803f00861f8c383803523ee3cfc4bb884d1152192c0ad419d806a06748fb8970833b00d407491f7007e010c3f18707006a25dc426833904820d144aa819d1d9e00fc02187e3006a21340ce821110da07dc383897706721ab403a80190162232c6f182450449090601f80430fc600d442686451152056e1498035042221b40fb870712ee0ce42da86ad007e010c0228955033a3b446be88cb044a0fcc3628fd31022090439540e9a3ee224a071c0e91c16100c7044035806a0ab40ad831b006a09ac07182ab06fa211c37482b9008a3c4c41a838109ce20e215cc3e7006a056c1be88470dd2038c135831b057a0d1c15782b887cf00d40ad837d108e1ba4071826b06360aac02180451dbe20d41c08f8510710df6071826b06360af41a3803502b60aac134819d071a1ba41f34347911609a441642bd84d600d418d815b00ea084403c8291007e010c15e888d105a1ba476484731b210af603a826b042201e4148815b006a010402182bd108e1ba47648e35056a3bea15ec0e304d600d418d815b055601d4108807905220104021819d1d9238ac76082b11d7e0d5c15e42ab80ea084403c82910086251441f894b110609a43748ec907d23bea0adc03502b60aac2de8cb085570aac0ad807904d6038c108807500860a441a282bd02b600d407185d30636198403c826b00f61a042ba82ab00ea0844148834706fa220c41f83e90dde3bea1f4c041007e087415a8d6a86fb00fc02186410b4a153c76390b71b1e3be41578690868f01d4135821100f20a4418d80e3008625144458843068a067415e42ab82b601e4135807b0d0215d418d80e3007e010c02282671e560aac4a2888b10860d140ce83430852086c6bf42ab84ce3cac0ad807904d601ec34085750636038c134883f105a0d141a1854f0c821984021804522ca10a41578ed482b701e4135807b0d0215d4330831b01c60104021815b0556099c1348f2b107e20c441686410a9e0cfc1a39065055e0ac4716415b8cc200d413580e3008200fc4a288a31116145c320833f05260d1c8f683331036210c3b38f33100e243409d86b102b6139449b42ab806a0c6c15582ad8b7a48e2155c26b01c6084403a807905220aac41f874b10610aae03c826b00f61a042ba80e30556227c441833f1e6d0aae021854f213e3b1c19f819d10dd00d618d803511220df41f4826b12ca038c2e986af042201d4020804300f20fac4b786610c8a0fec424829103ee16ac6528e2b1d820ab415587ed0fd61cc43fb87df098e24ea1fdc03507d625bc1be826b12ca117c07143eb87d2010402183eb07f61bd471743eb81c601d4135821100f20fac1488447006a25944a885a506fa174c10188a703f641cc36987e90bda10044794447806a111a1fdc2b10dea0ae618682b887d70df41f48041008638ac76082b1061a3afa1bec03504d625941be80e287d300d4135896501c60fa41bec26706f90fa623380350082010c620803501c60fac42483e903f60fea1f4c03504d6259423383eb109225442d283e90082011424087e90e3e149472082b51e2512061f480e30ba600d41868203114e0cfc36982af05710fae01a83ea88cf0fa401a803f12de119c6c88f2b109211ce10e8efa88cf) (ReplayFast.packedGroup 6 0x57c6e2404181a20102022c06b008a03d477e466582d205b46dc40ab82de1b32049c093015503d61218eea810f18dc31a80f48097012c3324083810e020a262c07300de13122a4c08100fa1312041c0830989072633b854903b1063e0c781c883b305ac35241d58d22075475f81d91de91bb60f882cc80d701ac02242318b161674118458f8b1e40a2374c589241d1b6e2a7854d16111b661588650876f0edc1d88f1a8ca7194c7108e25055e389a369c3350672265a368cbcd17ae2f0a367c64b04bd199602786648d23075434845798bc6147c2b585788d9b05ac6e146bf80961ce233bc16502d6393a2a4c5e70ced041e08385490b191ade003822917ea337467385cd194d10c621a843123f503d607a837c8cef059433b46b182de36c2354c0cb07763fa233bc16b1c9903260648676817f02fc33b46a582ca39220d6c0c9035917560b785d48d370acc32841dd9cb605fc6eb40bf819a02fa0eac1dd03aa076c34c8eca8d231a4434cc2d70c491a460eb81df1d8d078e02a81e30111194e34c82b105663a2a2eac16b1b6911d60ef8652829300a40168148861f032c34842cd80a217520d3c1a7061e0b32238c47508e2452c04446978d2e1a6c06380c11ab91a6e6bb80bb1bad1a5e06180cb017a359a0b9ce791bbe05cc7314691817a385232cc6591c5119de74c894d1be50b1e1e382c68ceb373c0bf8e5288d3169c31f874e858f035c163437988d20de2337ce870cde3aca05fc0bf1bad19be0af8e708537015414d4665809236f2292c2190a49197e01380aa85370a6c019818f05a1196670f81671b5d0b1e163914487e304841f84653877a436a0cec7170339194609190950201193e18480888c8b11e408b4245820a0004122464380020b0c31d4641844e3972312c6250c8207740e78eee8c83189477481d31de918960e881df03b63bb230fc1270cdd186e098840688e70a7423942458906091230bc1650c0f181c0bc869a8c0f371c0bf8e46800b0ecc002431386261bd41b045fb81aa0fe214bc1f9052d0ff62da83fc8bc3009c058410b877a04a408545dd8072433a2ebc083243d175606880888b9b0874292c5250b19172e0408087052116f617b82628b770d0c4be45b7868627722d8c33b06c516be37a90428b1b495c2c689ce8b2b13a4289434f8cea0d3a236c63b08da0dec003458d8a0226ba238d22b08e1161e2e585c51465037e06f85cc81bb037458c45758b521f2473987d884db0cd4136456f852a010a2b6c5b90d990c8630c83208acf0ee42a2c12b21f915061eb83f709b6432204ac095015514d61349198833716ac0cd453381ae109a273c0d50521139618686a6899f1b9418d44cd8ce24302264c69d06cd08861898366833700dc01d8220803300640cd414180320502263c0190c85101e00c8406895b006430344958032489a150c0190541124e00c916e89030064906447380323e22237c019099d11a600c919088cf00648cb445f80322422228c01914e5111e00c91528537006414d443b80323f92214c0191025103600c8f56880300647d443fb803210ea140c01905010fae00c8f5487d3006463143e78032290a1eac0191fc50e8e00c849486fb00647d3436b80323d92019c0190065022600c80888693086c10b8d80839317842ee81c8868f00641e68fda85930a2c164431f8ce21a5a03dc29300f508562d28214863719dc36c4003839a000a08cc63f0f59002e08c800a860f037c58c42f3839a448a023c679008d0b6e2e2872e85ab000418342d380022e2a168c00105a90b3e00082d08583000432f42bf8c3e1884311861d08ca0b0215ec0011ff103ee35691be814b193c2ca401b8cc24192008ca71000d002e06e80fa800b0fbc0058711014a0014008801a85730adc29a8fb0856f000416b407587de01d2155c2ab1d56060c6ef42ab82e205bc703426d8df61d9c149909d0afa0c7a135c129024e1a32122c2e30c75090600082d2847300042348f7a846f001c5fe83ef1a49023610d808c844b0da41d58384842307ac15f8f390aea442c2eb836c833b0ecc01e80cb024e1c12074c0c30196367a071c6610cce2ec2057c63f0c922db203cc63f0c96202a03ac0c3223501ae11f823d1de101166fa8ded04763812021c001059d010600c80891fca07c4350403f85e2094c17940358032014c2b3401d8c9213647d69184803700f41f783b31ffd006618d801d0422010442a8045003601e4108803f006a02bc7ee81c900860062022c03f006a02bc7ee806b0ad9010e78c82431de5010601f8035015e3f74022801d117e151445d40198422006403a80b101d201040218de71b5a0ad46ff40af869a00d203dc64b066a4292022c01d00d6230a01fc6e50069007601a86e5006a0dac00e88df00d6239403a807b084e01e42b788dd0a8a1b6a00ec21100d602bc432841300ea01ec213803501d201040218045033a00742c6803f1db238fc15983571e0900fe01a801d0b1a084403580af10ca104c2e3870710d616cc03a807b084e006405880e90086038c40887c90bd2150c01f8ff11bca0b9c0bf8e6481c716cc32586c10d7e0fcc11b403f842208e200ec21100d602bc43284130b8e03a403a807b084e0064058801b003a011403c81c90746218c071803f0816084403580af10ca104c2e3870710d616cc074864b00ea))) (q (q (ReplayFast.packedGroup 6 0x148c39986e50dee01fc04f906902c202d416781af186e026432b8756816b05842c9859d0c6e0d5c3a3826109920b442db409f8e7205443a0814f0e8a001c01e859d0b16083c053822b21be0f2405a8c35046a027c7f481ad009a330205ac7390e821d14003803d016a310c7f4419d8a3e148c13a905706fa41a4222836104a6310c0ce4445a0d2148c82b81730e821d1416f8c43023d05866468c7102c2306a08fc007007a327c08f85e486fb148c82b80d50e8a11dc2c9851f014e45f413d837d0ad6149c22287410bc2310c64f860d800e00f42f2c0911fd109d62fd836304ea41a416e817284eb029c16e8086831b1a94585406980d204940c287290f0e10843984069800e00f40348fe90f1a108464b40c988ee147c0c640b58192027e3a082ef0e8a11dc2bc864d04ea321200cc59b0b3a006404f80d10bca02d22fdc4770b26162c28f86030ad618346a8838c8b9b0cdc335447d88fa1c122b2c56503be074c661456599f6074466a4525800e34345fd807518e113266478c1d02c231ca23bc6f50992148c186863708ee010c82b859d0aca47cc1b8447788ee184401085250976464a292c4c920de0c3461b84770c2221d428f888900ae12c47e7887c88ef13243148621061a1a8430883d10aca130c1ea4251800e0dec28f847704a108c611880071a3a356460485cd197909962c9859d20d209942fd44c98dea13221a4c63700861adc7bd85250692179c2aa44c989921884371422d8e8e08b2264c4c90c211b56840822c8713001c01e809102423fa20cec007193e352465e8c4d18fe33f40eb819d220508b62ce858b045a001c1bd86d4809301243af83888e7f08c439f80068a4b001c5fd8cad0a4a34623a3c52320d91ce60488c97019a3212382c007116e23f41c089248d4f1a9c00346118c52188418686f50d45062e003837b0c2234345fd8c1b03163422119c007007a1c147f488a1192e31941198bee824b32040e68c82823f32f40e68cd681ff03fc08f404f8e72049464c4049809e01246104745800e0ecc1da8d428e833124875464d800e0dec326473f990232345f785cd19391ce609581291911047e64c811f18a51cc666781cd196d1cbe7b9856f05da19f48f447118a5e249a36ac4770daa1632359c5930b161acc2ff407180e601c415246b38ae2180a1d6c11d024e398a1ccc3ad0732402c20f46a787560ed469c468d8cc2416c346436b8fde0dac3534641a4321acc04c462382ea19046bd4591938e09a451340c981923212125c5d30495123e2c889168803123c02b84008a6f18743118490881314dc20184091c1d107634391c8877710741dc83ba896f3a6c3438e9c87770ecc1dd8f1c896b12dc25a808884eb243c48582748dd72e04368c711137d14a62d285288d8f1b1c27a84f116611b1e59d84fb170d1a2631f864b14c916e633e90be844716ac13481f7044511a62dc86eb0d8d105e7fd91ae87ff07ec19f907287231b445e443238c7e1a22190c3e9044107f6324863f154d06de28c86ad0b4e18fc2a6866304be11a4408880f0faa1f243e091b70a6217a48d78689039e0e4420b83ff02561c2c3ec873b03f607f40db424186420c8a0c7c18f048110161f083df080a00ca236c62908d91cae2a684688bb718fc7fa905284fb176c13e917a8e1f05dc73b81811c8d1a565318a408c8305d405d8dde85df188431a82ef000d11b631086370c6a11b20d4c1eb035118ce31b837105a107fe0ff8694818b03140ed821b0e1e0232313c295059d17d6141912082ef05dc0bd8e588be31904113802922b108fe2f8823e857b153c15e41a5834a15ba195c64b05260caa178c6270c660bc211fc5f5051608fa349c33f100d1a3e349868f0c751976040924a847b08f432e471b800242ca388c269143111d609584748c9f035c04945f7866e0ce451f44118bee10422ddc30b0c9d16de38883410b6e0ce42dd471186821c42389c3ad21f91c461a189f08d630cd419b8986847f035c04a423d86821ac211dc23d047608fc6b0423d847a358a384c00707e60fb460247078b6a07e4195470187a20f3430246ff87de062a37ec33d00f51ac61a189ee8cf70cfc03d465d95920cf451b45558aaa3272128c65d1285027604e82508083014402046758dfa3742303c1791ba914d629a860702d61ac2240c1450901197e37f8c6702f63242063c6750cbd0016063800483170eb40c546179b6e376a29ac13b0c2d13362d58534876f0eec1db41a1839a06820f0c4b10999063e0f0818e8317031c0c5444f8c96113a24ac67b09291bfe0b2817118e91bf60b5816f1b811be66f88e968d333a540918e2286df403c1b744978c7e097a1b7c36f092d075634c81d4847b08f46c246db8776157a294d1090a511a9636d86a48b13460c2c484f509e22cca2c4cb3d09f62e2212ec5890b22097212bc2571cf205dc73146cd81a63fda12bc16504ad1a9658a8b0c8d232b4456a84d915bd14de29b8f228cef052c035467582de05ac6e240ab8156377232fce6302fe377a2eac1d703a23af229dc5d50ce914de2058e1284af05ac72841d983b239520bac0bd018635a20b9c71b0a6d032629d8c0e817f032405f4169a486475432f810e82c7095c40240f581ea39e473181751d5503d607a8e8502d2394207ac1631cdd01ae0b9806b1b96059c728406b82c2) (ReplayFast.packedGroup 6 0x351c61483ed0a9622b201fc01100a2015c02980050c5218d43418409087e235a00cc0050c5e11b4027401183da0064008807500b6017c284858b0b2617fc02483cd07aa18a431b851f0a4604c401f405f8a120f34003805f07e614cc604405f88ee021c90c40198032004202dc0750022142402f401180ea147c290815500fe016c00384770a3e004464e8c97192a0fb42018ad915ae151c56e408788ee147c3528b0b0ea22c4a008c07f00b6001403a86350a4218842878011095248cc37b84410122001c043870907da122c63c815f06fd021e2cd8635000a132c003837b194611dc28f80871a8e1a9457b8adb09de2c02043c477000e147c04386a51a7a0da488691c507050046002805b00fe022c2cd86350996004437b850e8117166c31a80050996001c6a38d3d07da100c348408788ee001c28f83ed01162c2c589879f0ea21dec8438d3c80ff01d423b85c102c1016e00280750a3e148464d8091010e143c0aa80050b3618d426580071a8a0ecc69d83690806016c2f186e1083e01fc3cf877309fe449202dc0051a8a100c6aa8007093211dc28f839101321664352809f00b60e045a384a11685027e0028477095212f425c92570b121c341f4854f01c2345204cc00706d211dc1c683990a8e2d12043c007000a35141d9809108ee00f42c9858b0a3e17042b583d10c06178c370910b054a01fc67c81cb03ce049c669804d0a02217203ac0750dee021a046c4770a3e407a045c3ed0841021e0468539010e166c31a8005099611dc28f856b0c5e11b400380111a9e1124045408d810e11dc28f856b0c5e0014236800706f6328c046838f0132004464e8d4f1a8e024422483ed15de2b9c5748aeb11622bb431f86630b8614c43e887d50f86200c8b8861f235d0266002859b0a3e148440c83a6811b0014003808708ee147c2b5862f08da131c0088c9d1a9e351c69e808d089204a41f6836908f24332008c4770a3e0e4405a801107b50236003837b19460014317846d0a3e32746a78d471a7a024422483ed06d22ba45718383072a1dd43ce83ba810f021c29c800508ee147c2b58d551a9a18a431a848d1a7611ec06d408b8b3618d400284cb1a9e18bc2368629091a34f423d8ae316c2136c5b24087800a142a03ac0050a19017e0028d56809f014c02b847700e20e4c382839700be013a034c0550a46415c1284005800a015c02984770c5218d4274843f098a11f202fc2730022253a027c39308ee01c402b80530a3e24ac4a4895b0ea20e5a00cc4770a3e00642b5404981b20f3421d40198ae21042002c0050a0e006402f808b0a06147c291815100d2013c1b082530aca327c29c86a700921832034c08b210208c200cc00500be141c2818523003214e43538049051a0a2c13c81ab0e82047a02fc0050a0e11dc034805f0a0e11dc28f856b02a21b541b34069800a141c23b801900bf1acc1b340198a060bbc28381ac800b00642c980050a0a11dc003858b0a3e017c2e085fd1ab213a46a48c0900220fbc0c6405f8032164c002850508ee16742c5851f211215ac117822d06cd00660a880050a0a162c2c984770c6e148c00c90570b820b442fe8641000a14142c9858b0032148c82b863705a211dc2e085fd1a3a0354003837b0c6207bc1aa8137080e01240a7805f206e41a40b982df04c9017e65e85930b1617f423b8527189a0ad41c480991939006600285050b16164c844836306ce053c00c906905ba14d200cc36708ee147c2b5800706f6328c2c5859d014e08ac04390df01ee0f2415d8b4d0712327a002c4e9013e00140a6808d00320314840835b046100663a284770b26147c2fc856b0796178c8be8279078a0dc40248069009e0064064805f024a08ca034c47707960f14024851f0bf2164c2b5917d06e209e42f18745077e017c07f8233024a0244003837b046601a40c2827f0e4a07344508bf318d601d466740c58032093a046c0050282053404f84e909d611dc0b08107011a2fbc6468c650af232140628c88811b013c2ce858b045e1ce43a281850e4a2284292818b1ec21894119804d17e633040468c6a8317013c2c585930c02167411787390e8a11dc28f85231ef606bc0ea8555031608cc1c8809906920cd441941078b1605842ce822f000e0dec84086b7020e0e2c0ce82d31ef506762c585930c021ce40e4818b8e8a11dc07f8555046600444a34005813e13a427084eb08ee18dc0a08153033a00140c582cf0d5630dc39f85110dee0d6404c81711a51062e2c9858b06b60982002c7410e8a11dc31485930a3e17e42b583cb0bc617d48be828304f20f1434b8c430c660dc40c58069000a0d5436b82370b6e01fa130c5fd035b11dc003837b0b0202d490c419d8e821d14003803d06f6167431b858b0a461ce41178161033a0b3c2fd81af03aa1b9461b81071fd201fc27c8880833b162c0b0859d045e001c1bd87470e7e0674372835700fe05c427c8c3d046e2b920cec59d0b1608bc116816188ee164c2c5851f0ad61ccc30140058e821d1423b80070a3e13b42b583c50bc609e402480c9192e2fbc326812500090326003837b012201a413f861f1fd502d623b851f00b6032204fc477000e18dc28f852302a2053c0ce809f0bf2415c16886f706b630dc04c8d4f193a312c048844d07e1027e2758151029e06740a084770c6e)) (q (ReplayFast.packedGroup 6 0x8cc57b84eb0ad908de9088af683cf063c0f34233949606dc57e818f15f61b9c57c8661245e2b8c57982a90b9d08c60db8afd031e2bec19f8f3708fe268a0f7d243149506de0c78afb09d60d3436e418f83de2bf40db86e5008e19e41a683f51fb20a541829101031d06de1188a8703de2bf4525823315ee06dc57c86df02b627da0dbc23315ee2b4c2e385a704622a1c525833503de2bf445a88b3036e47e457a834f13ed08ce0f791f715f908c60f7918115f908ae31f866123cd080633082bd06ed07be2808ad283db02bc28541e78dce2bea09cc6710caa041e2178136819f0c1439740798b6a1b0200bc0e10462005c146828f008201e42118d7508a216ec0898139029a14d203cc0e1002e1444020c4af09660f5200bc017084a108c2dd8366802f14440708503095e005c12486e906ce02a42dd401781c212a402084af002e140c2478f3f09c2126411884d50b6218142a186bd00f2079c364836705f2033c083407980f207b4119810789f2041c0f741ed824a1b1440487b51ea208040f68aba840308ac10042338cc2176a118c1f505060c241858451045a18148458510845f18fc86340e1a02a13840704017802e0b541ea422d85063f141a581c704b906ee1038b82835f0d8413b836680eb06ec12b4041845e02bc28284c109860c341169015097612c426a84e1038208c40208b6f09e62d9a020c4d5045e02bc28284b1097613042619015061a08b427081c10462010455884f31575010626a822f015e141425d84c109864054186822d09c20704258823100ea169c2708505202a13540208201035e00744f241af827a19242d3833d00f6160c52740418ce6130c26084b10a0a000414a80171e9a01040a681ae80eb2b2411e8b8116362ee42d9813d003a15dc03a42318d8e1d9427f823109f22aaa118c649244a202479a84ff1ea217142d3834100223e6c27c86131382286c349832100f61a52116c2810cd901d64ea832114fd012603a804881c3098c11680e0845f084426184c10a061bc41ea84ad0d3a1bc41b3422d89f2098a115c13d04810846378830d09ca1044288420194d61bf451541ef956e2ef4534867b144d079e2fb8999066a262a0aac27d02aa3d147df41078b6a16cc4d240f9827a0cf42c140af815e1b9480a80af89d6138407c80af0fa62efa057c0f909c2079c17a81ef03ce03e427084e90dea135405781070a0208041a08a92820f1354057922510123cd427f880f0f823d2479f8fbd0416083409f803304020d0c50d867f020e0fec8c74201a44a202479a83770a022cf20f7c0f909c207bc17a81e683df079c07c84e109d213540f78201015e1404108833b02f605c40c082ab1cf22b1c7314211a44a202479a8377167908062d382010c92489440887c9061a13942a190dd0e3d080655090351eb629640ad8a1083df079c07c84e109d2070405784d5244a20443e485a70b8a144420785ed04ce0d141b141e781f213842748b0716de2ee40f386f50401079e27080f903de2aec5dc84e916de2c1c0f38201977a1de45d741e789d213845b781e7160d07be07c84e909c22dbc58391f510221f245dc8f49040628ac4e5835f1681079e81a84e514d6150c19a8327175d07061a285ae81f313e4275879b01f213a40f381ef038103e6275879b09d207040f380f9040d007609e864905260cd4362801d101216148fe41ef86a207b627b8a9e83cf13dc59441d589ee283a0e4d1eb0fd106ee7fb80c6836b19243238b74810f13fc04340e18a0203820d7d1010a6900160029118835b001432141ab800a08fa0cec0050d1d0636002871a831700141224095800a02520bbc00504210416002810482e700142cf4169800a06d20b0c005063d055600285a28283001422d4137800a18ea092c5b50b6626aa08fc1150801041e07185cf0b0e28945138a231f3646bc08c833b05f206cc33f831681ff18fc3248b8281db001480080ec81ef0c740dd40f582e23ee2070c4ff1655037e1eb85a70d5a48942a086151021032620b86630191036e14d8200813b201400280d1013903262e1921a818b37640b7816b1b7d02d63168a96813f153c86c40998b2e0f84223853c81230e04295408d80d6058c07a404980921c3c0b58e4a81172a7c2098a8e810f1404599407f8cc21a2a03ac1710e1d01c6038817b02e2060c6e3407180e2181c73b407182ca05bc6e44069860a189a02fc3350655016e2e983fe809f18e4240404982ca05da01fc4eb02d100661e282b8802316d414b400783ae037a002c011007e006402480050a12001c02783f3181200fc00880190a1211dc038858b0b2601b402b8073084e01a42ff404980ae014431a8629087e11dc038805318c230a468f8d3c800b18d4314843f08ee01c402b805500a6001428f8d5519a634ec3418710803311dc038805700a60014003862f0c420e4c236805b00320124382839700be13741c0846912a5017e010801f08ee117c48a85471209016e1c9847700e2015c02a8053000a147c6aa8cd31a760954388403f88ee004403880050c52164c2cd86350b1600fc2fe86e1099610fc2de404f88ee147c46388c10a8e22f2024c05700a611dc038862f000a11b41c98705072e015428f88c71182023424d8cd0807f0044003805300a200fc024808707da145464b404980a2015c003847700e2) (ReplayFast.packedGroup 6 0x46c0e681d3039e32ac68b8cdb20c211041c2877f0eee1cec3c181bd0486306437683c51a0e19141cd40318032343c1da801505ba340404b8cc500c6147428c844d00ce1dfc3b8873b0e3a06e40de81cf046a090c66d8c1901a23fdc07e4015812e331400c8d0f0a3a146467681d103721cdc3ba8015187200c468183b500cd00c66768097198a074428e851903721cdc39680151872048465586270032343c39e87b301de00c468b41218a3a145c15981a2802b00646878ced0a3a146404b8cc503a206e439e87b301de345c39a8723025a046c6818c8b00c600540c28cdb017207c4039411b8a3a146404b8cc503721cdc3ba8735009a006468780630a36145c01e83b50e060e142248d1302a2322c0618bf881df146428b868703be0ef42af40678a36145c2268384805f178c0574019803200bc0338cc505be33b431381d705ae32aa033c02f00ce2f9c0e881cd03a603bc6768cab1a2e19fc241848505b205841e8817681df07440e98ced223e345a017c0ef0a3a146404b8cc503721cd40268019220a322c61c803900c64624017815708ba340c2818d0b01960ecc38140ef8a3a146404b8cc503721cf43c580190a3611e42428d07224a0e74685840b183241dc8a88152812f322c173809680cf2f9c645806708c2115c002809782e23402033cc8b0882006461c851d0a32145c681806705be331408d809680cf340c07780671916110400c8c390a3a146428b8ced024204a4662809783721cdc38b8775012e08946378d07090a4412094c2d70d3632aa090cbe703a2075c6628cab05ca0bac09b40ef81de082208dc1cf0203336c1ad8d1a80cf110400c8c3900c6147428d85190a2e0a9c31382df198a040438a87190e6a1df40dc8067070903f607e8c6e80633ce401890b48033048408d8ced02622f9c0e581db03a2077c0eb8cdb198a345c655829705ca0bac094826107a206b46858d0300a20b3424180d5183200645fc86ff1a0d04860738be70a3a146428b81211ef611042318d03025233140dc87370eea089483f8d0682530b94175810482432f9c086825682372f9c127406397ce147428c8063191604840948127023630e46878ced18aa0b6416f82e1020a331483c851d0a2e0a9c16281a319550c6e25881ec862f35cc6b481671af50af62d282bc862b137c28642f78ea22f6200bc6f7002d007626c801c85df08340a1832c85ab0cc455a42c98c9618fc811827285870b0c16484cf13e50b462748fb6859314044f342c393d213f44f342bb8c3a44ba0c6c67f031906de15d8af1058606dc18d82bb0dca2bc2161c4fd15a10afe1828fd905da19fc88040118682004215ccaeb05722bc415dc50115a10ae62ec8ae323ee13fc57842b7866e07e403c420b8f4e495c5b740ed8dee070a067cf4900021aec79f8fbd068a08dc16a820b01da033a15ac22f0aa10aa609882968387141c28281ec803f007c0e14241803e090211bc01f046d07b600f81ec802f007c00b4041803e0102057c01f015d0a9600f84b48543007c2dd404f803e013a14dc01f070d0a5e00f83468503007c164427f803e124a13ec01f08e508ce00f846e845f007c2284119803e10a2044c01f081901ce00f832e80df007c1fd406d803e0fa202bc01f07cd015600f83d480a7007c1d14033803e00ca028c01f01110096861899a804705ac6ea400f8b4a003a00fc01f00da01cc21386f70045007e00f802380a2014c063402189ba046200fc6e50dde0084011801f00ae01440128055046609f4282840909b213d448f405589ea24ca012c6ef004213bc00f4023803e13d44bc40218dde00844bc8501003d008602b80530042008c13e84551201008e377801f078613f449940218dde007c01082f7127d008602b805109c2102426e85011199007e010801f0046009447d88f500aa236c03786f7085501be11788d70cd213842e2806f11a2408c8878875028e113c44c406f845e1384037807308821bd48cf422f89c201440298233095222b446884dd0ce9015602b88fb00aa014c37b88e90b4e13c446b914f046623c424c84a90cc2234426c822f0942150c29f88e284fb12a4119427982b2470c0ae42758a0213dc5df4137856e04da139c273202a3f52139ca551f81062e174818b2201099675181651cfd098e0ed81df0bd508262419188838719fc7e881c71e5a177c0e18209073e125415081152099098616181ad02820dca11cc1590472054a128c2511d3d062e171818a84af04d488080e71ef63dd4241818c84ab116409b41ff84521ba40ff4253817600dc47f912884a309440b58e6884a305bc0b281711bee39f477f81af85ba06ba127c0e722020b8416c82bf090604da124c4b10de21394124856909621bc412785370a22044c228424f8ce212c437883150d46093c21c82490ad2158c25886f10a22114459a8dcc849f19c4258813705b21242124c4b1046509162e5852c848312f425c83d4847f0cd419b897a843f264481189ba80f316d403c913f043d08de00084731e7d08ce0298eac8463440403441ef8b52469a0f3c5c30e55063e27f8155831e2bec377818f15f607bc0aa81e715f105561198a87031e2bec0aa89f7046208da0aac233150e06dc57e818f15f63e145718af305261ad41a5834108861da457b8155134508ce1198f4913ed08ce153818f15f6)))) (q (q (ReplayFast.packedGroup 6 0xe3402f8acd03f20cdc5ae85c7002a03ea08ccb1d0232145c5e74119814e2e0c37b838d04aa47d4404805f1472169c56681e516b9029e12a86f7071a017c566902304e6029c0ad8a38814f017c56682550dee0e348118273225a20443e48809066a0a4c16485a70d5a04644ec81f90e0e07b489a8bd90c5a150c0538b1c83db04ec1e984d1177a0f645ae411980be2b3412a86f7071a408c139912d10221f2467f8335059203b484d8b1d001f2f3c1c68bd90ad60bdc00740a783de2d7202fcf490dee03b41c68fbd027609542d38119177a28e403c85c9163a029c26d82c9244a13cc408805f0f923e3c16841bb845e144a0cbc3370e0d015602a824e82af2e7c27e8b58822b1b942548034814f06ec58e405389d2043425e81ed204e029c02940dba3ea0fdc1054053821a10cc21a80db00a5021e13586a880f3080c023c031008e164427b89b0808f00c413c8983240a26740ad827302e6017c118804709fe276202dc1d10d7d00c692b811503ee1724134803104aa1ab402d827306721b3c4088743044600542ba8b1c80b70954067902305a62b3407f8195056d00c604385ab006201e4130805b04e605cc12b84f704e9016e19984f900b6095c1e9924080f3481427c825680630d0c1fe807904e60ce4018407982e608dc27c8ab680631abc0fb85c904d216ac7a5864b229a20447cc80790e861d243e4860f0cce065c111824b099a17b40ab8030822b495c08a8a388063449c01886da822b1404505405f84e2017c92b8ba305362abc008925717461744599405f9386495c5d1829f05362abc138805f02760a1c156838d0b4e01dc50e834b0229003e850800f07da3c5a156c29b155e495c5d18271053e2e442d68077143a0d2c8b1405f850e0a6c557827104e60ab402f85b302a90ab614d8aaf24ae2e8c138827305261a2414f857d054b0d04802429f85362abc1388335066e0a7a07ec0fd04e50a7e143827285372ccc8c08ba3240a13d45c44287850e0a6a14cc38105320c440ca91de85370e348118b6304e22ccc0aa84a517210a1e37b808f13850a0654292570a022a3a0c8c34b0321093e1b38281050e0ad210cd02304160c142b7819504322ebc14c8b0683db13a40ae417f85620fc2011c17f0045047e12781ed023e2aa426e8a8e823f07b42f186811562093c2548a8f09b62aec920867f07be047c86082d1166a3dc432e809883db093c31f922510221f2454f8a8f042a2b1201fc03f03d9096601f825880e700fc0394297807e1d5a141c03f0d9109fe01f89e284f300fc4eb4275807e2d6a138c03f1741098601f8aca84af00fc5dd4255807e2f8a127c03f159d092601f8b9c848700fc5ab4239807e2c7a112c03f17c1086601f8bbe834300fc4c94165807e2c12097c03f1365046e01f82c0822b04540b8817b1ce9045675281651d01041e08a843709a642bc0d0409d80e241dc32f8049013a08641ae812f060a0b64073c1530472046c0738107021d08661418804813b086401f822500e2197c13d85bf013908660389077043108960389077100a08661b181c302b1085e14f91b884231b940314205840a08446c582171afd084610e821b1d8508167678ef7043236520abc1f70e8615d411141078cfe041a06bc2051e6100fe01f86ef09d6143a01fc6ef09d61b2c1568f850a1a09e432780d702ae04d401f41c98b8a07242f441699eee03c40b440b58a86153405a42098a861534316898e816b02d416141ed84ea2cfc27c8b5e83b307647f0853a832310dc9208233028a06420f5c34b206d077e18282950cfa0d2c8d040f18c720a7c078827e806700cc0378378839f3aa40b78e02839b142406341698cfe05a2012c5a70049072e1e883cf03d906f637c81af830605c46e741ad8eb60c0a0d5c22703d206ac273402b805607b20d1cecd1dca1a1c77341a1880a134a0c6c1671bd105de83b825a82db464c232825482c31a143438528826f35bc0b7816b1b4904ce09987b88253136c26e820a823f009c016867f023d048628180ae823744048258152820313fc2808a0281fb0cd403140ef8de60c3402b836681a3092418d40c18256107204bc2a506d5015e147828d00ae0842039c9e514760ce44c24067986a054a031c0631cda05ac75340639d4e38040b881651e1e06bc741404da20206347bd4035815e1432018c8a10fad0066073907e802b322c00a816b18a9005604b8cc5002a04bc16e8d010062340c00c81cb03a6073c68b8cdb00e6034407e8c8a8033019c61c80390062340c00a8097198a013400c8d0f00c6147428c81b90e6a1cec07781eb0202336c01a8d0b0772423c3858bf9018241dc60c4035878e036401a4101802a03bc0f5851d0a32025c66281b90e6a019c61c80390062340c16e8d01009a0064687806322ae342c1e380351916034c07ec16d183103be28e8519012e33140dc87370e5a00c46818015025e006468785171956068410780ef07720ef46858d17011207cc66d82c704322fe2077c51d0a32025c66281b90e6e1cb428b8cab03420054033873d0f661cec61c80390062340c097804d00c61c2c05c829b1a2e1574138810080cf00c4681801505c20b6404b8cc517ce147428c851701ce05047bd9061054e32ac0e6907a8063005416e8d01025e025c66280191a1e147428d85190a2e0ed40188c3901ce) (q (ReplayFast.packedGroup 6 0xee1498027066a192426e85b30aae173403d813b232a271451281eb0696070c785403986ce000c1b04027804e133c11285010485009e92b8225048613ec12440198442000c189400d801a3a940c18dd2802703ac07982f105da0aec8564007800e015c00180130dee0d84070846a80270a3437b8041005608bc0018fb28013108c004400d82e23eaa004c6f70b29001e12084e905160a3414783eb02121bdc0dd40058c2e369c15881368007058c001800703d20d641aa8009001a004c1548131068a0b8c0c582cf003244142418005004e0a2403680970956046a013c00306b245640c481488033000c2f88152802703b41ac80131d6a04ac001800705ce3a4c0e8806300b200241aa81791cf2006471480390562194405782fd24a23adc3ad814f0c4635ec05081b10a89006675a812b00b24404096814b08f205343118d7b1d6e00dc12980c11d66022475c401382de0022006c16f194100261a583590006377c616800d004e03b400382e71bde0744093805903d2018c004818b0552004c6d78e151c2200e415887128013377c616802703a2049c02c81e91c2e02c46d7812d007635a401b805d01b2450414880510032386c2f183a91c2214bc004405d9c2e377c02c8e1507723fa201dcc2d0356054428940278c4606ac1874013890a41fc118802d22b1003607683591bbe049c02c8007000607a4031820f0512089c3118d69006e0b9c6f781d10026384430d8e17003236bc15885dd02fe003424f81ac803330b402c9101025a11e42448453009a386c220810a802703b41ac8003000e0b9c6f781d1044e35a4311828b041e377c0938063002636bc158800d0eb601642ee830307620eac3408e1b21de3832009c3590006089c6b480370c4603b46ef8127185a0164003818b05ce385c6f783af03a23fa2003c34b100a001a004c6870ac1001e1ac80c6800703b41ac8009004e004c001806100ca00646bd80d50126001a013c00906b203b4001806100ca00646bd814b1cf2129c0bc8dde80333a440eb8063055e0234869400386aa15bc001400b8bc6139a001c0ed06b2002474881d700c60abc01d8013069a0d541a583450506000c10e8d7b094e01646ef800b003243f4056827f047e0b0a00ccca100ba048c1d680a11c520b8c17481048017035465081f109ce17cc2f780948007018c74881d7055e0cec0d0882f00323a4c00590590006150c39686671f721d6c40e82fd05fe1f04095832280330d2c0eb8063055e00ec17383ad21fa02e403a400b9d723a440eb8063055e3a4c033905900061cb4297875b1d620bf417f83ad00323f7a004c0ed004e075c1ac8063055e049c009834d06960d1416982fd05061d6c38b80a300c2032c06180bd001202ec03583171b8a052c0058658817709dc6ba866e8013049c0eb82af05fa1d6439a833b04ce0b9c00482130176061c17981b904963e1c07a40a381da075c1ac8063055e0b2a046c72d11420abc10e8f670145009e1ac802706b20b4c65f82e302de37a413b84a7011a054a057c2b108961942046c12d01cd009e733816702be37a413b8e7a8027004c25380ed06b2018c13d808d015e004c13b8d7501d1004e05780ed011a009c144828506b2018c00980fd00b2049c01d82af03ae0bf43b0810900a20ea4385867702e9004e05780ed011a083c00940af85ce03b40468127004e1104107835900c6175406e80af0db238ba06ec0ed06b217540468127004e0a24142820f00c60d5409680510752002465f80dd0602062c0d180890b2903763b187a3197e1104880818b08f2128c7724009824e00ec15782fd0eb61cb40cf9059001243f405e80c3017737bc2538d88811b083c076835900c60d546508e91055e075c04682d305c60b9c1748e9300ce041482c8eb50e5a04ac869408d81da0d64731811d1d22075c03182af0076009c220820f05fa19443ad8e290e5a416474980bb0119009e10780ed06b2018c013827701ee03fc7318e91023a00ec15781d705fa1d6c38b872d20b23a4c05d80dd0cb102ee13b83591bbe016408880bb029635ea088c28b01da0d641aa90fd075201b409a8eb501420ebc0888eb081ff009c13b820f01da0d64031812701fe052c0ba81850e4a1c9c450875d02320abc3c241199bd21c846c140ff81ee009c13b820f01da004e1ac8063024e03f415781d705fa1d6c396819f0026425c32c40fd831a399a07bc359004e09dc10780ed00c60d5416982e71ef617540338127015e37a471780bd01630ac416540af855e0bf43ad87170e5a03fa033ce911d2638a432980f720b1009e169828b051209ec10780ed06b2018c08c806b186a02c40138067232602bc0ac40e981d203f415781d7059504667bd82e7000e049c1a985d505fa1d6c38b872d01fe38bc1838e7a81ff067c82c8013163238c2003ce291cf2001c74840fd9cce057c73d40ed86aa0d64751826502de09dc6fc40a79fc20272050cea31d6a11d475c408f885a055a02fc27d1e81005600a805f20462e0a00ac00f0029017e12a805f13b20cdc007806280bf003c12a827b04a200545e7808f163a0e348fa84dd014220442f387910531005607e8254801f095402f8acd0dee03b405380ff1706046458e91f5102233fc3e4801513b209ec1a5909b06ba0c141398335001d00560538b8304aa2c748fa88110dee) (ReplayFast.packedGroup 6 0x4f400e81b70aa62c7424b815b032e4014408880f13fe26ac19d87c90f82426c3618b168027003427c800305020d04009801f060a00e403985a700320a54581820115fd007e001801f004e293200fc003003e0a04009833500c601cc2d3807709f227e200fc02b003e1bd405e818e803f004c140802d066a007c015800309f20d0458180e3149a0ddc14a82bd15fd00b601580030502004c27c834104562c0a00fc0130056169c2e2834b00060a040ef909b009e1ac412f88110f92007c0aa84fb09e22b52015c34b00e60284003802306ca0c2403d802b01260234048402789ea291a009c00309f20592006cfbd001a0d14025400d819e0d1414e820300263e540138f3f005a026c00682d11ef6057404b82aa801b080c0a5814f07d607041a28203053a3e54016801301aa0d7416880cf068a080c006802a8027103c0e080eb019e0d1414e82030016460435d8f950546009c79f802d0d9a004c04c85a1041a19fc037803502ba00f40328033008602c40e782df040a06f411d80450b1a01e41f98f9f135500d6101864e805b00ec1ee8023800e0d72009c1a922b20d72005c01300163d2419d9181013a011c01580350d9a1bd401182030546050c01d829d005a19fc03780430c7a123417c835b071e06bc03c80c900ca0d0c26b4047867602747a4804700920cec025c0231e92029a024c6f504060cec04e800b1e92441414e8487019e12a4151800d0085011e19d806a80270cec013400b86760a8c0058f49013a050c009802307ba03ac16f83290929004e19d80a680170cec005829d23a1002e19d836100e6080c7a4835d0102022404b86bb037e078c14e867d1f7a002c00980d9019e031c2854043897e0d7201ec141009900ee1ee904b01120d7201bd1cb025206da016c34500bd001602a830b0071000e001867f02e61ae42708233248210f402485a10b2e00dc002813905a212a48608b35014645b2002c00309c20014270816920ce046a002c1690236000c0898005046600b42708049087a490421b86b901a206740f0803b166900de0398005800613840b4850d00a612c408d4003800a000c038806d054200a60398038800701f40428233005200148a38023067614d40a384e10cea103c01b850d018a1b9416d80030dea0d5c02481d90c2e369c0ed80af026e052c065821b007a010c114858f0c56085a021c04705061a1c033403d808606940ca804702c2163201bc085046600a4002914700fa0732002c4e1087a142c1d0850f010a08cc016802900fa02dc01180030dea01cc1ab804903b202fc00280ab015200dc04185b900e900de75d859706da023a002cda703b6012c29a85e703ba040c1538005029604d40878463076e049c7f4803d006e02ea042c4e1010a08cc01480b301a6142c28786f50a923aec2cb834b01ad021603e834b004501f6119802d022e462403e84e1010a1434285909300e5037619b8335043d032e5ee816b02de356a060c63f0369008e06080231b7605bc72c40a385ae028a012c5c30a9a0092063c16d02b9030e123866502fa395a060c02302e2060c6d940bd896200d205dcc0102e205ac6cc818b1ae102e612e8177207d019e0e485a70b561404097402780ce009a004c009004d001e003802680ab015401340b18bc60912054c5e3039500d62f180348147178c07240a181de009a04cc5e30241025e2f181c2802f005c013409583ea009a049c22d004d02462a88026811f178c1d2408d8e02009a044c5e30bad02062f185ca80f708bc01340758bc615ca039c6f7004d01c6212802680db108c01340618c0a009a027c63f0c9609ca006c067004e04cc17c806100da057461a84671e7e1684040813f028e0bbc15191810a92017c33f863d05b601c4006804f006214044d84071a0060b7c1b78032809f1264038800d837a00343758073009e0112038c68d06860192036c067038601ae1b19121055501861f5806703860182033c0070dee0d8a032c06500ce13e48d985011409019e8c0806500ce46cc5154067a3020752032d1810202287c27e8a0e80c30fe41b1405d9e96277a02cc0311305014e2548314801312e400440238302008a027d1cb04b10126078804e8083136c06f403b9eea0262013c059009201041089257004e017419b83350632016401d8b8114fe2754000c10d034e0004274805302ba10c4054847080bb016402484f716b20124279803b23022a9408a8aac80b313e4024c05900ba012433f84e30aa61054254924105a208cc0b480f1093a16842cb83750782071407281928093009c01d817314ba481455282b90b6601241a6834b1702066450a404980764814552817314ba10dc0138145057216cc02480610276041c05b807080c3009c2d983350526192c01d84cf00c1012601d817314ba012409d84cf004e0cd4149864b007601861528b8080bb017417a8bb880bb016401d81150415016692b808e80af0c1401c40518dea014201dd2570075006637a80188077023c267802700760b4c0b9819500ae2ea492380911601015e067802709f22b2409e8207163500ee01d84cf09f20102028c30d0071010627b8b58803b04f400e8335052615f42bd83250ede461201dc4cf00822ee453f920503222b2411e803b16350106020920505e9010602882d506820102028c50114a5010601d850115b5))) (q (q (ReplayFast.packedGroup 5 0x133412685ed03a602b42a18559010e3a5c6438f631d2a43f425b805b0d32062c7294021801a003c0048343002a206c37d825f004214040094021a04600140078343002a206c37d800923ea14044d6401f806200340078343002a206c37d8009003e00044ce801d01b9007e00780090b4e09cc8fc80198a022a6a00ac00f0a020ddc27c80031679003e00485a7001a005400c804b009a003c8fc805704e5006600a800d001218fc00c902305a6065400f8001013e00140168033005603e4012401f85a60654811863f0042008c00f80258006019a011c02700da0ada010c005001a408c01191f510221f2402a82c306be013a00cc005002a00242d380210032012484e88110f9200b410a8052803318fc2d385c923f207ec00c8003008d0086006804f09fa01aa00cc13d0081005600680090696005431f8019213609ec05c835d03660be418282df22fe07fc0218a97066a01d200cc009001a005431f8235000a0084031825f1022203c3e487c10032017c01a803d005e00dc331854d004a079c8d783230836106409582fb0d3d00be316854303de00ea00cc005004218fc006806304be20444048f510f9200bc03b862d0a8607bc02781f90032000c0224019827a00642a0402f800a18fc006806304be20443ea88091ea201e440787c10696146433185c30a9a00940f391af0646099c137849904b600bc8348065083648b41f183e51af2196c1654079801a018c0d981c7236e00dc03bc043152e1dac0bd9018804318fc1a5800d204601a418282d303be0afc1ae81950366099c03b82b70046008454b4077804e008401b4015802a012a03ad077018501c6000827280df281454990b114a100060028003000204a4004400184060002036d2570da1003e92b800e802b495c00a406ba4ae047a033d257043100fe92b803e802f495c00b4065a4ae022a031d2570505017e92b884a80ab495c4cf4053a4ae283a027d257153d013692b8a388097495c5664049a4ae2792023d25714d5011692b8b408087495c53d403da4ae265201dd257136900de92b89d2806b495c4274033a4ae2b12016d257146100ae92b8b76804f495c4df4023a4ae2aa200fc351000900768fa80048033186481e40138da60a5a004d257000600fa002c013000a495c11c4005801a495c0028013149e006458e830505a6408c01c819500e62c44009809f000600da002c2810026007c00281b7003a000c5834005802601cc14983350012001409280270046025419d90b113fd009e0098009000a26ac039800705f20c2c184807b00c2150c0528b10800b02840398004803f0a042d382930c960cd40098003160e) (ReplayFast.packedGroup 4 0x20ac41782090bd21c7c03f8323019a159a010c0130012003c0058019003a20743e0881f0f92169c0068235016a0d2c38f8fbb00fd007600683770a020d0427c80031525006600780090b8a0074008800d0032003a00fc003156d0076006800f001226741a0801510361bec136801d043d004e00482c90181002e00785c50012002c304860b0592192431f8031142e26ec2e78203103e07f400281fb01f62c92005c00f0b8a00242d3800b0686007c00a8267103e206c00687c90df617b491280130002001427c84130045004e00580130012003c1a1801510361bec81180050006036a009c009001e002c1a1801510361bec12f85c50b4e007c133881f0f9217b400680050826004a005c00f0012002c00a881b0df6097c9128025001e002c00a881b0df600242d382c3004e08fc02c8021052a0802013c00905860cd4007800b002a206c37d881f0b8a0004139800522d60082005c00b06820b0a012c203240a001427c80db1302408c02e4021801e171400482c300220cd4010897b204600744bf40218002278200fc00f0012169c1a1801510361bec912801f0042080c00084f90a02008e001806e80371714131855b0035007e00780090686005440d86fb04be489400f8661103a1f0440f87c90e921d0c2e285a71e96066c13487c70afe)) (q (ReplayFast.packedGroup 3 0xc0f9807b0a1d000e014800180a2003c00684f90002007c00080050026003c0048341002a206c37d826d00e24892000c00f0012002c00284f9002617142d3866100220d042278015103e207440d87c90f821bec91280010696426c361800314cd004613d800d0696426c90480b90f7e2a5a002c00f0012002c00c801b000a169c0068235016a01a4182834b03be0afc1ae8a970366099c3f8918b0e3d001600d90230032004c005800f0b8a00242d38011068200541a581df103e207440d87c90f821bec00286c323ea26e200dc00f00321984009800b0b8a00242d3801d103e20743e487c1004200441a0844f0036) (ReplayFast.packedGroup 1 0x800700e600e4000800300e60c2c184807b00c1000e001830b0002001400b800509c200fa002c00100e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24940 : (runProg 6 (evenMask 217) (s24940,get4 s24940 0) p24940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h94 h96 h102 h103 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R Z5258 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u47 Z1979 47),Z6000,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨Z2908,(R (R Z7000 u64 64) u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z170 68),Z4283,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),Z5416,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2207 47),(R Z6294 u80 80),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3052,(R Z7353 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z466 u14 14),Z4560,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5683 u102 102),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6533 u94 94),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3341,(R Z7691 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5065,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1729,Z5785,Z1729,Z1729⟩,⟨(R u53 Z2728 53),Z6800,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R Z5286 u114 114),Z1099,Z1099⟩,⟨(R Z2056 u48 48),Z6074,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2932 121),(R Z7068 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,(R Z4400 u114 114),Z228,Z228⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5543,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2258,(R (R Z6348 u64 64) u80 80),Z2258,Z2258⟩,⟨Z3100,(R (R Z7434 u80 80) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z557 4),Z4590,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R Z5709 u103 103),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6570,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z7817 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z887,(R (R Z5127 u102 102) u103 103),Z887,Z887⟩,⟨(R Z1813 u103 103),Z5814,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2751 117),Z6876,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4168 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1138,Z5331,Z1138,Z1138⟩,⟨Z2136,Z6140,Z2136,Z2136⟩,⟨(R u57 Z2948 57),(R Z7151 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4496 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z5574 u114 114),Z1317,Z1317⟩,⟨(R u112 Z2285 112),Z6402,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3180 u64 64),(R Z7502 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4674 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1569 15),(R Z5731 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2665,(R Z6652 u64 64),Z2665,Z2665⟩,Z3530⟩,⟨⟨(R u91 Z954 91),Z5157,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),(R Z5854 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z6913,Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4230 u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1179,Z5381,Z1179,Z1179⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨(R u57 Z3000 57),(R Z7200 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4535 u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1377 91),(R (R Z5662 u102 102) u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6469,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u112 Z3298 112),Z7546,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u15 Z707 15),Z4706,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5753,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2691,Z6718,Z2691,Z2691⟩,Z3586⟩,⟨⟨(R u68 Z999 68),(R Z5202 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z5871,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),Z6948,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1065 117),(R Z5264 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1986 47),(R Z6026 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2914 57),Z7009,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4296,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1222 96),(R (R Z5526 u102 102) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2230,(R Z6306 u80 80),Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R Z7400 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4572,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5693 u102 102) u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u112 Z2497 112),(R Z6542 u94 94),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3355,(R Z7733 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R Z5077 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u114 114),Z5793,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2737 117),(R Z6817 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1123 u94 94),Z5290,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R (R Z7081 u64 64) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4418,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1290,Z5550,Z1290,Z1290⟩,⟨(R u112 Z2269 112),Z6358,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3104,(R Z7453 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u4 Z564 4),Z4606,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1495 u94 94),(R Z5716 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2582,Z6594,Z2582,Z2582⟩,⟨Z3472,(R Z7842 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z911,(R Z5135 u102 102),Z911,Z911⟩,⟨Z1818,(R Z5824 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z6887,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4182,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,(R Z5353 u102 102),Z1152,Z1152⟩,⟨Z2147,Z6150,Z2147,Z2147⟩,⟨(R u57 Z2952 57),Z7176,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4506 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,Z5583,Z1330,Z1330⟩,⟨Z2320,Z6418,Z2320,Z2320⟩,⟨(R Z3206 u94 94),(R Z7511 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4680 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1583 96),(R (R Z5741 u103 103) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2669,(R Z6670 u64 64),Z2669,Z2669⟩,Z3540⟩,⟨⟨Z966,Z5170,Z966,Z966⟩,⟨(R u68 Z1859 68),(R Z5858 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z6923,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4243,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1186,Z5394,Z1186,Z1186⟩,⟨Z2181,Z6238,Z2181,Z2181⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4540 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),(R Z5667 u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z6490 u64 64),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨(R u96 Z3303 96),Z7567,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u15 Z711 15),Z4718,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),(R Z5762 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2710,(R Z6730 u64 64),Z2710,Z2710⟩,Z3593⟩,⟨⟨(R u68 Z1008 68),Z5226,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,Z5954,Z1931,Z1931⟩,⟨(R Z2880 u64 64),(R Z6958 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1078,Z5269,Z1078,Z1078⟩,⟨Z2031,Z6046,Z2031,Z2031⟩,⟨(R u57 Z2921 57),(R Z7021 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4306,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1231,(R Z5532 u103 103),Z1231,Z1231⟩,⟨(R Z2238 u111 111),(R Z6316 u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3088,(R (R Z7410 u64 64) u80 80),Z3088,Z3088⟩⟩,⟨⟨(R Z517 u27 27),Z4578,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1432 96),(R (R Z5697 u102 102) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 (R (R Z2505 u80 80) u111 111) 112),(R Z6550 u94 94),(R u112 (R (R Z2505 u80 80) u111 111) 112),(R u112 (R (R Z2505 u80 80) u111 111) 112)⟩,⟨Z3375,(R Z7744 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),Z5085,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z5804 u114 114),Z1771,Z1771⟩,⟨(R u117 Z2741 117),(R Z6828 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4134,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R Z5302 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2940 121),(R Z7106 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4475 u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1300,Z5558,Z1300,Z1300⟩,⟨(R u112 Z2274 112),Z6372,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7473 u64 64) u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4618,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,(R Z5721 u103 103),Z1499,Z1499⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,Z3493⟩,⟨⟨(R Z916 u114 114),(R Z5145 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1828 4),Z5829,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z6901,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4190,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,(R Z5365 u103 103),Z1158,Z1158⟩,⟨Z2157,Z6170,Z2157,Z2157⟩,⟨(R u57 Z2956 57),(R Z7187 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4516 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1337 u94 94),(R (R Z5653 u102 102) u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,Z6430,Z2346,Z2346⟩,⟨Z3211,(R Z7523 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z696 78),(R Z4686 u114 114),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1592 91),(R Z5745 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2678,(R Z6686 u64 64),Z2678,Z2678⟩,Z3548⟩,⟨⟨(R u4 Z978 4),Z5183,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5862 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z6935 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4266 u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1198,(R Z5405 u114 114),Z1198,Z1198⟩,⟨Z2185,(R Z6254 u94 94),Z2185,Z2185⟩,⟨(R u121 Z3028 121),(R Z7282 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4544 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R Z5671 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2413 47),Z6502,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u112 Z3307 112),Z7601,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4726,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u65 Z1692 65),(R Z5774 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u114 114),Z6756,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3613⟩,⟨⟨(R u68 Z1015 68),Z5233,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,Z5974,Z1939,Z1939⟩,⟨Z2895,Z6973,Z2895,Z2895⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z5276,Z1088,Z1088⟩,⟨Z2042,(R Z6061 u94 94),Z2042,Z2042⟩,⟨(R u57 Z2928 57),(R Z7033 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4380 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R Z5538 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6330 u80 80),Z2242,Z2242⟩,⟨Z3095,(R Z7428 u80 80),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z548 4),Z4585,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R Z5702 u102 102),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6562 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R Z7796 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z877,Z5105,Z877,Z877⟩,⟨Z1788,Z5810,Z1788,Z1788⟩,⟨(R u117 Z2745 117),Z6848,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4150,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1132,Z5311,Z1132,Z1132⟩,⟨(R u121 Z2123 121),(R Z6129 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7127 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z334,(R Z4482 u102 102),Z334,Z334⟩,⟨Z1310,Z5564,Z1310,Z1310⟩,⟨(R u112 Z2279 112),Z6382,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7488 u64 64) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4638,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1518,(R Z5727 u103 103),Z1518,Z1518⟩,⟨Z2659,Z6634,Z2659,Z2659⟩,Z3501⟩,⟨⟨(R Z941 u27 27),Z5152,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),Z5834,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2781 117),(R Z6907 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4214,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1165,Z5374,Z1165,Z1165⟩,⟨Z2166,Z6206,Z2166,Z2166⟩,⟨(R u121 Z2978 121),(R Z7193 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4522 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),(R (R Z5658 u102 102) u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2354,(R Z6448 u64 64),Z2354,Z2354⟩,⟨(R Z3260 u111 111),Z7540,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4694,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u96 Z1641 96),(R Z5749 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2683,(R Z6710 u64 64),Z2683,Z2683⟩,Z3581⟩,⟨⟨(R u4 Z986 4),Z5191,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5867,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2834 117),(R Z6941 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4275,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),Z5409,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7306 u64 64) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z456,(R Z4551 u103 103),Z456,Z456⟩,⟨Z1394,(R Z5677 u102 102),Z1394,Z1394⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6518,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3317,(R Z7650 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4732,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1706,Z5779,Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z6789 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩,⟨⟨(R u53 Z1032 53),(R Z5250 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1947,(R Z5989 u94 94),Z1947,Z1947⟩,⟨Z2903,(R Z6991 u64 64),Z2903,Z2903⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1058 117),(R Z5259 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z1982 47),Z6002,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2909,Z7001,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z171 68),(R Z4290 u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),Z5417,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,(R Z6298 u80 80),Z2219,Z2219⟩,⟨Z3060,(R (R Z7361 u64 64) u94 94),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z472 78),(R Z4566 u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1420 u32 32),(R Z5684 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2491 112),(R Z6537 u94 94),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3351,(R (R Z7696 u64 64) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5070,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1734,Z5787,Z1734,Z1734⟩,⟨(R u53 Z2732 53),(R Z6805 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3931 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,Z5287,Z1100,Z1100⟩,⟨(R u112 Z2073 112),Z6077,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2933 121),(R Z7070 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4406,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5545 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u48 48),Z6350,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3101,(R (R Z7443 u64 64) u80 80),Z3101,Z3101⟩⟩,⟨⟨(R u4 Z560 4),(R Z4598 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R (R Z5711 u103 103) u114 114),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6577,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,Z7819,Z3469,Z3469⟩⟩,⟨⟨Z888,(R Z5129 u102 102),Z888,Z888⟩,⟨(R Z1814 u103 103),Z5815,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6883 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4174,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R Z5334 u114 114),Z1146,Z1146⟩,⟨Z2138,Z6142,Z2138,Z2138⟩,⟨(R u57 Z2949 57),Z7152,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4498 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R Z5575 u114 114),Z1322,Z1322⟩,⟨(R u112 Z2287 112),Z6406,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3181 u64 64),Z7503,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4676 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1573 15),(R (R Z5738 u103 103) u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2666,Z6654,Z2666,Z2666⟩,Z3531⟩,⟨⟨Z956,Z5162,Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5855 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z6915,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4234,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1180,Z5382,Z1180,Z1180⟩,⟨Z2177,(R Z6232 u64 64),Z2177,Z2177⟩,⟨(R u57 Z3001 57),(R (R Z7201 u64 64) u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4536 u103 103),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1379 91),(R Z5663 u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u78 Z2381 78),Z6471,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u96 Z3299 96),Z7559,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u15 Z708 15),Z4707,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5758,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2697,Z6722,Z2697,Z2697⟩,Z3587⟩,⟨⟨(R u68 Z1002 68),Z5206,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1926,Z5872,Z1926,Z1926⟩,⟨Z2859,(R Z6949 u94 94),Z2859,Z2859⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),(R Z5265 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),Z6034,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2916 57),Z7010,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4298,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1223 96),(R Z5529 u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2235,(R (R Z6309 u80 80) u94 94),Z2235,Z2235⟩,⟨(R Z3074 u64 64),(R (R Z7401 u80 80) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z482,Z4573,Z482,Z482⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5694 u102 102) u114 114),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u112 (R (R Z2502 u80 80) u111 111) 112),(R Z6545 u94 94),(R u112 (R (R Z2502 u80 80) u111 111) 112),(R u112 (R (R Z2502 u80 80) u111 111) 112)⟩,⟨Z3357,(R Z7737 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z819 1),Z5078,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5795,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u117 Z2738 117),Z6820,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4125,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u94 94),Z5291,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6098 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),Z7083,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4470 u102 102) u103 103),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1294,Z5551,Z1294,Z1294⟩,⟨Z2270,(R Z6361 u94 94),Z2270,Z2270⟩,⟨Z3105,(R (R Z7460 u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z566 4),Z4608,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1496 u94 94),(R Z5717 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2585,Z6602,Z2585,Z2585⟩,Z3488⟩,⟨⟨(R Z913 u114 114),(R Z5137 u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1822 4),(R Z5825 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),Z6895,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4185,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,(R Z5354 u102 102),Z1153,Z1153⟩,⟨Z2149,Z6162,Z2149,Z2149⟩,⟨(R u57 Z2953 57),Z7179,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4510 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1334,Z5584,Z1334,Z1334⟩,⟨(R Z2342 u111 111),Z6422,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3207 u94 94),Z7520,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4682 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5742 u103 103) u114 114),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2670,(R Z6672 u64 64),Z2670,Z2670⟩,Z3543⟩,⟨⟨Z970,Z5171,Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5859 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z6931 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4246,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1189,Z5396,Z1189,Z1189⟩,⟨Z2182,Z6242,Z2182,Z2182⟩,⟨(R u57 Z3013 57),(R Z7248 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4541 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),(R Z5668 u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6492 u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u112 Z3304 112),Z7574,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4719,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u1 Z1672 1),Z5763,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2713 u114 114),Z6736,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3594⟩,⟨⟨(R u68 Z1010 68),Z5227,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1933,Z5962,Z1933,Z1933⟩,⟨(R Z2881 u64 64),Z6965,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1081,(R Z5271 u114 114),Z1081,Z1081⟩,⟨Z2033,Z6050,Z2033,Z2033⟩,⟨(R u57 Z2922 57),Z7023,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4310,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R Z5534 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z6318 u80 80),Z2239,Z2239⟩,⟨Z3089,(R (R Z7422 u64 64) u80 80),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z529 91),Z4579,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1433 96),(R Z5698 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 (R Z2506 u80 80) 112),(R Z6553 u94 94),(R u112 (R Z2506 u80 80) 112),(R u112 (R Z2506 u80 80) 112)⟩,⟨Z3376,(R (R Z7747 u64 64) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z859,Z5086,Z859,Z859⟩,⟨Z1773,(R Z5806 u114 114),Z1773,Z1773⟩,⟨(R u117 Z2742 117),Z6833,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4135,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),Z5303,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),Z7112,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4477 u102 102),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1302,(R Z5560 u114 114),Z1302,Z1302⟩,⟨(R u112 Z2275 112),Z6374,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7478 u64 64) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4620,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R Z5722 u103 103),Z1505,Z1505⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,Z3496⟩,⟨⟨Z917,(R Z5146 u103 103),Z917,Z917⟩,⟨(R u4 Z1831 4),Z5830,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R Z6902 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4198,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R Z5369 u103 103),Z1160,Z1160⟩,⟨Z2161,(R Z6174 u80 80),Z2161,Z2161⟩,⟨(R u121 Z2973 121),(R Z7190 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4518 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R (R Z5654 u102 102) u103 103),Z1338,Z1338⟩,⟨(R Z2347 u111 111),Z6434,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3233 u64 64),(R (R Z7530 u64 64) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4688 u114 114),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u91 Z1597 91),(R Z5746 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2679,(R Z6688 u64 64),Z2679,Z2679⟩,Z3550⟩,⟨⟨(R u4 Z980 4),Z5186,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R (R Z6936 u80 80) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4270 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1203 u32 32),(R Z5406 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7295 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4546 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R (R Z5674 u102 102) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6509,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R u96 Z3308 96),(R Z7632 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u15 Z716 15),Z4727,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1694 65),(R Z5775 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2717,(R Z6763 u64 64),Z2717,Z2717⟩,Z3620⟩,⟨⟨(R u68 Z1016 68),Z5234,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z5978,Z1942,Z1942⟩,⟨Z2898,Z6976,Z2898,Z2898⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,Z5277,Z1090,Z1090⟩,⟨Z2046,(R Z6062 u94 94),Z2046,Z2046⟩,⟨(R u57 Z2929 57),(R Z7036 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4382,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R Z5539 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z6334 u80 80),Z2245,Z2245⟩,⟨Z3096,(R Z7429 u80 80),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z551 4),Z4586,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,(R Z5704 u102 102),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6565 u64 64) u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,Z7797,Z3418,Z3418⟩⟩,⟨⟨Z879,(R Z5109 u114 114),Z879,Z879⟩,⟨Z1789,Z5811,Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z6850,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4154,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,Z5312,Z1134,Z1134⟩,⟨(R u121 Z2125 121),(R Z6130 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R Z7131 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4490 u102 102) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,Z5565,Z1311,Z1311⟩,⟨(R u112 Z2280 112),Z6394,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7499,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,Z4642,Z599,Z599⟩,⟨Z1553,(R Z5728 u103 103),Z1553,Z1553⟩,⟨Z2660,Z6638,Z2660,Z2660⟩,Z3505⟩,⟨⟨(R Z942 u27 27),Z5154,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1837 4),Z5835,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2783 117),Z6908,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4218,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1176,(R Z5376 u114 114),Z1176,Z1176⟩,⟨Z2171,Z6210,Z2171,Z2171⟩,⟨(R u121 Z2979 121),(R Z7196 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z387,(R Z4524 u103 103),Z387,Z387⟩,⟨(R u91 Z1372 91),(R (R Z5659 u102 102) u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2356,(R Z6453 u94 94),Z2356,Z2356⟩,⟨(R Z3263 u111 111),Z7542,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4696,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1650 96),(R Z5750 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2684,Z6714,Z2684,Z2684⟩,Z3582⟩,⟨⟨(R u4 Z987 4),Z5192,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5868,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2836 117),(R Z6942 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4278,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1210 96),Z5411,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z2194 47),Z6274,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z3039 121),(R Z7319 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4552 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1409,(R Z5678 u102 102),Z1409,Z1409⟩,⟨(R u47 Z2418 47),Z6526,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3331,(R (R Z7651 u64 64) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5057,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1712,Z5780,Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R (R Z6792 u64 64) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩,⟨⟨(R u53 Z1038 53),(R (R Z5252 u102 102) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,(R Z5990 u94 94),Z1949,Z1949⟩,⟨Z2904,(R Z6992 u94 94),Z2904,Z2904⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1062 117),(R Z5260 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z6006,Z1984,Z1984⟩,⟨Z2910,Z7005,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z172 68),(R Z4291 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1219 96),(R (R Z5521 u102 102) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2224,(R Z6302 u80 80),Z2224,Z2224⟩,⟨Z3068,(R Z7369 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z473 78),(R Z4568 u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5685 u102 102),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u112 Z2492 112),(R Z6538 u94 94),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5072,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1736,Z5788,Z1736,Z1736⟩,⟨(R u53 Z2735 53),Z6809,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z5288,Z1101,Z1101⟩,⟨(R u112 Z2076 112),Z6078,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2934 121),(R Z7071 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4410,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1280 121),Z5547,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u48 48),Z6353,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3102,(R (R Z7444 u80 80) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z561 4),(R Z4600 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,(R Z5714 u103 103),Z1472,Z1472⟩,⟨Z2576,Z6578,Z2576,Z2576⟩,⟨Z3470,(R Z7822 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z895,(R Z5130 u102 102),Z895,Z895⟩,⟨Z1815,Z5816,Z1815,Z1815⟩,⟨(R u53 Z2754 53),Z6884,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4175,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1149,Z5339,Z1149,Z1149⟩,⟨Z2140,Z6145,Z2140,Z2140⟩,⟨(R u57 Z2950 57),(R Z7162 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4502 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R Z5576 u114 114),Z1328,Z1328⟩,⟨Z2292,(R Z6409 u94 94),Z2292,Z2292⟩,⟨Z3183,Z7506,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z634 78),(R Z4678 u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5739 u103 103) u114 114),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2667,Z6658,Z2667,Z2667⟩,Z3534⟩,⟨⟨(R u91 Z958 91),Z5168,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),(R Z5856 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),(R Z6916 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4238,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1181,Z5387,Z1181,Z1181⟩,⟨Z2178,(R Z6234 u80 80),Z2178,Z2178⟩,⟨(R u57 Z3002 57),Z7209,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4538 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1381 91),(R Z5664 u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u78 Z2384 78),Z6478,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7560 u64 64),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4714,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5759,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2699,Z6724,Z2699,Z2699⟩,Z3589⟩,⟨⟨(R u68 Z1004 68),Z5207,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R Z5895 u80 80),Z1928,Z1928⟩,⟨Z2865,Z6953,Z2865,Z2865⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),(R Z5266 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2000,Z6038,Z2000,Z2000⟩,⟨(R u57 Z2918 57),(R Z7015 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4302,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1226 96),(R Z5530 u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2236 u111 111),(R (R Z6310 u80 80) u94 94),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3075 u64 64),(R Z7407 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z485 78),Z4574,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5695 u102 102) u114 114),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z6546 u94 94),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3359,(R Z7739 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R Z5082 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5802 u114 114),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u117 Z2739 117),Z6823,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R Z5300 u114 114),Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z6100 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2938 121),Z7093,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4472 u102 102) u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1296,Z5555,Z1296,Z1296⟩,⟨Z2271,(R Z6362 u94 94),Z2271,Z2271⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7464 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4610,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1497 u94 94),(R (R Z5719 u103 103) u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2613,Z6606,Z2613,Z2613⟩,Z3489⟩,⟨⟨(R Z914 u114 114),(R Z5138 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1825 4),(R Z5826 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z6899,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4186,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1154,(R Z5355 u102 102),Z1154,Z1154⟩,⟨Z2151,(R Z6166 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7182,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4512 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1335 u94 94),Z5585,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2344 u111 111),Z6425,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3208 u94 94),(R Z7521 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4683 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5743 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2671,Z6674,Z2671,Z2671⟩,Z3546⟩,⟨⟨(R u4 Z973 4),(R Z5181 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5860 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R Z6932 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4250,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1192,(R Z5403 u114 114),Z1192,Z1192⟩,⟨Z2183,Z6250,Z2183,Z2183⟩,⟨(R u121 Z3026 121),(R (R Z7256 u64 64) u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4542 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R Z5669 u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u78 Z2393 78),(R Z6493 u94 94),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u96 Z3305 96),Z7576,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u15 Z713 15),Z4720,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1680,Z5765,Z1680,Z1680⟩,⟨(R Z2714 u114 114),Z6742,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3595⟩,⟨⟨(R u68 Z1012 68),(R Z5229 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,Z5966,Z1935,Z1935⟩,⟨(R Z2883 u64 64),Z6967,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z5273,Z1082,Z1082⟩,⟨Z2034,Z6054,Z2034,Z2034⟩,⟨(R u57 Z2926 57),(R Z7026 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4374 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5536 u103 103) u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2240 u111 111),(R Z6322 u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3092,(R Z7423 u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u91 Z535 91),Z4580,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1438 96),(R Z5699 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2507,(R Z6554 u94 94),Z2507,Z2507⟩,⟨Z3412,(R (R Z7758 u64 64) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z864,Z5087,Z864,Z864⟩,⟨Z1782,Z5807,Z1782,Z1782⟩,⟨(R u117 Z2743 117),(R Z6839 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R Z4142 u102 102),Z35,Z35⟩,⟨Z1129,Z5306,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6122,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2942 121),(R Z7117 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4479 u102 102),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1305,Z5562,Z1305,Z1305⟩,⟨Z2276,Z6377,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7482 u64 64) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4626 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,(R Z5724 u103 103),Z1507,Z1507⟩,⟨Z2649,(R Z6627 u64 64),Z2649,Z2649⟩,Z3498⟩,⟨⟨Z924,(R Z5147 u103 103),Z924,Z924⟩,⟨(R u4 Z1833 4),Z5831,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z6905,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R Z5370 u103 103),Z1161,Z1161⟩,⟨Z2162,(R Z6193 u94 94),Z2162,Z2162⟩,⟨(R u121 Z2975 121),(R Z7191 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4519 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1339 u94 94),(R (R Z5655 u102 102) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨(R Z3258 u111 111),Z7537,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4690 u114 114),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1637 96),(R Z5747 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2680,Z6694,Z2680,Z2680⟩,Z3566⟩,⟨⟨(R u4 Z982 4),Z5189,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5865,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R Z6937 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4272 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1205,(R Z5407 u114 114),Z1205,Z1205⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨(R u121 Z3036 121),(R (R Z7297 u80 80) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R Z4548 u103 103),Z436,Z436⟩,⟨(R u91 Z1392 91),(R Z5675 u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2415 47),Z6510,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7641,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u15 Z717 15),Z4728,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1698 65),(R Z5776 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2718 u114 114),(R Z6779 u80 80),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3621⟩,⟨⟨Z1023,(R (R Z5247 u102 102) u103 103),Z1023,Z1023⟩,⟨Z1945,Z5982,Z1945,Z1945⟩,⟨Z2901,Z6978,Z2901,Z2901⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,Z5282,Z1093,Z1093⟩,⟨(R Z2052 u48 48),Z6066,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2930 121),(R Z7038 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4386,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5540 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2246,(R Z6342 u80 80),Z2246,Z2246⟩,⟨Z3098,(R Z7432 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z554 4),Z4587,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1453,(R Z5706 u102 102),Z1453,Z1453⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6566 u64 64) u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,Z7810,Z3420,Z3420⟩⟩,⟨⟨Z882,Z5112,Z882,Z882⟩,⟨Z1791,Z5812,Z1791,Z1791⟩,⟨(R u117 Z2748 117),Z6863,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4158,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R Z5329 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R (R Z7136 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4492 u102 102) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z5572 u114 114),Z1313,Z1313⟩,⟨(R u112 Z2281 112),(R Z6398 u64 64),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R Z7500 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z615 15),Z4646,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1567 15),(R Z5729 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2661,Z6646,Z2661,Z2661⟩,Z3506⟩,⟨⟨(R Z943 u27 27),Z5155,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1838 4),Z5836,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),Z6910,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4220,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,Z5378,Z1177,Z1177⟩,⟨Z2173,Z6214,Z2173,Z2173⟩,⟨(R u121 Z2982 121),(R Z7197 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4530 u103 103) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R (R Z5660 u102 102) u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2365,(R Z6454 u94 94),Z2365,Z2365⟩,⟨(R u96 Z3294 96),Z7544,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4702,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5751 u103 103),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2689,(R Z6716 u80 80),Z2689,Z2689⟩,Z3583⟩,⟨⟨(R u4 Z989 4),Z5194,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1893,Z5869,Z1893,Z1893⟩,⟨(R u117 Z2843 117),(R Z6944 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4280,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1212,Z5412,Z1212,Z1212⟩,⟨(R u47 Z2196 47),Z6286,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7342 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4556,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5679 u102 102),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6530 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3337,Z7656,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z722 15),Z5059,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1724,Z5782,Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z6796 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩,⟨⟨(R u53 Z1041 53),(R Z5255 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1950,Z5994,Z1950,Z1950⟩,⟨Z2906,(R Z6995 u94 94),Z2906,Z2906⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),(R (R Z5262 u103 103) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1985 47),Z6022,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2911,(R Z7008 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z173 68),(R Z4292 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R Z5523 u102 102),Z1221,Z1221⟩,⟨Z2225,(R Z6304 u80 80),Z2225,Z2225⟩,⟨Z3072,(R Z7387 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z478 78),Z4570,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1423 91),(R Z5686 u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2494 112),(R Z6541 u94 94),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3353,(R Z7711 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z5076 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5792,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2736 53),Z6812,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5289,Z1114,Z1114⟩,⟨(R (R Z2079 u102 102) u103 103),Z6082,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2935 121),(R (R Z7072 u80 80) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4414,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1288,Z5548,Z1288,Z1288⟩,⟨(R Z2268 u48 48),Z6354,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3103,(R (R (R Z7452 u64 64) u80 80) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u4 Z563 4),Z4604,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z5715 u103 103),Z1473,Z1473⟩,⟨Z2581,Z6582,Z2581,Z2581⟩,⟨Z3471,(R Z7829 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z901,(R (R Z5132 u102 102) u114 114),Z901,Z901⟩,⟨(R Z1817 u103 103),(R Z5823 u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2755 53),(R Z6886 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3712⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨Z1151,(R (R Z5352 u102 102) u103 103),Z1151,Z1151⟩,⟨Z2145,Z6146,Z2145,Z2145⟩,⟨(R u57 Z2951 57),(R Z7173 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4504 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,Z5580,Z1329,Z1329⟩,⟨(R u47 Z2306 47),(R Z6410 u94 94),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3205,Z7510,Z3205,Z3205⟩⟩,⟨⟨(R u78 Z635 78),(R Z4679 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1581 96),(R (R Z5740 u103 103) u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,Z3538⟩,⟨⟨(R u91 Z961 91),Z5169,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),(R Z5857 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),(R Z6917 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4242,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨Z2180,(R Z6236 u80 80),Z2180,Z2180⟩,⟨(R u57 Z3010 57),(R Z7214 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4539 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),(R (R Z5666 u102 102) u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2386 112),Z6486,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 Z3302 112),(R Z7566 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u15 Z710 15),Z4717,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z5760,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨Z2709,Z6725,Z2709,Z2709⟩,Z3591⟩,⟨⟨(R u68 Z1006 68),(R Z5224 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1929,(R Z5914 u94 94),Z1929,Z1929⟩,⟨Z2878,Z6957,Z2878,Z2878⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z5267 u103 103),Z1076,Z1076⟩,⟨Z2030,(R Z6042 u80 80),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z7018,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4303,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1228 96),(R Z5531 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2237 u111 111),(R Z6314 u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3083,(R Z7409 u80 80),Z3083,Z3083⟩⟩,⟨⟨Z490,Z4575,Z490,Z490⟩,⟨(R u96 Z1431 96),(R (R Z5696 u102 102) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R Z6549 u94 94),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3373,(R (R Z7740 u64 64) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),Z5083,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5803 u114 114),Z1765,Z1765⟩,⟨(R u117 Z2740 117),Z6827,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R Z5301 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),(R Z6110 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2939 121),(R Z7094 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4474 u102 102),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1299,Z5556,Z1299,Z1299⟩,⟨(R u112 Z2273 112),Z6370,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7467 u64 64) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4614,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1498 u94 94),(R Z5720 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,Z3491⟩,⟨⟨(R Z915 u114 114),(R (R Z5142 u103 103) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1827 4),(R Z5827 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z6900 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4187,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,(R Z5362 u102 102),Z1155,Z1155⟩,⟨Z2154,(R Z6168 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2955 57),Z7186,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4514 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u94 94),Z5586,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2345 u111 111),Z6426,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3209 u94 94),(R Z7522 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4684 u114 114),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1588 96),(R Z5744 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2677,Z6682,Z2677,Z2677⟩,Z3547⟩,⟨⟨(R u4 Z976 4),(R Z5182 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5861 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R Z6934 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4258,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1195,(R Z5404 u114 114),Z1195,Z1195⟩,⟨Z2184,(R Z6253 u94 94),Z2184,Z2184⟩,⟨(R u121 Z3027 121),(R Z7264 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4543 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R Z5670 u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2412 47),(R Z6494 u94 94),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7586,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4722,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u65 Z1689 65),Z5767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u114 114),(R Z6749 u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3596⟩,⟨⟨(R u68 Z1013 68),Z5231,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5970 u80 80),Z1937,Z1937⟩,⟨Z2892,(R Z6970 u64 64),Z2892,Z2892⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,Z5274,Z1087,Z1087⟩,⟨Z2040,Z6058,Z2040,Z2040⟩,⟨(R u57 Z2927 57),(R Z7030 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4378 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R Z5537 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u111 111),(R Z6326 u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3094,(R Z7425 u80 80),Z3094,Z3094⟩⟩,⟨⟨(R Z541 u79 79),Z4582,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1439 96),(R Z5701 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6561 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7764 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z875,(R Z5104 u103 103),Z875,Z875⟩,⟨Z1787,Z5808,Z1787,Z1787⟩,⟨(R u117 Z2744 117),(R (R Z6847 u64 64) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4146 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1130,Z5309,Z1130,Z1130⟩,⟨(R u121 Z2121 121),Z6126,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z7122,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4480 u102 102),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1308,Z5563,Z1308,Z1308⟩,⟨Z2278,Z6378,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7485 u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4634,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5726 u103 103) u114 114),Z1509,Z1509⟩,⟨Z2658,Z6630,Z2658,Z2658⟩,Z3500⟩,⟨⟨(R Z938 u27 27),(R Z5151 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),Z5832,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z6906,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4210 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R Z5371 u103 103),Z1163,Z1163⟩,⟨Z2164,Z6202,Z2164,Z2164⟩,⟨(R u121 Z2976 121),(R (R Z7192 u80 80) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4520 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1340 u94 94),(R (R (R Z5657 u102 102) u103 103) u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2353,(R Z6446 u64 64),Z2353,Z2353⟩,⟨Z3259,(R Z7538 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z4692 u114 114),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u96 Z1639 96),(R Z5748 u103 103),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2681,(R Z6698 u64 64),Z2681,Z2681⟩,Z3568⟩,⟨⟨(R u4 Z984 4),Z5190,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5866,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2833 117),(R Z6940 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4274,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),Z5408,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2188,Z6262,Z2188,Z2188⟩,⟨(R u121 Z3037 121),(R Z7298 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R Z4550 u103 103),Z440,Z440⟩,⟨(R u91 Z1393 91),(R Z5676 u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6514,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7643 u94 94),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4730,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u65 Z1700 65),(R Z5778 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R Z6787 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩,⟨⟨(R u53 Z1027 53),(R Z5249 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1946,Z5986,Z1946,Z1946⟩,⟨Z2902,(R Z6981 u64 64),Z2902,Z2902⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z5284,Z1098,Z1098⟩,⟨(R Z2055 u48 48),Z6070,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2931 121),(R Z7052 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z225,(R Z4398 u114 114),Z225,Z225⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5541 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2256,(R (R Z6346 u64 64) u80 80),Z2256,Z2256⟩,⟨Z3099,(R (R Z7433 u64 64) u80 80),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z555 4),Z4588,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R Z5707 u102 102),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6568 u64 64) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R Z7814 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z885,Z5114,Z885,Z885⟩,⟨Z1805,Z5813,Z1805,Z1805⟩,⟨(R u117 Z2750 117),(R Z6873 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4166 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z5330,Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7146,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4494 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z5573 u114 114),Z1316,Z1316⟩,⟨Z2282,(R Z6400 u64 64),Z2282,Z2282⟩,⟨(R Z3179 u64 64),Z7501,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4648,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1568,(R Z5730 u103 103),Z1568,Z1568⟩,⟨Z2663,(R Z6650 u64 64),Z2663,Z2663⟩,Z3527⟩,⟨⟨(R u91 Z952 91),Z5156,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),Z5837,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6912,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4222,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1178,Z5379,Z1178,Z1178⟩,⟨Z2174,Z6218,Z2174,Z2174⟩,⟨(R Z2998 u114 114),(R Z7198 u80 80),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4534 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R (R Z5661 u102 102) u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2375 112),Z6462,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u96 Z3297 96),(R Z7545 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u15 Z706 15),Z4705,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5752 u103 103),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2690,Z6717,Z2690,Z2690⟩,Z3585⟩,⟨⟨(R u4 Z990 4),Z5200,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z5870,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),(R (R Z6945 u64 64) u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4282,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),Z5414,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,(R Z6290 u64 64),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7352 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z464,Z4558,Z464,Z464⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5681 u102 102) u114 114),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6532 u64 64),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3339,(R Z7659 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5063,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1726,Z5783,Z1726,Z1726⟩,⟨(R u53 Z2726 53),Z6797,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3639⟩,⟨⟨(R u117 Z1053 117),(R Z5257 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1978,Z5998,Z1978,Z1978⟩,⟨Z2907,(R Z6999 u94 94),Z2907,Z2907⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24940 ok24940)
