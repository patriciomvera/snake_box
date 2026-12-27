import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s37930 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408183) (lf 1022421580829409328) (lf 548869)) (node (lf 88255274414891845003001860) (lf 1144016568994218042) (lf 6789194535126662774806) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 131948912263214) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 1144046255204073550) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1006739467) (lf 3391835) (lf 1022439174492110918) (lf 1006739467)) (node (lf 26941055131661) (lf 117656066375685) (lf 8560081971703559094304) (lf 26941055131661)) (node (lf 1035937878814244998) (lf 9150548929844295155764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177957) (lf 139646433460314) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 9060712453) (lf 6789077437138304417806) (lf 10134659219)) (node (lf 12282388627) (lf 963864884029014060) (lf 8191201142220318539824) (lf 12282388627)) (node (lf 117661905731730) (lf 1035927978175676470) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389566565) (lf 1130507969604599822) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094669) (lf 98965106835508) (lf 7305793436785970806798) (lf 10403094669)) (node (lf 101717107974297) (lf 8855464070661142249516) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364418639) (lf 136347495546956) (lf 69825364418639) (lf 69825364418639)) (node (lf 1024113) (lf 1022424877887946778) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1022424879901212728) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 8322121733) (lf 8560181045397803286550) (lf 88858040197222780681601030)) (node (lf 516153) (lf 819754093328646196) (lf 516153) (lf 516153)) (node (lf 136904835915945) (lf 139646433181780) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 7231763265011608305676) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 139646433181701) (lf 7305766425083811184672) (lf 130304007577741)) (node (lf 14027399367) (lf 1035926878664048692) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 1117024657305698416) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 94566926204972) (lf 7231817309306648477710) (lf 12147925139)) (node (lf 101716973740197) (lf 9150395803058917769260) (lf 8560172056890246201400) (lf 101716973740197)) (node (lf 48934106488855) (lf 1144016568389828666) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1022413882368851988) (lf 8523800631) (lf 8523800631))) (node (node (lf 846764701211852940) (lf 98964972994612) (lf 6789122476433113088020) (lf 846764701211852940)) (node (lf 94902964506261946789871642) (lf 963869282075574318) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 122060287901856) (lf 117656066375756) (lf 122060287901856) (lf 122060287901856)) (node (lf 3293449) (lf 1022420480244023328) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3440973) (lf 1022425979681292348) (lf 319495)) (node (lf 7046766631) (lf 136348368306254) (lf 8191093043734633545754) (lf 7046766631)) (node (lf 97322144410151951708749891) (lf 8855274923874838855732) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 892971) (lf 1035945568885227606) (lf 892971) (lf 892971))) (node (node (lf 79174434898054) (lf 3482023) (lf 8191075021639542636556) (lf 79174434898054)) (node (lf 91277957943850287122137102) (lf 1117019159478976517) (lf 8560289137286418513952) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 100061598548022) (lf 59928551661581) (lf 59928551661581)) (node (lf 1085498367919587504) (lf 1022413881831981068) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797335) (lf 1144008872412823596) (lf 8191075022739054264334) (lf 2214797335)) (node (lf 31339772796951) (lf 9371783753541599313964) (lf 8560181067388035842110) (lf 31339772796951)) (node (lf 999917878962176150) (lf 963872580879171642) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136904835801273) (lf 1130488178931875862) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375858203) (lf 1080963975053443126) (lf 7969840197942238478356) (lf 6375858203)) (node (lf 1548349) (lf 102260219002926) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 1144040757645852748) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440927) (lf 1022413883442593828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1187975) (lf 3424597) (lf 1130517868430622782) (lf 1187975)) (node (lf 15637881001) (lf 8322187269) (lf 8560289133987883630618) (lf 15637881001)) (node (lf 109964384813188) (lf 98962086936628) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958059) (lf 9372062999808240975958) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 3441021) (lf 8560262104693537964044) (lf 10805715087)) (node (lf 131953275011216) (lf 1144046255673950320) (lf 8560172045895129923620) (lf 131953275011216)) (node (lf 44535523155985) (lf 1144014369366638646) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056437) (lf 1130485979371716622) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 131950321729582) (lf 7674638246268285353998) (lf 14563942553)) (node (lf 100617327796375) (lf 1035922479140995116) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 8855473085556978401338) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 1022435872735952918) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 102263641817146) (lf 8559982887014198624278) (lf 2886000675)) (node (lf 1564735) (lf 131948912164910) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 1117010363385823310) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440941) (lf 1130506871703568422) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 1130512369932877872) (lf 548883)) (node (lf 125905692598437) (lf 6040420357) (lf 8191147084731138834454) (lf 125905692598437)) (node (lf 8523341871) (lf 1117018059967332398) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 117653784674388) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812062219) (lf 3539291) (lf 1022439175163199568) (lf 1812062219)) (node (lf 26941055082509) (lf 125353251864666) (lf 7305739403486046912544) (lf 26941055082509)) (node (lf 1646665) (lf 1035926877187555380) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 9150666049822886068324) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 94567060062252) (lf 7305586271203111387150) (lf 10403111059)) (node (lf 31339638579221) (lf 1116987273641312300) (lf 8560172052492199690288) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 9372026953419035902006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 1130512367651176462) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269901) (lf 963869285229969460) (lf 7969885230639977381902) (lf 1269901)) (node (lf 136901614280873) (lf 9371981911925203976236) (lf 136901614280873) (lf 136901614280873)) (node (lf 17114587351) (lf 6040485964) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 1130525562596212762) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1022435875017654328) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 139647037456460) (lf 8560289131788860375062) (lf 88859811120685952352403462)) (node (lf 4094107681) (lf 819754094268170292) (lf 4094107681) (lf 4094107681)) (node (lf 136904835899593) (lf 1144039658134208596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270329483268) (lf 3211625) (lf 7231790286609372577804) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 1080989262411497479) (lf 8560145022098342395936) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 7584161841) (lf 138001326563388) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838921751) (lf 1035922481221517356) (lf 8191048001141289992206) (lf 5838921751)) (node (lf 103916265447573) (lf 819749696221659180) (lf 8191327247407931654200) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 1035930175722340410) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113039213253971785714155574) (lf 1022420479438716948) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 6375612443) (lf 1144013270325116980) (lf 7674566191972782178324) (lf 6375612443)) (node (lf 94905178115550791936065562) (lf 1080962874132037678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811075) (lf 131948912263244) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 1022424878290599968) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3408207) (lf 1130517868296405052) (lf 1368199)) (node (lf 3825606697) (lf 9060712526) (lf 7674638252865355120666) (lf 3825606697)) (node (lf 13624729795) (lf 98961281613876) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 1144031961552732246) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3473779) (lf 7231862344203410636812) (lf 1187857)) (node (lf 62125695688749) (lf 126452159528967) (lf 8560036937906308562980) (lf 62125695688749)) (node (lf 52232238784583) (lf 1116992771199696950) (lf 52232238784583) (lf 52232238784583)) (node (lf 1085497268139327664) (lf 1130507969470382092) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825410069) (lf 102263641554990) (lf 7231862345302922264590) (lf 3825410069)) (node (lf 34638307581975) (lf 94564040409132) (lf 7674737355146901635140) (lf 34638307581975)) (node (lf 1777753) (lf 963872583160873018) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 1130494776001740822) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6375858191) (lf 100063880069125) (lf 7674701299961603538964) (lf 6375858191)) (node (lf 33539064504365) (lf 1116994970222805038) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 136347764326476) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359011) (lf 1130506871569350692) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1187973) (lf 3408215) (lf 1130525565012131902) (lf 1187973)) (node (lf 3959791659) (lf 139646433132549) (lf 7231862355198526914592) (lf 3959791659)) (node (lf 1630279) (lf 98964368638004) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 1117018059967332442) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3359103) (lf 6051198666989325418510) (lf 11879456909)) (node (lf 3691421747) (lf 136348368339064) (lf 7010591501604692099110) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 963870384137617462) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 1130491476929937422) (lf 2056419) (lf 2056419))) (node (node (lf 6107127827) (lf 8321875973) (lf 7010591488410552565774) (lf 6107127827)) (node (lf 828762948696850582) (lf 1144008871808499756) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765696389844703002698) (lf 9150666026733141884986) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204511707358) (lf 1044959918186889238) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 11476967587) (lf 1035930177937129530) (lf 6936696430122569564182) (lf 11476967587)) (node (lf 8523341883) (lf 6040485934) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 131948912263246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 1022425978204897318) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 999895880944042032) (lf 1335429)) (node (lf 8412526037914533249156) (lf 125351037075463) (lf 7305739397988488773654) (lf 8412526037914533249156)) (node (lf 139650796044470) (lf 126452159529006) (lf 139650796044470) (lf 139650796044470)) (node (lf 108807751488355205487591464) (lf 1117010363385823316) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3391845) (lf 1130525566756962392) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 131950321729626) (lf 7010609512704666730528) (lf 90673421184014633310388236)) (node (lf 7047028807) (lf 1144013269855060020) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 9372063007504822370404) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 837764097751072812) (lf 8559964868217642598414) (lf 14161240211)) (node (lf 33538930286613) (lf 6862999537914772619308) (lf 8191291214212866113584) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 102259816497210) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 1130522263255973902) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319061) (lf 98962086723591) (lf 8560226076996030562318) (lf 1319061)) (node (lf 1116994424628740248) (lf 1116987273910353964) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826977) (lf 136347495596108) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 1022408385615937568) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3342661) (lf 1044959920468590648) (lf 303109)) (node (lf 1035920284480454790) (lf 9060433998) (lf 7010483408616565243930) (lf 1035920284480454790)) (node (lf 499745) (lf 819754096549871668) (lf 499745) (lf 499745)) (node (lf 9150666052579048063144) (lf 1144040757645852756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 774698310208405636) (lf 3342697) (lf 8191029985643268849676) (lf 774698310208405636)) (node (lf 34637904994343) (lf 125352647884805) (lf 8560172043696106668064) (lf 34637904994343)) (node (lf 15638143177) (lf 837769591886659638) (lf 15638143177) (lf 15638143177)) (node (lf 132507192074449) (lf 1130481581190922252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 1116987274514333740) (lf 6493974567954688507918) (lf 118209782145171)) (node (lf 134702591025301) (lf 9371765739143089799212) (lf 8191210156016643063868) (lf 134702591025301)) (node (lf 119311441748119) (lf 1144016568389845050) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032793) (lf 882786899080019988) (lf 8121032793) (lf 8121032793))) (node (node (lf 4228128783) (lf 100064618446902) (lf 7674584206371291693076) (lf 4228128783)) (node (lf 105016045559963) (lf 100060658843694) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 1035953265466703948) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 1022431475360464928) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3539279) (lf 999902478013808700) (lf 204817)) (node (lf 11879653543) (lf 117656804573268) (lf 8560136011600552755226) (lf 11879653543)) (node (lf 55530505150531) (lf 1026919677798481972) (lf 55530505150531) (lf 55530505150531)) (node (lf 109412288176133264657432618) (lf 1026938371106963542) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3309943) (lf 8560081960708442816524) (lf 5435957263)) (node (lf 62125695672361) (lf 1144040758250029158) (lf 7305703376888051138596) (lf 62125695672361)) (node (lf 52232104501263) (lf 1080963973643878454) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 1130512367516958732) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 9060335662) (lf 6936723447322287325198) (lf 5973155865)) (node (lf 93696104730989123407757334) (lf 94563637772332) (lf 8191291225207982391364) (lf 93696104730989123407757334)) (node (lf 12691760790363645214744) (lf 1080966172667232314) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 1022420479572934678) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613441822734) (lf 1144014369836744758) (lf 6493947550754970746902) (lf 10551960982613441822734)) (node (lf 8389107765) (lf 5637767214) (lf 8389107765) (lf 8389107765)) (node (lf 134705543946405) (lf 6040485966) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227941) (lf 1022435873675477028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3539287) (lf 1022431477776384068) (lf 1253521)) (node (lf 3959775243) (lf 117653784674309) (lf 7010510433512864399392) (lf 3959775243)) (node (lf 56630687948871) (lf 1026919677798547508) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 1117019159478976602) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 3473791) (lf 7231790287708884205582) (lf 14027202705)) (node (lf 3691405347) (lf 1144050653854679160) (lf 8191201136722760400934) (lf 3691405347)) (node (lf 1728595) (lf 1116992771199811638) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 792711606386950158) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 139646432821255) (lf 7674692289463813898254) (lf 50031738707979)) (node (lf 3825655861) (lf 963864886579478572) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825607806998102042) (lf 9372062984415078187066) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555359906676926) (lf 1022408385213284378) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351717) (lf 1080966174210916410) (lf 7674566193072293806102) (lf 1351717)) (node (lf 516143) (lf 8322187310) (lf 516143) (lf 516143)) (node (lf 131407277777063) (lf 1035953265466703950) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522863) (lf 1022435873809694758) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1022420481854636088) (lf 1335431)) (node (lf 30239321546787) (lf 131948912148485) (lf 8191210135125922136086) (lf 30239321546787)) (node (lf 4228358201) (lf 1144046255204073518) (lf 4228358201) (lf 4228358201)) (node (lf 136905372803303) (lf 126450683035732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3539301) (lf 5682236762817187397644) (lf 13624369291)) (node (lf 103915728511141) (lf 136348502523994) (lf 7969840204539308245024) (lf 103915728511141)) (node (lf 5973352521) (lf 1026919679409291316) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 9372026979807314968678) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801155093) (lf 94563637493765) (lf 6493947546356924235790) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 7896017206044386557996) (lf 7674692312553558081592) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 1026922976333365306) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 1022405086275698708) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684796045) (lf 1035926879402246196) (lf 6789077440436839301140) (lf 12684796045)) (node (lf 1531963) (lf 837768490630152238) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 1026938369496236108) (lf 1777873) (lf 1777873)) (node (lf 3178761) (lf 828750299010629664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3260743) (lf 882808887701962812) (lf 1351813)) (node (lf 1384489) (lf 126452897726542) (lf 7969714100451206758426) (lf 1384489)) (node (lf 401441) (lf 837768492375031860) (lf 401441) (lf 401441)) (node (lf 9150666052578913616040) (lf 136347764326484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863536651) (lf 3506539) (lf 6936696424625011425292) (lf 43433863536651)) (node (lf 61027123585063) (lf 1144039658738401380) (lf 8560181050895361425440) (lf 61027123585063)) (node (lf 6107537483) (lf 9371783759039157452854) (lf 6107537483) (lf 6107537483)) (node (lf 132507057856689) (lf 1022405085738827788) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870386017198214) (lf 94567060701228) (lf 7231844330904412749838) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 8412553061706957799468) (lf 8191327249606954909756) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1080966172667183162) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643491687329514818043960) (lf 1022439171136667668) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228079639) (lf 100061598367749) (lf 7969822183543728963604) (lf 4228079639)) (node (lf 9224227824150620029082) (lf 100063880069166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971941) (lf 1144039658134208588) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326229) (lf 1022439171941974048) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3260753) (lf 1044959920737026108) (lf 598041)) (node (lf 12416524453) (lf 125353386082388) (lf 8191246166121964421146) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 98964368621620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 9150666042126304673878) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3219847) (lf 7231970430594467725324) (lf 3288604689)) (node (lf 132503030833297) (lf 131950321827952) (lf 7231970443788607258660) (lf 132503030833297)) (node (lf 100949364644899552838074382) (lf 100061598613558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 1044959917515800588) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 9060433966) (lf 6936768483318561112078) (lf 14563877015)) (node (lf 105015777091751) (lf 1116987273641574444) (lf 8560262142076933308496) (lf 105015777091751)) (node (lf 16711885015) (lf 8486529196882861523002) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 1022425977131155478) (lf 2056379) (lf 2056379))) (node (node (lf 1319065) (lf 102263507550266) (lf 7231817313704694988822) (lf 1319065)) (node (lf 12685107381) (lf 131948912148526) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 139646433132622) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211559) (lf 1130500274633703462) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646745) (lf 3277145) (lf 1022431477910601798) (lf 1646745)) (node (lf 12550758563) (lf 1035945571099918422) (lf 6936768493214165762080) (lf 12550758563)) (node (lf 98531217821735768226848774) (lf 1144013269855010868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 131949717749850) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 3277185) (lf 5682272792713718054926) (lf 1812111379)) (node (lf 12148170915) (lf 139647037456508) (lf 8191246172719034187814) (lf 12148170915)) (node (lf 6107586627) (lf 8855464076158700388406) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 846754801915494414) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797013) (lf 837768495797583924) (lf 7231979438893234110478) (lf 10805797013)) (node (lf 3825639449) (lf 1116987273641672748) (lf 3825639449) (lf 3825639449)) (node (lf 6376087639) (lf 6040436812) (lf 6376087639) (lf 6376087639)) (node (lf 1040505) (lf 846761398985261082) (lf 1040505) (lf 1040505))) (node (node (lf 55528894308389) (lf 102263642095674) (lf 6936723451720333836310) (lf 55528894308389)) (node (lf 4228341815) (lf 1117010363385823278) (lf 4228341815) (lf 4228341815)) (node (lf 1071984270166999206) (lf 1080990361923141710) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473717) (lf 1130504673351368752) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 1130507971886301232) (lf 155655)) (node (lf 99517413499043) (lf 9060335692) (lf 6936768487716607623190) (lf 99517413499043)) (node (lf 4228309039) (lf 136347495645230) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755045) (lf 136347764326478) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812045835) (lf 3440987) (lf 1130525565549002822) (lf 1812045835)) (node (lf 24741897609229) (lf 117656670666838) (lf 6936804522011184791584) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 963869284625989684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 9150621013826612281444) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 8926494727) (lf 6936651389728249266190) (lf 10403094675)) (node (lf 12550824099) (lf 94564040163372) (lf 7231979457584931782704) (lf 12550824099)) (node (lf 48933972369429) (lf 9371981917422762115126) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 1022424877082640398) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684845205) (lf 98961684070405) (lf 7674728318260832927758) (lf 12684845205)) (node (lf 136901614297269) (lf 1026915281362780204) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054863) (lf 8322138188) (lf 6376054863) (lf 6376054863)) (node (lf 991345) (lf 1022431474957811738) (lf 991345) (lf 991345)))) (node (node (node (lf 1335443) (lf 3359043) (lf 1022425979412856888) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8926494796) (lf 8191291199919214952470) (lf 88859811084653856798556166)) (node (lf 516145) (lf 819754093462863924) (lf 516145) (lf 516145)) (node (lf 136905372803301) (lf 1080989262411497556) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797105876965343236) (lf 3506535) (lf 7305550241306580729868) (lf 9887797105876965343236)) (node (lf 103915460010125) (lf 139647037456474) (lf 7674701306558673305632) (lf 103915460010125)) (node (lf 14564270279) (lf 9371981916323250487348) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 9372063014101892137072) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 94567060422700) (lf 7305604285601620901902) (lf 12147957909)) (node (lf 101716973740181) (lf 810742499248603180) (lf 7969885253729721565240) (lf 101716973740181)) (node (lf 65427317907527) (lf 102260219166778) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798679) (lf 1130500273425743892) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 98964368424967) (lf 6936696429023057936404) (lf 2214813719)) (node (lf 94905178124558541550665770) (lf 98962086723630) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859683) (lf 1144031961552699468) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 1130506871300915232) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3457357) (lf 1130512370738184252) (lf 581639)) (node (lf 3288670245) (lf 136348502523982) (lf 6789194537325686030362) (lf 3288670245)) (node (lf 13356277955) (lf 9150422829054728552500) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 1080981565830021206) (lf 909411) (lf 909411))) (node (node (lf 79174434898054) (lf 3359091) (lf 8560009903114404757516) (lf 79174434898054)) (node (lf 91277957943849737030778894) (lf 1117019160351539302) (lf 6494001601647080685604) (lf 91277957943849737030778894)) (node (lf 12249124497688531386436) (lf 1026920777310109750) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 1022418279878557708) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410071) (lf 98964972404782) (lf 8560009904213916385294) (lf 3825410071)) (node (lf 34638441930791) (lf 94563235102764) (lf 8191291221909447508030) (lf 34638441930791)) (node (lf 972895731106496662) (lf 8486466146488078221370) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905574121688) (lf 1022405086409916438) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 4228046863) (lf 1080963973643681799) (lf 8191201126827155750932) (lf 4228046863)) (node (lf 4094124085) (lf 102260621656110) (lf 4094124085) (lf 4094124085)) (node (lf 107598382910851810972958756) (lf 1117024657037197388) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473695) (lf 1022418281489170468) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1253511) (lf 3473749) (lf 1022435875420307518) (lf 1253511)) (node (lf 1400875) (lf 8926494804) (lf 6789140497428692369440) (lf 1400875)) (node (lf 1026930679425286276) (lf 1035926877187457076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 1144031961553010774) (lf 1859787) (lf 1859787))) (node (node (lf 11879456911) (lf 3473789) (lf 5534689832924518449166) (lf 11879456911)) (node (lf 131953274978448) (lf 1144046255204073479) (lf 8560262117887677497380) (lf 131953274978448)) (node (lf 62127843418129) (lf 963870381855916086) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007267) (lf 1022401787338113038) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 131950455947310) (lf 8191147080333092323342) (lf 14564139161)) (node (lf 105015642742935) (lf 1080958476085788716) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 9150620990736868098106) (lf 16711884953) (lf 16711884953)) (node (lf 8523604031) (lf 999881587292880918) (lf 8523604031) (lf 8523604031))) (node (node (lf 3422871587) (lf 1026922978548154426) (lf 6125039690877872898070) (lf 3422871587)) (node (lf 4228341815) (lf 136347495546926) (lf 4228341815) (lf 4228341815)) (node (lf 65427989127239) (lf 117656066375758) (lf 65427989127239) (lf 65427989127239)) (node (lf 3457325) (lf 1022421580158320678) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 1022431476434206768) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 9060433996) (lf 8560081966206000955414) (lf 125906229502117)) (node (lf 140200551866551) (lf 125352647884846) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642341) (lf 1026938369496236116) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3318163) (lf 1130525566220091472) (lf 9597722763)) (node (lf 33538393350157) (lf 125353386082394) (lf 7674674284960909033504) (lf 33538393350157)) (node (lf 4899528773) (lf 1080962874132348980) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 1080989263216902244) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 810742499852582956) (lf 7674521152677973508110) (lf 12013723795)) (node (lf 33538661834773) (lf 94566321864748) (lf 7674737344151785357360) (lf 33538661834773)) (node (lf 12544182333624451366932) (lf 1116992771468492854) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852433461) (lf 1022431474152505358) (lf 7852433461) (lf 7852433461))) (node (node (lf 1548443) (lf 963869285364187188) (lf 8191246159524894654478) (lf 1548443)) (node (lf 136901614280857) (lf 9150666019036560490540) (lf 136901614280857) (lf 136901614280857)) (node (lf 17047478486) (lf 125351037141068) (lf 17047478486) (lf 17047478486)) (node (lf 3227907) (lf 1044959918455324698) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1022439173552586808) (lf 1089541)) (node (lf 127005875314855) (lf 9060384846) (lf 6493974574551758274586) (lf 127005875314855)) (node (lf 499769) (lf 8412535051706494795828) (lf 499769) (lf 499769)) (node (lf 136905372803273) (lf 1080990361923141716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731940491) (lf 3228009) (lf 8559955859918876213260) (lf 9731940491)) (node (lf 8707709976289488486540) (lf 1080989263955099748) (lf 7305793446681575456800) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 1116991671956865076) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 124807858315334) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 1035922481355735084) (lf 8559982882616152113166) (lf 84023517546404981246148614)) (node (lf 134702859493557) (lf 8412535047308448284716) (lf 8560289150480558047288) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 1080966172667134010) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2039929) (lf 1022421578950361108) (lf 2039929) (lf 2039929))) (node (node (lf 2214780943) (lf 1144013269854748679) (lf 7969714097152671875092) (lf 2214780943)) (node (lf 94905178124557991190806554) (lf 1116991671687872558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811043) (lf 136347495645260) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 1130511269347491872) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3440975) (lf 972880880249536572) (lf 1630343)) (node (lf 7046832169) (lf 139646433083397) (lf 8191147086930162090010) (lf 7046832169)) (node (lf 14161600707) (lf 98961684267060) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 8486529212276024311894) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3506547) (lf 8560027917512914272268) (lf 1140973581)) (node (lf 3288719401) (lf 126452897906790) (lf 6789194542823244169252) (lf 3288719401)) (node (lf 44535523106831) (lf 100063880249398) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 1022424876948422668) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 8926101550) (lf 7674584203072756809742) (lf 5972893717)) (node (lf 93694038668630720082395158) (lf 1080958476085723180) (lf 8191246189211708604484) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 9371909862027747311674) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904768684216) (lf 1022413882503069718) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10551960982613844508694) (lf 100064484622390) (lf 8191210134026410508308) (lf 10551960982613844508694)) (node (lf 68723570860085) (lf 102262903357486) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 1144050653250650188) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457315) (lf 1130507971080994852) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1253509) (lf 3424599) (lf 1044959920871243838) (lf 1253509)) (node (lf 3959808043) (lf 139646903238740) (lf 7305649331493499338784) (lf 3959808043)) (node (lf 56630151028807) (lf 1144013269854961716) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941613) (lf 125352647884890) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3383707) (lf 6789068429939049660430) (lf 14026940557)) (node (lf 3959857203) (lf 136347764326407) (lf 7231952430489609371686) (lf 3959857203)) (node (lf 16174948553) (lf 1026920777310224438) (lf 16174948553) (lf 16174948553)) (node (lf 2056403) (lf 1022407284896333838) (lf 2056403) (lf 2056403))) (node (node (lf 6107127819) (lf 8926494766) (lf 7231952417295469838350) (lf 6107127819)) (node (lf 855785096552431766) (lf 963864884297777196) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765696389844703002650) (lf 1080966173472718906) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204511707326) (lf 1022405086678351898) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12013838499) (lf 1080966172666970117) (lf 7010483406417541988374) (lf 12013838499)) (node (lf 4228309039) (lf 125351037141038) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798886) (lf 136347495645262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 1130512369261789222) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1130525564072607792) (lf 1597573)) (node (lf 8412526040113556504708) (lf 125353386082380) (lf 8191183113528157863958) (lf 8412526040113556504708)) (node (lf 17047216314) (lf 1144040757645852718) (lf 17047216314) (lf 17047216314)) (node (lf 108807751488355205353373736) (lf 117656066375764) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403045515) (lf 3424613) (lf 1044959922616074328) (lf 10403045515)) (node (lf 97318390292645) (lf 131950455947354) (lf 7231970441589584003104) (lf 97318390292645)) (node (lf 5436416069) (lf 8486529193584326639668) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 1144039658134405220) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 94563100622853) (lf 5903651735997144842254) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 810742496027377708) (lf 8191327243009885143088) (lf 31339638464533)) (node (lf 12544308436063486509076) (lf 102260219150394) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136355885383860) (lf 1022439170734014478) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12684894349) (lf 98965106933812) (lf 8191327224318187470862) (lf 12684894349)) (node (lf 9150418326558640242840) (lf 9372062976718496792620) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967054545) (lf 8322187340) (lf 14967054545) (lf 14967054545)) (node (lf 3514795) (lf 1130494776672829472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3162439) (lf 855787289937690684) (lf 565253)) (node (lf 8486322021408760414342) (lf 125353251864654) (lf 7231844337501482516506) (lf 8486322021408760414342)) (node (lf 3825606689) (lf 9371765743541136310324) (lf 3825606689) (lf 3825606689)) (node (lf 8855486620552901755048) (lf 1117024657037197396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3359083) (lf 8559982881516640485388) (lf 1171471)) (node (lf 26941189316623) (lf 125353252061284) (lf 7674737335355692335136) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 837769592289312822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192074417) (lf 1022398488668962828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 819738705199775878) (lf 94566321848325) (lf 6789122473134578204686) (lf 819738705199775878)) (node (lf 6936804533563976614036) (lf 837764093791649836) (lf 8191237177614407335996) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 963872580610719802) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032761) (lf 1022425976996937748) (lf 8121032761) (lf 8121032761))) (node (node (lf 6375612431) (lf 100064618463286) (lf 8560027921910960783380) (lf 6375612431)) (node (lf 105015911276699) (lf 100061598367790) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 1080989262411497548) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 1130517866417356832) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3178833) (lf 1022439173821022268) (lf 335889)) (node (lf 12416524455) (lf 6040485893) (lf 7969849208440028119066) (lf 12416524455)) (node (lf 55531042021443) (lf 1035926877187440692) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958125) (lf 8855473100950141190230) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3375481) (lf 8191183108030599725068) (lf 2214731789)) (node (lf 7583703085) (lf 1117024657037197317) (lf 8560081973902582349860) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 1116992771199713334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 1022431474018287628) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 8926167086) (lf 7305658328797149446158) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 963864884029276204) (lf 8560226106682844512324) (lf 93696104730988573316399126)) (node (lf 12691900403601495359512) (lf 1116994970223067194) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 1130506870629826582) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1144014369970962486) (lf 6789095455934860443670) (lf 1318945)) (node (lf 8389107757) (lf 117653516156974) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041039229124) (lf 131948912214094) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 1022439172210409508) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384593) (lf 3178841) (lf 1022435875822960708) (lf 1384593)) (node (lf 11611234467) (lf 117656804606038) (lf 7674593220167616217120) (lf 11611234467)) (node (lf 98530627489893313900199942) (lf 1080962874132299828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 126452159529050) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 7674512145478718750734) (lf 7674638256168252850316)) (node (lf 3691405331) (lf 139646433460229) (lf 8560136018197622521894) (lf 3691405331)) (node (lf 5839167571) (lf 100063880364086) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1022413881966198798) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 139647037456430) (lf 7969840194643703595022) (lf 12550627475)) (node (lf 66524279136309) (lf 9371909854331165917228) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1144016568390221882) (lf 1826911) (lf 1826911)) (node (lf 8523849841) (lf 1022413882771505178) (lf 8523849841) (lf 8523849841))) (node (node (lf 55528894275619) (lf 1116994971095728186) (lf 7969714098252183502870) (lf 55528894275619)) (node (lf 8523341871) (lf 139646433132590) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 1117018059967332430) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 1130525563401519142) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1130506872911527992) (lf 1597575)) (node (lf 56628540153895) (lf 131950321729612) (lf 8191237156723686408214) (lf 56628540153895)) (node (lf 4228358177) (lf 136347764326446) (lf 4228358177) (lf 4228358177)) (node (lf 132506789404873) (lf 131948912263252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 5903597691702104670220) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8322236421) (lf 8191201133424225517600) (lf 97318390243469)) (node (lf 7047094345) (lf 9371972909123995729972) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 1117019159747559526) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 94566926155820) (lf 6789095451536813932558) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 810742496966901804) (lf 8191201146618365050936) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 1080966172667117626) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 1130491477332590612) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220749) (lf 1080962875541815348) (lf 8191029990041315360788) (lf 1220749)) (node (lf 34638710399003) (lf 98961147199534) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777825) (lf 1035945568885194828) (lf 1777825) (lf 1777825)) (node (lf 3211529) (lf 1022418281220735008) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3293511) (lf 1022424880169648188) (lf 1613957)) (node (lf 2751782949) (lf 131948912164869) (lf 8191075029336124031002) (lf 2751782949)) (node (lf 11806195463340117327904) (lf 837768492777685044) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 909421) (lf 1144050653250650196) (lf 909421) (lf 909421))) (node (node (lf 5301985295) (lf 3539307) (lf 7231844329804901122060) (lf 5301985295)) (node (lf 91276186993368266130636814) (lf 1080990361923141637) (lf 8191291205416773091360) (lf 91276186993368266130636814)) (node (lf 6107553867) (lf 100060793241654) (lf 6107553867) (lf 6107553867)) (node (lf 132507057660081) (lf 1022407284762116108) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 1144008871808172037) (lf 7305631307199385174030) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 8855274919476792344620) (lf 8560289152679581302844) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1116994970223018042) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 1044959918052671508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375563287) (lf 100064618561590) (lf 8191183112428646236180) (lf 6375563287)) (node (lf 9224227824150619963546) (lf 1144014369366392878) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 1080990361923141708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 1130525562998865952) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3342673) (lf 1130531062436134972) (lf 598057)) (node (lf 15637749925) (lf 126452897726548) (lf 8560181047596826542106) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 1144013269854945332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 1080981566635507798) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3375485) (lf 8191201122429109239820) (lf 5436088337)) (node (lf 97318323159184) (lf 131949717749767) (lf 7674692301558441803812) (lf 97318323159184)) (node (lf 1712209) (lf 1080963973643927606) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1022398488803180558) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 125353251864622) (lf 7010555459613533536270) (lf 12416393365)) (node (lf 105015777091735) (lf 94566322126892) (lf 8560289163674697580624) (lf 105015777091735)) (node (lf 14564384921) (lf 8855464078357723643962) (lf 14564384921) (lf 14564384921)) (node (lf 8389566525) (lf 1130512368188047382) (lf 8389566525) (lf 8389566525))) (node (node (lf 1319057) (lf 963872583899070522) (lf 7305604289999667413014) (lf 1319057)) (node (lf 12685107373) (lf 8322121774) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 117653784674382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 1022418281623388198) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646761) (lf 3293529) (lf 1130517868967493702) (lf 1646761)) (node (lf 12550758539) (lf 1080981567239487574) (lf 7010555469509138186272) (lf 12550758539)) (node (lf 98531217821735768159698950) (lf 963869282344288308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501005) (lf 1144046255204073562) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570207763) (lf 9060319237) (lf 5903633721598635327502) (lf 5570207763)) (node (lf 12148170899) (lf 810742494416715820) (lf 6936804530807277813808) (lf 12148170899)) (node (lf 6107586579) (lf 1026920778920919094) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 1022420479036063758) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797005) (lf 98961147199493) (lf 7305766415188206534670) (lf 10805797005)) (node (lf 8120639541) (lf 94566322225196) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451407) (lf 125351037091916) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040497) (lf 1022420479841370138) (lf 1040497) (lf 1040497))) (node (node (lf 55528894341157) (lf 1144016568389681157) (lf 7305658333195195957270) (lf 55528894341157)) (node (lf 69823216705591) (lf 117656066375726) (lf 69823216705591) (lf 69823216705591)) (node (lf 1044962122311188646) (lf 126452159529038) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506485) (lf 846773493613166640) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155659) (lf 3473719) (lf 1022424879364341808) (lf 155659)) (node (lf 125905692565667) (lf 5637767173) (lf 7010555464011580047382) (lf 125905692565667)) (node (lf 69823216672815) (lf 8322236462) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498697) (lf 1144050653250650190) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2885787659) (lf 3473755) (lf 1044959921408114758) (lf 2885787659)) (node (lf 33538124898317) (lf 117656804884566) (lf 7010591498306157215776) (lf 33538124898317)) (node (lf 1035945575462789254) (lf 9371909858729212428340) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676909) (lf 1035953266943115364) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 139647037456389) (lf 7010438366023221690382) (lf 12013707411)) (node (lf 12550824083) (lf 1026915279751725100) (lf 8191210149419573297200) (lf 12550824083)) (node (lf 46734814781461) (lf 9150666024534118629430) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 1130511268139532302) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269909) (lf 98964972666932) (lf 8191237152325639897102) (lf 1269909)) (node (lf 136901614297257) (lf 9371972904725949218860) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523604055) (lf 139646433083468) (lf 8523604055) (lf 8523604055)) (node (lf 1729451534465302640) (lf 1130517866014703642) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 1597587) (lf 3457347) (lf 1130512370469748792) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9060712524) (lf 8560226081394077073430) (lf 88859811120682653817520134)) (node (lf 516129) (lf 819754093865517108) (lf 516129) (lf 516129)) (node (lf 132506789388489) (lf 1117018059967332436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 3539303) (lf 7674485122781442850828) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1035953265466703877) (lf 7969849211738563002400) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 9150666023434607001652) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913489) (lf 1144046255204171888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 1026915281966759980) (lf 7674539167076483022862) (lf 810731505810817156)) (node (lf 99517816152213) (lf 9371756731943835041836) (lf 8191246182614638837816) (lf 99517816152213)) (node (lf 52232641372183) (lf 102260621819962) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 1022418280415428628) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 98965107212340) (lf 7010483405318030360596) (lf 2214813711)) (node (lf 94905178124558541550665754) (lf 1026919677798285358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 125351037190220) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1022421579755667488) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3490125) (lf 936852083230507068) (lf 1171591)) (node (lf 3825541157) (lf 8322138117) (lf 6936768489915630878746) (lf 3825541157)) (node (lf 13624713411) (lf 837768495059386420) (lf 13624713411) (lf 13624713411)) (node (lf 1007727) (lf 1117010363385856086) (lf 1007727) (lf 1007727))) (node (node (lf 9664848006) (lf 3391859) (lf 6125057699778824273932) (lf 9664848006)) (node (lf 1450033) (lf 126452159528965) (lf 6789149506826970382372) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 1035927976699068470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1085498367919390896) (lf 846753702403866636) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893719) (lf 100064618266670) (lf 6493992582353198022670) (lf 5972893719)) (node (lf 31339772698647) (lf 94563637755948) (lf 8191327250706466537534) (lf 31339772698647)) (node (lf 999917878962077846) (lf 8855401027962940342330) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905574121656) (lf 1130491477466808342) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 6375530511) (lf 1080963975187660854) (lf 8560136008302017871892) (lf 6375530511)) (node (lf 4094124077) (lf 1026922976333217838) (lf 4094124077) (lf 4094124077)) (node (lf 107598678058756990325784612) (lf 131949717749836) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490079) (lf 846766896543399972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384583) (lf 3490133) (lf 1130522266477199422) (lf 1384583)) (node (lf 3154485291) (lf 8322187271) (lf 6936714450018637217824) (lf 3154485291)) (node (lf 125357547602052) (lf 1080962874132250676) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859755) (lf 1035953265466703962) (lf 1859755) (lf 1859755))) (node (node (lf 14026940559) (lf 3506557) (lf 5682263785514463297550) (lf 14026940559)) (node (lf 1080961228892078224) (lf 1144046255808168048) (lf 7010555472807673069606) (lf 1080961228892078224)) (node (lf 12396576851988690042896) (lf 8855401025763917086774) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 1130488178395004942) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 136348368306222) (lf 8560081961807954444302) (lf 7969822190145161576596)) (node (lf 855785096552530086) (lf 1116987273641623596) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1117012018962432152) (lf 1035930177198932026) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 115457101795695841518534718) (lf 1022439171270885398) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 87650737709102135901454371) (lf 1026922978682372154) (lf 6493974572352735019030) (lf 87650737709102135901454371)) (node (lf 4228341807) (lf 8322138158) (lf 4228341807) (lf 4228341807)) (node (lf 65427989127207) (lf 1144031961552699470) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522861) (lf 1130507971215212582) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1022435874480783408) (lf 1138821)) (node (lf 6641602578041397330052) (lf 125351037075461) (lf 6936804516513626652694) (lf 6641602578041397330052)) (node (lf 12819316918) (lf 1144039658134208558) (lf 12819316918) (lf 12819316918)) (node (lf 108807456308923179341512744) (lf 1035945568885194836) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403029131) (lf 3514795) (lf 1044959922079203408) (lf 10403029131)) (node (lf 33538124849165) (lf 126452897726554) (lf 7969822190140798730272) (lf 33538124849165)) (node (lf 5436416071) (lf 1116991671688183860) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 9372026978707803340900) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 810742499986800684) (lf 7969669057857863204878) (lf 14161207443)) (node (lf 29140480991253) (lf 1144008871808188460) (lf 8191246178216592326704) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 9372062982216054931510) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712114405) (lf 1130517865209397262) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805747853) (lf 98962086723589) (lf 8560181040999756775438) (lf 10805747853)) (node (lf 833265998702641304) (lf 1080958476891324460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827033) (lf 126450682986572) (lf 1827033) (lf 1827033)) (node (lf 3260675) (lf 1022407286104293408) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3227973) (lf 1130525564609478712) (lf 106501)) (node (lf 127005875298467) (lf 117656804573262) (lf 6789122479731647971354) (lf 127005875298467)) (node (lf 4094042145) (lf 8486322028001467220020) (lf 4094042145) (lf 4094042145)) (node (lf 136905372803241) (lf 1117019159478976596) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11610988683) (lf 3260777) (lf 5903633720499123699724) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 1117018060839911524) (lf 7674728328156437577760) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 9372062981116543303732) (lf 14564335817) (lf 14564335817)) (node (lf 7583965233) (lf 127558583541864) (lf 7583965233) (lf 7583965233))) (node (node (lf 118207768879251) (lf 1080958477495304236) (lf 6051252710184853962766) (lf 118207768879251)) (node (lf 101716973625493) (lf 8855256905078282829868) (lf 7231979464182001549372) (lf 101716973625493)) (node (lf 122610110882003) (lf 1116994970222968890) (lf 122610110882003) (lf 122610110882003)) (node (lf 66528440295513) (lf 1130507970007253012) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 4228128791) (lf 1144013270459334708) (lf 8191075026037589147668) (lf 4228128791)) (node (lf 105016045559987) (lf 98964368425006) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 8322236492) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 1022425977802244128) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3457359) (lf 1022435875286089788) (lf 204807)) (node (lf 7046897705) (lf 139647037456462) (lf 8560081968405024210970) (lf 7046897705)) (node (lf 14161633475) (lf 963869282075770932) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 8855464093750886432854) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3539315) (lf 7674638245168773726220) (lf 2214731791)) (node (lf 3288719377) (lf 1144040757645852677) (lf 6936768495413189017636) (lf 3288719377)) (node (lf 61029271347279) (lf 1144014369366573110) (lf 61029271347279) (lf 61029271347279)) (node (lf 958563) (lf 882782501033508876) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 9060319278) (lf 8191093037137563779086) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 94566322110508) (lf 8560181070686570725444) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1026922976333479994) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 1130500273559961622) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613844508686) (lf 100063880069127) (lf 8560172037099036901396) (lf 10551960982613844508686)) (node (lf 68723570860077) (lf 1144016568389681198) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 139646433460300) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 1022424878559035428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3473751) (lf 1022425980218163268) (lf 1384581)) (node (lf 3154468875) (lf 139646433132551) (lf 7674584212968361459744) (lf 3154468875)) (node (lf 56630687899719) (lf 963869282075836468) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 1144039658134208602) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 3408255) (lf 6936642382528994508814) (lf 11879587985)) (node (lf 3557187619) (lf 136348502556792) (lf 8560118003799113007142) (lf 3557187619)) (node (lf 16174948497) (lf 1035927976699183158) (lf 16174948497) (lf 16174948497)) (node (lf 2056371) (lf 1022408384407977998) (lf 2056371) (lf 2056371))) (node (node (lf 6107389979) (lf 9060712494) (lf 8191183109130111352846) (lf 6107389979)) (node (lf 855784546461073558) (lf 8412679162496524402732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844702937114) (lf 9372026955618059157562) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204511576254) (lf 1130491477735243802) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 11476983971) (lf 1080966174076698682) (lf 7231844335302459260950) (lf 11476983971)) (node (lf 516151) (lf 131948912214062) (lf 516151) (lf 516151)) (node (lf 108202919607636519910162470) (lf 8322236494) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3457327) (lf 1022431475763118118) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1044959919931719728) (lf 1138823)) (node (lf 8412526040113757855876) (lf 126450682920965) (lf 7674692293861860409366) (lf 8412526040113757855876)) (node (lf 17047216310) (lf 1117024657037197358) (lf 17047216310) (lf 17047216310)) (node (lf 132506789404901) (lf 1144031961552699476) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3457381) (lf 1044959923018727518) (lf 11476787339)) (node (lf 103915728511147) (lf 136347495645189) (lf 7305757417884556427296) (lf 103915728511147)) (node (lf 5973286981) (lf 8855464075059188760628) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 9150666050922397696102) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 94566926090284) (lf 6051225688587089690638) (lf 1220629)) (node (lf 33538661720085) (lf 810742496161595436) (lf 8560289146082511536176) (lf 33538661720085)) (node (lf 1761367) (lf 963872580610654266) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 1130525561790906382) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319053) (lf 1026919680013271092) (lf 8560289127390813863950) (lf 1319053)) (node (lf 1116994424628641944) (lf 1144008871808827436) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14967054497) (lf 139646433132620) (lf 14967054497) (lf 14967054497)) (node (lf 3547567) (lf 1022413883174158368) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3211591) (lf 1022421581634715708) (lf 1155205)) (node (lf 1035927981128999046) (lf 125353386082382) (lf 7305631313796454940698) (lf 1035927981128999046)) (node (lf 466993) (lf 837768491838160948) (lf 466993) (lf 466993)) (node (lf 9150634525732254580904) (lf 131949717749844) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301739535) (lf 3391851) (lf 6051252709085342334988) (lf 5301739535)) (node (lf 25841409253391) (lf 125353386279012) (lf 7969885240535582031904) (lf 25841409253391)) (node (lf 1663051) (lf 8486340043499488362550) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 1022399588180606988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 94566926483500) (lf 6936696425724523053070) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 837764094328520748) (lf 8191246184813662093372) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 102260621869114) (lf 122610110881943) (lf 122610110881943)) (node (lf 8120901689) (lf 1022431474555158548) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375858209) (lf 100064484294710) (lf 8191147083631627206676) (lf 6375858209)) (node (lf 105015911211163) (lf 1080963973643681838) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1117018059967332428) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1022435873407041568) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3211601) (lf 1130525564877914172) (lf 598033)) (node (lf 15637749927) (lf 9060434004) (lf 8191210137324945391642) (lf 15637749927)) (node (lf 55531042054213) (lf 1080962874132234292) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 9150621006130030886998) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3449251) (lf 8560117989505461846028) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 1117024657037197319) (lf 7674674287159932289060) (lf 91882494582086001678942224)) (node (lf 100949364644900102929465358) (lf 100063880265782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 1022435872064864268) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 117656804573230) (lf 7674593210272011567118) (lf 10805780631)) (node (lf 105015777091763) (lf 1026915279751987244) (lf 8560262135479863541828) (lf 105015777091763)) (node (lf 12691900403601361141784) (lf 102262903619642) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1007675) (lf 1130507970141470742) (lf 1007675) (lf 1007675))) (node (node (lf 270361) (lf 102263507484730) (lf 6936669408524805292054) (lf 270361)) (node (lf 68723570810925) (lf 6040420398) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229092) (lf 136347495596110) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 1044959919126413348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646737) (lf 3211609) (lf 1022439174357893188) (lf 1646737)) (node (lf 12550774955) (lf 1026938371710943318) (lf 8191102054232423186464) (lf 12550774955)) (node (lf 98531217785703672605851654) (lf 1116991671688134708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 1144040757645852762) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3539327) (lf 8191020979543525720078) (lf 1204243)) (node (lf 12282405043) (lf 139646903238780) (lf 7231979452087373643814) (lf 12282405043)) (node (lf 6107603027) (lf 1144014369366687798) (lf 6107603027) (lf 6107603027)) (node (lf 1126034062429536434) (lf 1022418280012775438) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12550627467) (lf 819754097153851444) (lf 8191201123528620867598) (lf 12550627467)) (node (lf 8120639543) (lf 1026915279752085548) (lf 8120639543) (lf 8120639543)) (node (lf 52232909938767) (lf 5637783628) (lf 52232909938767) (lf 52232909938767)) (node (lf 1040509) (lf 828747000475746330) (lf 1040509) (lf 1040509))) (node (node (lf 29140078370853) (lf 102262903357445) (lf 8191075027137100775446) (lf 29140078370853)) (node (lf 1040447) (lf 117653784674350) (lf 1040447) (lf 1040447)) (node (lf 131407143297191) (lf 125352647884878) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 1044959919260631078) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1022421581366280248) (lf 1204363)) (node (lf 56628003266595) (lf 131948912148487) (lf 7674737329858134196246) (lf 56628003266595)) (node (lf 516157) (lf 1144050653250650158) (lf 516157) (lf 516157)) (node (lf 132506789404841) (lf 136347495645268) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3408231) (lf 6051171644292049518604) (lf 1155085)) (node (lf 130304007577765) (lf 8926494810) (lf 8560136014899087638560) (lf 130304007577765)) (node (lf 7047159881) (lf 8855473082258443518004) (lf 7047159881) (lf 7047159881)) (node (lf 16175194343) (lf 9372063008604333998182) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981044251920580612) (lf 94567060373548) (lf 6936669404126758780942) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 8412526040109193527340) (lf 8191210153817619808312) (lf 93091568025196665124454420)) (node (lf 65427317923927) (lf 1116994970222952506) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800679) (lf 1022407285298987028) (lf 8523800679) (lf 8523800679))) (node (node (lf 1548437) (lf 1116991672560844852) (lf 8191048004439824875540) (lf 1548437)) (node (lf 34638576050203) (lf 98961281417262) (lf 34638576050203) (lf 34638576050203)) (node (lf 1712289) (lf 1080981565829988428) (lf 1712289) (lf 1712289)) (node (lf 3227913) (lf 1130504672277626912) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3342663) (lf 882808889312575548) (lf 122887)) (node (lf 3288670247) (lf 131950321729614) (lf 8560009910810986151962) (lf 3288670247)) (node (lf 1597507) (lf 8412553066105004310580) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 139646433460308) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 7305631306099873546252) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1080990363332509798) (lf 8560226086891635212320) (lf 91277957943850287122169894)) (node (lf 13624688778) (lf 100061195894838) (lf 13624688778) (lf 13624688778)) (node (lf 132506789224625) (lf 738667312957390860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 7674566188674247294990) (lf 1253401)) (node (lf 9002857885867424645268) (lf 9150422824656682041388) (lf 8191237178713918963774) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 102262903570490) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238713) (lf 1044916485665652756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228079631) (lf 1035927978913873974) (lf 7231970434992514236436) (lf 4228079631)) (node (lf 9224218816401005428890) (lf 102259682132014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930162274341) (lf 1117019159478976588) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211543) (lf 1044959918857977888) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 1022424880303865918) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 131948912214021) (lf 8191291202118238208026) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 98961684283444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056431) (lf 9372026971011221946454) (lf 2056431) (lf 2056431))) (node (node (lf 5436219409) (lf 3391869) (lf 8191210129628363997196) (lf 5436219409)) (node (lf 131953275011240) (lf 131950456045680) (lf 8191201135623248773156) (lf 131953275011240)) (node (lf 44535523156041) (lf 1116992771199762486) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 675618016075104270) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 125353386082350) (lf 7231916388498450808846) (lf 14563877013)) (node (lf 101717107859607) (lf 963864884029325356) (lf 8560289168072744091736) (lf 101717107859607)) (node (lf 136903762043081) (lf 1026922977944174650) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389500989) (lf 1022431474689376278) (lf 8389500989) (lf 8389500989))) (node (node (lf 2617548835) (lf 102260621656069) (lf 7674539171474529533974) (lf 2617548835)) (node (lf 12685058221) (lf 139646433067054) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1026938369496236110) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 846767996055027750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7379454317793767374980) (lf 3342681) (lf 1022435875957178438) (lf 7379454317793767374980)) (node (lf 837764100167843978) (lf 1080981567373705302) (lf 7674638256163890004000) (lf 837764100167843978)) (node (lf 127008023060679) (lf 8486466143189543338036) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 136347764326490) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 9060384773) (lf 6124994650483552600078) (lf 1812127763)) (node (lf 12550856883) (lf 94563100639276) (lf 7010591507102250238000) (lf 12550856883)) (node (lf 14430134467) (lf 9371972910223507357750) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 1130506870092955662) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684894363) (lf 98964972601396) (lf 7969849201842958352398) (lf 12684894363)) (node (lf 94300641405253634983526424) (lf 1144008871808548908) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376087631) (lf 126450682937420) (lf 6376087631) (lf 6376087631)) (node (lf 8389599345) (lf 1022421579353014298) (lf 8389599345) (lf 8389599345))) (node (node (lf 88253503491431971867082756) (lf 1144016568860000314) (lf 7969741119849947774998) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 125351037190190) (lf 4228341807) (lf 4228341807)) (node (lf 1071983720075411622) (lf 1117024657037197390) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522869) (lf 1022420481317765168) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286739) (lf 3506487) (lf 1130511270421233712) (lf 286739)) (node (lf 125906229436579) (lf 117656804573260) (lf 7674638250666331865110) (lf 125906229436579)) (node (lf 8523341879) (lf 139646433181742) (lf 8523341879) (lf 8523341879)) (node (lf 57731273498665) (lf 139646433460302) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5033271307) (lf 3490139) (lf 1022435876628267088) (lf 5033271307)) (node (lf 33538393350181) (lf 1144031962157006934) (lf 7231952427191074488352) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 1026919677798596660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 9371981942711529554020) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 94566925844524) (lf 7231799294908138962958) (lf 14161191059)) (node (lf 1482805) (lf 1080958476085477420) (lf 8191237171017337569328) (lf 1482805)) (node (lf 48933972254741) (lf 1080963974449463350) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 1022425976594284558) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684845197) (lf 98965106884660) (lf 7674737325460087685134) (lf 12684845197)) (node (lf 136901614297241) (lf 1035922480617537580) (lf 136901614297241) (lf 136901614297241)) (node (lf 8523604047) (lf 117653516222540) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 1022435873004388378) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3490115) (lf 1130517868027969592) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 139646903238732) (lf 8191327228716233981974) (lf 88859811120685952419553286)) (node (lf 4094107697) (lf 7896026217641687826484) (lf 4094107697) (lf 4094107697)) (node (lf 132506789388457) (lf 125352647884884) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 8190993956846249820172) (lf 9887797121270128132100)) (node (lf 8707709976289488486564) (lf 1035953267681312868) (lf 8191210140623480274976) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 1080962874937835572) (lf 14027399365) (lf 14027399365)) (node (lf 7584161873) (lf 1144050653250683000) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 7969687072256372719630) (lf 1237015)) (node (lf 103916265447589) (lf 819749695819005996) (lf 8560181064089500958776) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 1026922976333381690) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 846758100450377748) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128795) (lf 1144013269854748677) (lf 7231844334202947633172) (lf 4228128795)) (node (lf 94905178124558541550600218) (lf 1035926877187244078) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 126450683035724) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1130507970812559392) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3359055) (lf 1022431477239513148) (lf 1237127)) (node (lf 7046766629) (lf 8926494798) (lf 7010555466210603302938) (lf 7046766629)) (node (lf 14161584323) (lf 9371783757939645825076) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 117656066408534) (lf 909387) (lf 909387))) (node (node (lf 9597698182) (lf 3424627) (lf 6936714439023520940044) (lf 9597698182)) (node (lf 3288719405) (lf 126452763689062) (lf 7010510435711887654948) (lf 3288719405)) (node (lf 12249124496039062568972) (lf 1080963973643862070) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367650955440) (lf 1022420478901846028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797333) (lf 102263507337262) (lf 6789140487533087719438) (lf 2214797333)) (node (lf 30239992635415) (lf 963864884029259820) (lf 8560289153779092930622) (lf 30239992635415)) (node (lf 999917328870719638) (lf 9150548933142830039098) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905573990584) (lf 1022408384944848918) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375858199) (lf 1116992772072472630) (lf 7305766418486741418004) (lf 6375858199)) (node (lf 8389107771) (lf 1080966172666970158) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076771388835266596) (lf 1144046255204073548) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 1022420480512458788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646727) (lf 3359063) (lf 1022439173955239998) (lf 1646727)) (node (lf 3020251171) (lf 9060712532) (lf 7010501426313609642016) (lf 3020251171)) (node (lf 125357748953220) (lf 1116991671688085556) (lf 125357748953220) (lf 125357748953220)) (node (lf 2056363) (lf 1080989262411497562) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 3539325) (lf 5903624714399380570126) (lf 10805715085)) (node (lf 1466419) (lf 136347764326405) (lf 8560081975002093977638) (lf 1466419)) (node (lf 12396716465226540187664) (lf 9150548930943806783542) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007219) (lf 1022405085873045518) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 136348502523950) (lf 6936804512115580141582) (lf 1269787)) (node (lf 855785096552530070) (lf 94566322176044) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232909905947) (lf 9371981919621785370682) (lf 52232909905947) (lf 52232909905947)) (node (lf 140203773386943) (lf 1130525562327777302) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 1035930177802911802) (lf 6789122477532624715798) (lf 11208532131)) (node (lf 516155) (lf 117653516222510) (lf 516155) (lf 516155)) (node (lf 57731273252903) (lf 125351037190222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359023) (lf 1022424878693253158) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1130522265537675312) (lf 1204357)) (node (lf 8412490009117514285188) (lf 125353251864652) (lf 7010591492808599076886) (lf 8412490009117514285188)) (node (lf 139650796044470) (lf 1080990361923141678) (lf 139650796044470) (lf 139650796044470)) (node (lf 108807751456828358694338600) (lf 1080981565829988436) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3375461) (lf 1022439175700070488) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 131948912263173) (lf 8191183119025716002848) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 98964368736308) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 1117018060235931748) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 837764097616855084) (lf 8191029986742780477454) (lf 12013756563)) (node (lf 33538930286629) (lf 6715425585324827770924) (lf 8560181059691454447664) (lf 33538930286629)) (node (lf 102762974708232082422267924) (lf 1144014369366966326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114357) (lf 1022435872199081998) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684894357) (lf 98964972716084) (lf 8191291195521168441358) (lf 12684894357)) (node (lf 1116994424628740264) (lf 9372026947921477763116) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1827025) (lf 131948912214092) (lf 1827025) (lf 1827025)) (node (lf 3293443) (lf 1130493677161185312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3293509) (lf 1044936275599843384) (lf 172037)) (node (lf 819747502366670982) (lf 6040436741) (lf 6936696432321592819738) (lf 819747502366670982)) (node (lf 499761) (lf 9150404814656219037748) (lf 499761) (lf 499761)) (node (lf 9150666052579048063176) (lf 126452159529044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11611021453) (lf 3309929) (lf 6936651388628737638412) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 1117018060974129252) (lf 8191237162221244547104) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 1144013269855338548) (lf 15638077641) (lf 15638077641)) (node (lf 111225344864161882050265136) (lf 1022395190134030348) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118209782161559) (lf 1080958476085460999) (lf 6125039686479826386958) (lf 118209782161559)) (node (lf 134702591025317) (lf 819749698503360556) (lf 7674701321951836094524) (lf 134702591025317)) (node (lf 119311441748167) (lf 102262903521338) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131065) (lf 1022424877485293588) (lf 8121131065) (lf 8121131065))) (node (node (lf 6375612439) (lf 100064484229174) (lf 8560009907512451268628) (lf 6375612439)) (node (lf 105016045559979) (lf 1144013269854748718) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892579) (lf 139646433181772) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 1130512368859136032) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204805) (lf 3490127) (lf 1130522266342981692) (lf 204805)) (node (lf 11342766245) (lf 117653516222471) (lf 8191183115727181119514) (lf 11342766245)) (node (lf 1613893) (lf 98962086920244) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 9150611998930776129622) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3252619) (lf 8191147079233580695564) (lf 3288473615)) (node (lf 7583703087) (lf 1144040758115811430) (lf 7231916400593078714404) (lf 7583703087)) (node (lf 52232238784527) (lf 100061598564406) (lf 52232238784527) (lf 52232238784527)) (node (lf 958547) (lf 1022425976460066828) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 8926117934) (lf 6789149494732342476814) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1144008871808434220) (lf 7969930296323065118788) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 1035930175722438714) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 846759199962005526) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613844475918) (lf 100064618840118) (lf 5903651740395191353366) (lf 10551960982613844475918)) (node (lf 4094074925) (lf 5235114030) (lf 4094074925) (lf 4094074925)) (node (lf 128108474179749) (lf 117653516222542) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 1022431475628900388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3490135) (lf 1130512371275055172) (lf 1646725)) (node (lf 3959775267) (lf 139647037456468) (lf 8191093047033168429088) (lf 3959775267)) (node (lf 47834057990211) (lf 98962086985780) (lf 47834057990211) (lf 47834057990211)) (node (lf 8389533805) (lf 1080990361923141722) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 3441023) (lf 7010429358823966933006) (lf 14027071633)) (node (lf 3959873587) (lf 1144050653720461432) (lf 7010609516003201613862) (lf 3959873587)) (node (lf 131955422724240) (lf 1080963973643976758) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 1130494775464869902) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 139646903238702) (lf 7010609502809062080526) (lf 50031738707987)) (node (lf 1515577) (lf 8855401020266358947884) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1116994970491748410) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555359906676926) (lf 1022407285701640218) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8338730055520019054755) (lf 1080966172666970119) (lf 7305631311597431685142) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 136347495596078) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 139646433181774) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506479) (lf 1130517866820010022) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 846777891659677752) (lf 1204359)) (node (lf 1368103) (lf 126452897726540) (lf 8191201127926667378710) (lf 1368103)) (node (lf 139650796044470) (lf 131949717749806) (lf 139650796044470) (lf 139650796044470)) (node (lf 136904835916005) (lf 125351037190228) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3506533) (lf 5534662810227242549260) (lf 13624270987)) (node (lf 97318390292621) (lf 136348368306266) (lf 7674692299359418548256) (lf 97318390292621)) (node (lf 7047028805) (lf 9150611980239078457396) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 1080990362728530022) (lf 8523735119) (lf 8523735119))) (node (node (lf 46732801122323) (lf 94563100622855) (lf 6125012664882062114830) (lf 46732801122323)) (node (lf 64324987297813) (lf 810742496564248620) (lf 7305757431078695960632) (lf 64324987297813)) (node (lf 52232775721043) (lf 102260621803578) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147495) (lf 1044959917650018318) (lf 8121147495) (lf 8121147495))) (node (node (lf 1548449) (lf 1035926879268028468) (lf 5903633724897170210836) (lf 1548449)) (node (lf 1116994424494424216) (lf 819754091852234798) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14966988961) (lf 117653784674380) (lf 14966988961) (lf 14966988961)) (node (lf 3383707) (lf 1130500274231050272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3227975) (lf 1130507972691607612) (lf 1220741)) (node (lf 1035927981061849222) (lf 126450682937349) (lf 7674566195271317061658) (lf 1035927981061849222)) (node (lf 466977) (lf 837768491972378676) (lf 466977) (lf 466977)) (node (lf 9150666052579047833768) (lf 1144046255204073556) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301723147) (lf 3457387) (lf 6493974566855176880140) (lf 5301723147)) (node (lf 34637770711055) (lf 1144039658604183652) (lf 8191246169420499304480) (lf 34637770711055)) (node (lf 5302231115) (lf 837769594571014198) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856721) (lf 1022401787203895308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026202252887867526) (lf 94566321848327) (lf 7010483402019495477262) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 837764094731173932) (lf 8191291220809935880252) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1035930175722389562) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 1022435872601735188) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127759) (lf 963870384875814966) (lf 7674674278363839266836) (lf 1812127759)) (node (lf 9224227824150620029098) (lf 1116992771199516718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930430971973) (lf 125352647884876) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293461) (lf 1130522264463933472) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3244369) (lf 1044938474623098940) (lf 335897)) (node (lf 11879653541) (lf 125351037140997) (lf 8560172040397571784730) (lf 11879653541)) (node (lf 55531042086981) (lf 1116991671688069172) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056429) (lf 1035945570361720918) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 3187075) (lf 7010609501709550452748) (lf 5435957261)) (node (lf 132503030833321) (lf 131949717749765) (lf 8560118002699601379364) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 963870381587464246) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974899) (lf 1022439170599796748) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 8926216238) (lf 8191102044336818536462) (lf 12416393367)) (node (lf 101717107957911) (lf 1080958476085739564) (lf 7969930297422576746566) (lf 101717107957911)) (node (lf 14564384969) (lf 1144016568389943354) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 1022424877619511318) (lf 2089211) (lf 2089211))) (node (node (lf 270353) (lf 102263507501114) (lf 7010456384819777716246) (lf 270353)) (node (lf 103916399665325) (lf 126450682921006) (lf 103916399665325) (lf 103916399665325)) (node (lf 8707908163813707907236) (lf 8322187342) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 1022413883576811558) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384601) (lf 3227993) (lf 1044959921273897028) (lf 1384601)) (node (lf 11611234443) (lf 1026938371845161046) (lf 6789194540624220913696) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 98964368687156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 1117024657037197402) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 3244417) (lf 8559955861018387841038) (lf 1543675923)) (node (lf 12550840499) (lf 139646433460231) (lf 8191210143922015158310) (lf 12550840499)) (node (lf 6107619411) (lf 8486529194683838267446) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1130504671069667342) (lf 2007157) (lf 2007157))) (node (node (lf 102264984453258) (lf 837768495663366196) (lf 8560136005003482988558) (lf 102264984453258)) (node (lf 3825639465) (lf 1080958476085837868) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451415) (lf 117653516173388) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523817073) (lf 1022418280818081818) (lf 8523817073) (lf 8523817073))) (node (node (lf 55528357437477) (lf 102263507877946) (lf 8191093041535610290198) (lf 55528357437477)) (node (lf 34638576148527) (lf 1080981565829988398) (lf 34638576148527) (lf 34638576148527)) (node (lf 1071984270166999238) (lf 1144039658134208590) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3424565) (lf 1022418282294476848) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1130507972423172152) (lf 1335435)) (node (lf 56628540203047) (lf 136347495530501) (lf 8191246163922941165590) (lf 56628540203047)) (node (lf 4228325425) (lf 139646433460270) (lf 4228325425) (lf 4228325425)) (node (lf 136904835915977) (lf 8322236500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217707533) (lf 3424615) (lf 6936615359831718608908) (lf 42334217707533)) (node (lf 103915728511117) (lf 9060712538) (lf 7231979448788838760480) (lf 103915728511117)) (node (lf 13490512069) (lf 9150620987438333214772) (lf 13490512069) (lf 13490512069)) (node (lf 17114734831) (lf 1144040757646032998) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182981059645284720644) (lf 963864887317676076) (lf 7010456380421731205134) (lf 10182981059645284720644)) (node (lf 103916265447603) (lf 8855247897879028072492) (lf 8191237175415384080440) (lf 103916265447603)) (node (lf 52232775720983) (lf 102262903504954) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 1022408384810631188) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548429) (lf 98964368424965) (lf 6051252713483388846100) (lf 1548429)) (node (lf 32439015923739) (lf 98961684070446) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564335777) (lf 1117010363385823308) (lf 14564335777) (lf 14564335777)) (node (lf 3260681) (lf 846764697520144416) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3375437) (lf 891816086956720188) (lf 188423)) (node (lf 3825541159) (lf 131950455947342) (lf 6789140494130157486106) (lf 3825541159)) (node (lf 4765294659) (lf 8486340042399976734772) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 1026938369496268886) (lf 893003) (lf 893003))) (node (node (lf 79174434898054) (lf 3441009) (lf 7674566187574735667212) (lf 79174434898054)) (node (lf 91277957943850287122169870) (lf 1080990363466727526) (lf 8191327234213792120864) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 963870381587398710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587536) (lf 1022408384273760268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910037) (lf 1144008871808172039) (lf 7969714093854136991758) (lf 1677910037)) (node (lf 1499191) (lf 837764097012875308) (lf 8191246185913173721150) (lf 1499191)) (node (lf 999917878962176198) (lf 1144016568389894202) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905641107641) (lf 1022401787874983958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375563279) (lf 1080963973643681797) (lf 7674692292762348781588) (lf 6375563279)) (node (lf 9224227823600260169882) (lf 102259816349742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 126452159529036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 1022408385884373028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1106053) (lf 3391829) (lf 1130511271360757822) (lf 1106053)) (node (lf 15637815465) (lf 136347495596037) (lf 8560226083593100328986) (lf 15637815465)) (node (lf 125907571876035) (lf 963869282075787316) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958091) (lf 1117010363654537302) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 3416479) (lf 8560226075896518934540) (lf 9731956877)) (node (lf 1080961228892078224) (lf 1144046255204073477) (lf 8191210142822503530532) (lf 1080961228892078224)) (node (lf 62127843434573) (lf 100063880314934) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 1022399588314824718) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 126452897726510) (lf 7305703364793423233038) (lf 12416458905)) (node (lf 105015642841239) (lf 94564040474668) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043033) (lf 9371972912422530613306) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347516) (lf 1130517865746268182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2885984291) (lf 102263507599418) (lf 8191048005539336503318) (lf 2885984291)) (node (lf 103916332548268) (lf 6040436782) (lf 103916332548268) (lf 103916332548268)) (node (lf 65428391796839) (lf 1080981565829988430) (lf 65428391796839) (lf 65428391796839)) (node (lf 3375405) (lf 1022420480646676518) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138699) (lf 3359067) (lf 1130522267014070342) (lf 1138699)) (node (lf 1417261) (lf 1117010363385823237) (lf 8191147090228696973344) (lf 1417261)) (node (lf 963880284776317062) (lf 8855401024664405458996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 1144050653250650202) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 126452897726469) (lf 6493929531958414721038) (lf 3422773267)) (node (lf 12282388643) (lf 94563637510188) (lf 8191183127821809025072) (lf 12282388643)) (node (lf 14430134419) (lf 8855473083357955145782) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1022421578547707918) (lf 8121131061) (lf 8121131061))) (node (node (lf 1319067) (lf 98964972617780) (lf 8191210130727875624974) (lf 1319067)) (node (lf 101717107974313) (lf 8486529189186280128556) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604059) (lf 131948912164940) (lf 8523604059) (lf 8523604059)) (node (lf 1024121) (lf 1130507970409906202) (lf 1024121) (lf 1024121))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681159) (lf 8191102048734865047574) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 126450683035694) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 131949717749838) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1130506872374657072) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd47748fb30eae16346fb8fba9bbb1b843a2862b0c5a1d1c276875728ba2a242ac859f0b2637747dd546189da1b12544ca8b151201f26eec5770af637727cbc6e11f1e1d143a3944d28a21dd4315862d0eae10dc21c8ff90ac61af4a2e902701c63bdc2c6902d1bef133c6fb4f8fa89a51443ab865d0eb25184130862b0c323e3c7cb946d0d8a1dd455c945d1d0e109416c8c0d07be0e0c67e8fd9843e51ba7cbcf971f1e51843158261289a51443ab865d0eb251b41ef86c507061dd46af945d19fa03b41f194789f2f3e3ca30862b04c25134a2887570cba51c436282d928bd3e3e7c794610e821864130944d28a21d5c3ac8063027a0e2c0af838707be51d47cb8fd9087251e62078fa6a8df1d5c3ac840f28dd51d613f87570eb21af414f8299081e08d4a3b906528ea3f92a3bc7570eb21dd46af83e5181951d602090611d923f2c24c802d01ae077402e81ff28d71f3c3cd4fd98eb20e1c0af87571f2e3f627c7d4610c560984a2694510eae19743ac946b0d8a51c41c5815f070e0f7c7cb8f8f047a3f6620790029f1f0984315947102be0e2c7ec824308723e3c9e48f929fb3199c7ec93c928e7067c1544f97884610947cb54718eae51b2a37c2351fc951b63ba84ed28b951ae30c862b04c20dbc1e087570e9a1d64a3583df07061dd46af8b8519fa3a1c13483e305de1c9410d834d07464dcc400546b8eae0b64a34945f0eae1d641c3840f0eea357c67e8e8707c6086c7f2546980924e6c118838700224ecaa32d4650f39519e24c814f0aaa13a443b9465919e215aa31c2d900f95186a2694510eae197437086c10d7e1d0c12e80f1095a058ca2fc77528b91f4646787d0a8bb2adc55c807ca89b1ba432e87590dc2188ca2686c10baa0a641ef545183165142a2dc7570eb2104aa2cc0e500f951463ab8e930eb23574a288e6b02da104c7bf545789da01f2a2ac8f11142509aa29c16300f951461ff8c0aa89f15ec6f1544d8dd21c3c3118745064e1752a25c3a7288a15c2a24c36d06ca04240ab8134a6db0f6c9b654478ea60bbc0b693790ad6511640c88211111510e3ab86a10ed50d4e3938352a88304a4a1fc8830a5650f646a886aa8772234427543982c60974a1bc0f100f950d64108818a8672014450c8c111414f9632893e5102950c634d80bb285f0b1c15f542da65e236a9f1c75507c64f8a9c7c75507ce05b4a1583a50c9e4e3aa15c3e726c5211e4758846a7df169c9f7542981c603021a9c12906a5509e23885e8a84b09741cb542391d62072a10c2fd0829507e25d8c66a83b12ac03e541b8bfe1afa3cfc79f00b9506627b85288f2f1e5c3ef48b7916e1942a0bc69f0ed1505609480bb039d23763818c748f231e4446e540fa81e21aaa09c8eb10fd1dbe34f876ea823042409d42e184be0b6a16ec2e100e60b72a07c8d511dd17be2d385eea81b095412785d4a81716bc2d98230a8131e5c4598650a80f194415e88b511be1fa2a02c65111b623ac459540384a20b6a443c88726c24e2a3c9c793110d500646f8880a65b4cb444053ff813211340888028a7fb18042f553fba7e623ba421c5b10b6600a23f8c8c110851e563ca87f0a7d31d4413293e8a7f3109c1a653f78bd64fd63f593f391aa227a9f8c26b05790e461c88650a7df11c42f753ed9142230443653eb8afa319a9f4c3f3058e1d949e882bca7cf194444293e5918222da9f1c2ef07454f8613582ef07554f7e0ac8132a7bb1e0465253db89e6149a9ecc87f11d620fa98ac6ad0d4e4c52923c0c7018a024c07080e324f648140d19246a7af13dc25d8570a7ab21fc47588daa7a723043f653d18fda230447853cf818e031400e807102694f360808124a7970124117479f917a1e7a2f8c0490be208c29e4c039049e079c108433d86b60e32199c3330dce0cf29e3c04904a208ba082c107020a1bd29e2c2f7076d4f0e17a8366a783128427753bf8b2e1b12296c52d0de94ef601b815b00f94ec62f984a527614eee2d785f50cd14ee60f3820ea76f012c9db52ad84a2093c15352aba556123424592aca5574acc24992aaa76f112423f53b58eb209d433453b180924ec29d9c04904a601f29d8c233004e120a9d7c04b094a01f29d6c6a90d5a4af29d5c29f05c94ea62d793a78eae1bd29d2c395071a1c3c19d53a382f205f419d53a1831a064c19d47cf91b21f3a9cec04927394e7e127804903ce08ca9cec233002201f29cdc04904a208d2419c8d710654e663a793930ada0e9443f86d1272f1e5c9cac8db0ebd4e4e3a7880f102e1e5c3c988db110e15ac2b686cf0c7e1d7a9c8c3fd017607329c7c6dd0add4e3613a82ad03120ef29c5c7510e42101c3b25389895e01f29c3d3870ebe236c3cb880f11860e8c32686dea70f18f432086df07464e1646388d510254e0e42286510f2622e2997c8eb101d4cb63c888eca1af4cb486b84bf265d4dbe2d287090cf24dba9c0c2f706754dfe2d685d2a6fb07c4162828e903f1e5440f537b89521d0a9bcc16d07554dde09481caa6eb23b49b9c8df10214dc617583a2a6df07ec2e3536d84ea0eea9b5c16d04d615ac36e83aaa6d31944476839191be22d21c7c39100ee0e3a9b3c75309ea15a29b2c443093e1c3423153638ea605b41d348e991d623a29b0c79311e54d7e038807705c918c61358269161118be317807b0c61) (ReplayFast.packedGroup 6 0x3ebc06d814f1bee14542a1855302ae21dc03e88cf01d2215c76884e9097e119c8374df7a8da3774316865d128a1b1448883fb0dda1b843a389790eae162c2d0497982be37da376c7010cea18642ff85a50eae1d34375804700963c6c1e086ed0e82150c7db89790d263bbc3919427272e226a791c6930e4a509c44e8347118b237c46286de9ddf1dd454346ed808a012c02480470eae1bb4370874706d23c8c7778f5f1dc23d6c2658f529ddf3bbc7dbc7571ea71dd45264eef9ea601240228fab068a3fbc2658eee9f57409c2658ef69ea7012c0249025068a3faa791c54913a626ec4de89b30d2215ec2ac89b709ee11c49f44f1b808a012c02480470dda3c6c1b48f232092406c77e8fe120863d4c1a28f4d899626ca791c3c70eae1d647914f1b8eae1d643a08f1b078e3c8e3ba8a009e371bac023804b0a860114824904f1dfa410c7a984cb0a4228b24a2c91107f63774a3684ed128a18643168f230eae1bac78d8047009625e42a18775150e29342ce84711f5d3c6e37087470b6a1cac03e93bd027a057c0ab84671e363d1407b802f1f6e3d247d54f238dc225143a386bd0c5a16d439584671fe601f49de813d02ae10e48078f4d200e3c8c07b900980663d262838f49023a400e43a87b191b21ec27f9c7570eea10e45148a6f08ae401a7a4c4950aa93c2602e80a113cb51e43cd494589da1d0435e862d0ac6164c2ac8ec9275e011c02289e5128a3d347b38ee11eb60acc2688950928b01144a28f091e923c524a2c9e5008e1bb402483691fe63d24816894520253d262928f489fe7011c376804906d240244a290249e931d5c5168a870af629ca4f2c049008a011c7778f491fd63fcc29284d1145925161a282b312890fee32e86e107f61b144f285990e8d3b262b1945693cb27943ab87591d9235cc1f98bca9d930fa41f28c1e9007235440149e59bba0fec30c862d122251b48018ec913c9400e32e83fb28c127963a085a50eae1d34375875900fa4ebc9d98047153e2be44fc8acb0a861a4438e8a8513ca15dc27b83830eca269447782eb1fb31c247cbc8d5118e1b7a764c15f070e1d5c3ac840f200610e47d343fb9bba1864316891128da1d5c3ac86e10d7a0fec3a394551fb2018c038813d02be056c0ab838728a20b6c207946f20ca41847d38f551e5a126406d80f71d920a647cb4ec99e5a00bc020827f0b6a3f2ca26823b053e0174764879b11b21e943d880a920be0472a28c3e907de32da2f4c71d0d22150c2a0857308d21d949fd85e89fb318b430c86e10e8e515435e875928a20e0c9cd89e528ea35945e58cb707e63f62a3ad39b13ca01f407180ed01d203243ab8759081e0c1c2da83e928de41948308fa71d923c0402084990862053c0168081206e0c9c1948fcb1e5a08ec02e879b11b21e943d880a3023e417e22b846720bd27963ab8759081e2b2c4b689cf07e62792a28c6bd0bfe16943a686eb0eb2514403e93af008e27e4565896d134a150c348871d07e609ac1e182eb150a29241d1942728e3228440a54518b6a1d6416c80ed07be0854a288b3f188a07ec1e78fc8a8a31d641ef874d07d251445c38b0b16461a4438e826b07860bac1d188191042168447a85730ec951461f487570eb25142a2ac5b50eae1d646b98af928e201f416c8b95078a51d41c19454a8eb1d5c3ac8d73183e0f9474f8af91fb2343aa38c757183e3a7c3ac8d7300e20e1ca348d0f081e0f944f2545587be085465781fb1f914fa6391852727da17a21fdd46d1bba18b43ab83fb15f23f9474087410ab2398c2c694710aea381a1fdcddd0e82186431685ff12221694a3685630ab2416c9f494750e3e1d343ac804913f22b2c1fd86910eca515452454759fca51d2a3dc85528f323643d254758eae1d64a3a8f9d084251de2098fa6a8eb1d5c3ac8437084a407e209901ea8e340b421b8fbaa7d31d5c3768759150a395c03e86910e3a0b645b88bfb27d2087c10b8ce9289f104c1b2505ba0b615dca27505b9c8e16046f64ff981c601f27f2c1611bef03b403e43fb8dda0f841fd83ff06ca2ee26eec65d0dc21afc2cc874293cb087c7f24911a8da1ba432e86e11bba37dc4f286230d821afc2e987450baa0974078803b00fa4ecc82d865d0dd217e402587570eb224447fc89798eea2b42488c3d307a20f1c488820b12f1416e32e86e90bf2012c3ac8acb13f23fe41e283c31272082c4d24ff9a0b63f842f3904293cb51b432e8ff913ca097431686c0a8db1974370862b0d7e517e256874293cb37dc32e89e50d8a51c45598ab528ad3ffe077807c93cb37dc6ee875928be3ffc1e983c7167227944f194629fff1d5c3ac877528ba03b47d184251ffd517e6fb8ddd0eae1d647498d5d15662ad41f4807d05b22e0ca28c3c51fff104c81b4ff99bee37743ab86e10e8a18b43158ff9203610d421b8fff28a23e8a7fccdf70dc21d14316862b0eae10bc218842b1ff23e74a28c0ed28ba1dd45598ab500f93e3e05782aa9bef3e3c3118df6987b0f441e38c3c9f1f1b843a181630e8937de6ee8df71f1e0e1c0af87570eb2103ca3b944d9f4e3e5e21890369bef1b846fb87591aba1d5c7498ddd07160e1c64c83c307d2104481b4f8f8dc237de2b187469bbb1b847c787470ac63e5c3708f8f0e8a18ac3168747289a51443ab865d1bba1b14a2f80ed01c6)) (q (ReplayFast.packedGroup 6 0xec1cf8ab30dda1774488870f1dd2029c1bc8fb71eb608727dbc9a105d627dc01a803903f63ece49a8f5584ea37761ed82ac814f01a4006805f014e114e0618453006a00e484e80d32259114e01a80391bb9029e376870f1342298c01d839f1566240c01a802b03f607cc7ce8f550626045c7af845708a6141c2dd800b0f16233c3d380a71f5f435439f90e09ebf01a401a800d00be00ec7d780d31ebd3ebe034800d00be00ec7d5c0c322713d5601b803b1dee034c7aa4f9d806a00ec06680cb217616ec86143799dd200ec1cf8ab30dda1774488870f14c61bdc1a48f5b06f208764b585dd158e1bb438789a114c600ec1cf8ab3120600ac7c28f930232045c02e87990f36235c46c87870f4a028401a802b007200ec86490c508a608740054f9380d200dc006805f0072030c8744f8580d2003402f803900da09fc16382db018645121bcc96b1e8a25ac4d081f303f6240c03480350056003402f803b06f2046408b805d0f321e6c46b88d90f0e1e9400580a108a63d7e05f90a09eb73c044b54f55a34e16ec8d74f4587c20fcc57a8f2d8d3e1daa780c0bb148d0de60fd8935120600dc01a802b007200ec77b80a10f4a23643cd805d06f23c04156827513ee0f0c8de85bb23893c061e083db063627dc3fa875504d623ac40783a29dfb00d401c86c10cc20aa277bc037006a00ec85585bb21512446563870f1342298c01b805f002600ec037860508aa24448e6831326421cfc9aa848f09024d32774c5dd00be004403682309bbb033406590b49507115c5114911807200ec302845525c117762ee89cb10ee1a742fb8a6300760e7c5598069001a017c009806f148e030c488847e928b505ca21853306b21d2a488c96b00761564511874b08ae0d64a218af507e602ec8bc45dd8dda017c008806d067e1774563822f10ed1776034806d00d60cfc03785dd273a1c3c4d0803b073e2acc1c683711166087c4b548b3807200ec96292ed0b764baa43bc69d0bf11bb61a486ed15ea505c34f87430b261afa376c6ed148d21ae13282bc8ddb1bb42c08a830e9b15643a146ed8d2e1d443a6869d158e25ac38e83f30eca23bc46a886b0e86156437688768e9b1a5c35f84db144612dc3a684d310962354435874310ef15242ac8a8314c61c7c9ed474d88d21d0c2fb8559158e1bb62388a82873f16b41cf46e185fa0d921cfc70d0c46174a1a4c757122237742ff861906921b8457a8ac70e3a1a443ac89f7153a16943a68a230cee12e4531870709ea115c2df888f11d621fc45988c30ade19441cf86de8dc30d246ee85ff12221d5c3a687590eea1c0433a85a513fa289c53583c708ae1d7c75885be87f7230444a434990ee1b84a368ddd0c5a19744a286c512220fec3768f050eae1d643ba94770dc218b47828619084210747ce8fa306923ba40de818b1ed90d263ab875901c601f40ab83871e8a51a405f8f9301260d247b68cf502da32e243bd46d122237741fd89450cba1b143768877086e3bda43bc8770dc251b46ee862d0cba2514362891107f61bb430c85b50e8e10c421287570eb21a8c77e80e300fa4ef416d813d070e103ca379065206e4184796804109320a6406d802f09ce3f2c42b823b0f3b233c3ce805c9dfb1d5c3ac8efd00fa055c1c3840f1e0206ac7aa4efd8eae1d6416c8efd1eb641847af90489eb700f416c80710eb23d6c0d581a5206e3d547bf83df02120e0c0994efd85b21d5c3ac8efd1e023d7e1ef8383081d3d6e16c80c90eae1d64351840f07060d6410a83df1fc2413c7e4823b0932053c0188f4189ce519402e4ef78c5a1d042b1807d01c63bdc3ab87590362407a786c05d28d607f2758c89311aa23826fbc15700f921de370946d1bba18b432e89450d8a24441fd86ed1e0a18643ac8877090200840128df71f6605dca148f85034a3c326fbd46d1bba186448883fb128a1bb443b848100421974362942928da377431683fb128a197436289110dda21dc30c8485090200840128eb11bed3c6e1c3807c9e2315642d04ee18a6e1682758c75902ee3ac426781a91dc93ac67588f151dca14f40d18ee09d6306ac0d28f410a7a3e226fbc6e11e0a1d646fb817728523ac2782cfe512f21d1a758cfbb1eda3ba429e81b71e8937de37586e10ae6133c75887470a8225e40ab8df69d633f942af8df79ff23ba243bc9111bba0fec4a286ed0cba1b14316946d0eae1b846fb8f1b0e8e25e443b8eb109923c142c58fba8f77235c3dd4f058dc21d1c75884c909961d5c78280e30b163c52782c6e10e8e01f40ab83870eae1d642c584111ece06b48344eb192f21d5c3ac8fb31d6201f40ab83871ebe06b40d7858b082241a2758c7571eb521dea368ddd0c5a19744a286c512220fec37686e11bee3c6c3a389790dd61a8c39585150a86055c03e80c901d2038c43b894528da3774316865d0d8a24441fd86ed12f23ecc212945b20c121de2da848d09963c447748eb1029e154c43b88cf10ae13a425f84671e093c6e31687410ab23c6c3ab856300fa3d6e0718f0d09a2162c8454f1b9fca132c78d8ee901c63d4e2b1807c9e37158c03e80e3086e3eaa6fbc9111bba0fec4a286ed0cba1b14316946d1bee1d047f29025086e3eba768c8a1110937de4a2907b122237741fd86ed0cba1b1431685b528da1bac37086a30e561d1c83f849912f2) (q (ReplayFast.packedGroup 6 0x141630c8876852b0a543ba80a6852b0d2414a890f00760e7c55b8349052a1414487c591282d141605383d106923af4034805f0022004c01c806d00de22d44b7891105b624f479881fb058e14141188acf2586179c24092d0852b029c01d839f06920a544ad88190eea2ada40cc3d10e9e505c79688b507c2278c13582eb0746206441088890ae601ac034806d00de16245448a75146605b49eb4295814e0c1c034806d06920a5416d8f311e7a0f7c3ba806900da0b6c33a85a50072243c1ea81fb24ca10e4966490f8022003413e874f127a243c48389290d3e0f1c13582eb07ca1a5433483a3096a4f9279ec8b50eea3bda798c6191e031a743604ef78cea1c143a7896f127a0f4413282c703f60a3c3f2882111ce1d7a45ac40b1e590a560538349052a22d2774c4f70aee15aa766c8c1109922d61e88f2d116a1dd475ec96f13fa0f9454148b585fa09d41ed83b6852b0f84053834907a21dd44888a83282e1a7c75e88b5052a163c3624ebd806e00d4007800d02ee0682541c6750e0a1d3c4fe896f04d60bac1d19397101d14be29786f4916b1a7c334800d002612f22f2c1fb116908760fd850481871c3c10e40b98eaa09ac1fb83a2814f030c01d839f1566029c2ff896b0b4a186456383491e8a17944d08505126a1c2448889f70eaa09ac17583c30746203c475888f017217024f2c21f10230dc497440c380760e7c55985a5014e17fc30c8ac7069225ac7a280c30bcb25ac34a870f043a272c392821f0bd6227444f88df11aa20443f585e48fdb50cc2ee40c380760e7c55989a103f624d40618035007224443f68197055d1fb61a4896b1e8a27dc3aa826b13420f0c17583a3102a23043f680a70c322b1c34a82c51e020afa488c03500723d52481c0370072231e17b83d9067522d633c85a50e120f3c17483710b82225618c889511821fe2435c269078a4f8a3d2c3dd05b5141638485a50cf20b1c13283cf0b820a3c136c89311aa1f82061c03b073e2acc4b580c31e02141413645e58f4a179449a881d858e21aa3d2c96b00d200d401c806d058a0b6c15e826304d60ab41eb89f68bbb0ba41b8834c8b7b19843624453a7a62052061c453018514165418a6281873d6c061446ba70a1b7a061c0c314c5087601b803908d5030e1a4896b1e8a029c30c85ff00760e7c55987070a0a16f410e896b00d200d4006805f007200ec36286610552030c49a82c722b908764b58ac70b4a00dc01c82c5043a26841bc89cb08d70bd42ee43798d2a1c9410f93f705810876034806d05b609fc1628ac712d61a5402f800d007607e410e8fab158e240c0348037006a00ac006805f002600ec0378a470902030c8c090f1214211ac0a380d306f1087638385a50cee16fc44788eb0fce08722dec70f0e7a26842de80370076469c18992868b7b01a4006805f0076030c21b916a843b087415f4505869225ac7a280a70c322b1c34a85ff00760e7c55986bd0b7a14142d285e5126a19e416382650b7e0afc44786ed91d61f9a2f2c037006a00e415482af04c609d41e089f70eaa4f8c1d189cb05ce0bac4d085dd87060ce2282c5a50a0916f605386bd12d617fc01d839f1566169401a803906921c3c7a289a103f624d415482af04c609d41e089f70eaa0bac1d18505901e23ac44785bf017319dc51140a7814e1b8c32d86bf0e86167c05c445583f63f1a05cc0390076029c05c8fcd08a7114c53140b9814e196c360803b073e02e4559445380760e7c5418ab28173141453185af158e01b402f801104621154481845301711416034806d04fe0b6a22ac60704763fd2229cf9d006e00d4015845308aa115c2dd8ed91f7a3cec0a3837888a700dc01a802b00763b2c7d48f2f20ee02040a386051e110e864f2805c817301a4006805f017216ec0618f168173017c034800d0076030c78140a79eb6177401d839f15661bb453183490e1e029c05c8a8304d90de602e89e5015109b6034800d00be00e401d80bf229102e656389a103f624d477e82c512d63d1434a821d1eb6074c0348037001a017c15f87e711d6207405c826d0b7602fc87b426d80d200dc006805f007602fc878421d806a00e4131826b1dd20ab205cc313062a10ea053c6ed0e1e268401a803906f225ac05c80a705d627dc7ad8f851f6502e6034800d00be114a053c21d014e25ac05c821d014e25ac13685dd158e1a54036805f002208c41bc803b073e2acc37689110e1e268453186f70b4a240c01a802b00720d247c981191f0a3d1402e89350f363bf446c82c50f4a0afc3f587e911aa237c4638811116a0e8422b85050152432c8628ebd0bca1b7a1d0c039007649a421883a086f30874053803b073e2acc37685dd12222b1c38789a114c60d240fd8fb7126a3bf4162896b0d2a3d141368379057e1fa446f8811116a16f45418f5e8b7b1c3c4d085bd062a298c08c831303f6240c01a802b00ba1e6c46c87a50742115c28385bb01523eba1d0c935006a00ec1d08ecd21b20e8c774c3db13ed0e8649a85a5005600ec043808301520e8433b89f70ca20f6c81e45bd8b4a00dc77b80871dd216ec2de8f3d0ca13ba62d2803700763cc48e685b90ca10de64b580b98172291a10ec5dd158e1bb438789a114c600ec1cf8ab3006e017c008803900da181c0fc91b325c2141c971873f25ae08fc11892c8814f) (ReplayFast.packedGroup 6 0x1d541d243a98eaa0ea23afc74f0ebd1d963a887648adb1d4c2b645718ea615c22b4c7530ad115ae3a9856a8adf1d4c2b745c18b4a17022e2c5a50b89170e2d285c28b8f16942e34feb80963faa854c04727bd3cb63ab8f2ca1430114a1448778b5e21da84ec75926d91dbe3ab876ea1171d5ca0b45f184a217c283fc24f279541ee2d6940ca0df00dc9e65065808e5042830c7592789417e12793b8a09f09549d84231809208c2119c049046508de02482368907012c24144878096121a240c04b090111fe025847e890b012c242476d8eae1db23b5c7570ed51da63ab87688ee31d5c3b84235809208d2107c039041d0efe3ac83be83df16cc0f740c7808a031a2fec5af0bf904d60238134826f011c09b413b808e04ea09cc0470271031602280c48183011406040b1806a02c2092c037024904ce02381328bab16b42ea45d98b5a17622fdc5af0bf517e62d785f88bef16bc2fb420d8072083210ac0390429084601c8210842700e4109446180761182232c03b08c9118e01d846288cf00ec23343b78eb20eda1dcc75907710eee3ac83ba877b1d641de45d78b5a175a2edc5ad0bb53f2e3a78fca9f3b1d3c7ce49578072255a1cfc681073d4126024940aa08700ec9b24cc7879a227e0b6939326c52136683904319fe33943918bb50d2a169c66880bb0b0611c442685ff284e227c46a884b198d2136672874b0a92336c279852710da23044268cc789b212dc66350438efe341281ec7751a111e1e3c3800aa06f114c161502d891a3d02813c12917ed02fe05f8095012e19a2812d025059e0b4c5855025982e0b1c5c6501f98360b3c750501b890616c422586f4a0271bd40898ff8a01f199413d82790dea402627e84ff00513fe63328ff8a00f052c8044ff98cc6026c4214ff39fe64a0c21a92789fe710dc21c92fa9fdf009400e84bc889b113425e801d0a01213e3a8869709aa1d949b0884e9fd711242404fe18dc61d0a7e5c7530eaa35527e4c70d0b5a17543a2825915053ede34c858701764e2c9e882c29f671c3431187429f5f19e40fd828e9f5749c421b92e89f3b1d4c3a88e809def3bdc7c9c04b0a893e1634a871d0ec93d7e2d9866504220aa27adc5a50b4e3a127aac43508724a3a7a9c71d0e3e395a4efc38713bd174e386937b0ba5279609789e49e9315047a2c6e50e8d3cf613a83db02f60aaa77bc5450a82112c2404ebd8ac23d4a55bc15902ae1d1a541c7430e8a058c1c649e58abe15124f1c90f00460424118836c93bf0e1403e49d78c5a0e143a24977a4de46b4189928e92af019400c8210929f43bc8e484cb238d251e8bf934309964cfa494d2a1226e132c951490f808e01241b64819a27247b40db9232901f169c34a8725043e17aa3cbc797101d1fe637285310e8d1f9e38086750fc71d3c9ca45058b5e1412117c7f9014f23043f1402b814e00ec1cf8349045e00ac3f3881890ff200c47048198b5e20640618775135224a4a0b47e7805608bc2d780a700760e7c1a487e710331dd448747e7814e00ac01d839f06920f443f3895b128e19d43ba896f282e3cb41f0857312ae253c0b684bb27311f9e05383d1005600ec1cf83490fce3cb43ba89fd07ca2a0c55b47e7814e1dd4053802b00760e7c1a487e710322ada3f3c3d107c22a0ca0b85730cea0f44382874f0ebe236c475880f10fe29d44ec89df13ae0a5625d936680bf10e47fe402b845e196c33280a700760e7c1a4829513ca1dd477b94171e5a3cf402f802b128a250a02fc03500720f041e987e713c500ae4bb805f00da502c0158ebd07b2265279ec069006a00e403693bf1bba0b6a015c00f00d6017c099806d281616bc01b802b007200ec4bb8ebd07623cf410f83d9132d3cf63958f1f1fce3efc7c88f471ee216ec0a0843701fa3d247fa8fdb0e823fc275ec5af1fbe1f9c10f899693cb030c45a87751351278e156890a852b08bc0538349052a1dd4371806b060e01b41c6874700760e7c2d789e50b1a505a14ac0a7045e00ec1cf8349116a1dd41e88ab7052a0f6c4b78069007201b416d893d03f60b1c7e042958cca00d401c8fc7055a07ec49e422f814e0d2414a822e928b0f643f3c03700721c3c9c0422f8eea1f9c02f806d00222514117850500760e7c487cebd00be01b4008822f007200ec4e8896f156e2b3c20789fd07d6169434a8725043e4bd496383c704d616ec9f194710bd51f9e02f806d00222514117850513c6074c4878037007227444b789a9159e0fac38782f70d2a087c19d833907820f5c1b7893d04ca0b1c15e843b28461f9a4f1c9e31ded25de01b803912ee25d277bc037007226a44bbc70f118d251606189a9282e22d4494869f00be004c03786190bf217dc4a2847e92530034034805f017e250c4cb8977001e003402f801300de16244c78177090626244bf816d017611c48914295814e1dd402f806d00220a54117850500760e7c1a48929121e2796035830700da0e3402f8011045e27444b78ab7159e22ce1f582e906e2169434a8725043e22cc1a685ff101217ac41088a49253017c0368011052a08bc282806b060e0e341a489291d7a2744207896f159e0fac4f24ebd881a3cb253ac26b26e124a6053803b073e0d24488892913c71a7c796800d002629d41d789e294eb00dc01a800d002606841da89e3897a19a2494cef7156d)))) (q (q (ReplayFast.packedGroup 6 0x57c1ca53c587ae0aaa9dfc2f7066d4c8e1ed9322a44f489c0d59192a7730554099537189e64dc29d8c20b0d0a176a9d5c3c504d20e9a9cec4f30a114e5e17b86f4a72b0254063503d84ea41825dac15f00f92136683884d176a4e1481e538d8c2e1d0a9c3c44708c14e163508768a5eb1c2c7cb52eda81e14a2975c82110ad4ba61fd85bea1b317fc3a14cf988ae19dc38384f30a12218c42e83fb10ce16fc29385ff08d217da66dc6170bee17ec329907b19b533be0f5820c99cb21944724cdba796079c2ea4cd18fe2218a5daccd10ae6213467790d90b16339497686f70e1a336c6838cf90cea2ed2672cce525d91bee37d84f70a9a4962672c84d21b2162c6778ce50ac2187c3a14ce58ae6341c6728cf919a219d43808cdb176b510c25d9367110a1e4c472875f176a3b349e983e10d421a6c05d84d919ff11a42fe8217085e0b02672c6a10c2e1d142fb85f904a611fc01393ca9387062407949bf84aa4f2a426ccef19fe26fc4e18cd10afa213467292e91a0d213666892eb1a0a15f4426855719a24bd403c8075176a031487080bb094a464c3989194a5d733fc9c28ce50afa4baa9c2c84d0ac24bd403d807921c212943a593798e861c3c1c653718a9a149a9b6c4a3094a1d0a2e9c6290ba54dae3a8840105d61d9446288eca6cb1e4c413525988ae3d227afc4b10e8d21369769259109a3d7a9b0c10926bb055c0995259909a339497a8cff19a212145da84710176462c45880c501c24b0c90f92b703464962426d2f5109a156477b8157026643840128480a64f0984319532384ea0ef2990c3d907794bd667f90d925ea339297dc25d07194bd62b98cef25d63342976cd050efe341a975cd07137e270c974c1e319b54b8e25d84f7113a228ca00943b10de15c426c81b70a55078e2388693097613dc3a987230b4e1c0c9b3888511063b34450943d1f2e136426988c30bde149c05d80b5093609040f1854f0f361f6c11052e189ee15349b392d78a4e4b46a1e8882a1b3162486c52c5a59215b2961c093018d435633b90d4a4d31cd4398932aa35f46bc9944f499e923b22908c20b0669457647690bba8023b22426d15d109a01dc85d92c30c6e34140388cd124d22ed285dc84d00ee4b14682863719a24b442428cff19ca11c434987170ae642ec67787310e6613dc25d8527264621b40b081591d9a4a2490881ab09b14b462c487791a114b269ea875ea58f19f43af52c5909a4b0e2b180770e9618cc3868746a5431c3c19b528782561eec3c65269818a02ec8b68733232948ce04990a0a39b024c06051c98b7e471e28491c590ca225a8dec0e5018945ae25d916b26cd46ce7668884a35f1ccc9ae51a789ee45e625c8568a2d7221476684d4a2bb33442be8cee909b2134683514584ae0852896c25f0c6543de25d8568909b1dfc4264f498a122184441484d909a436468285890ab243847a4848121e3009409950e9821204ca870c5450a7e13fc09950d9a07a341a86ac4570b7d432e33a875e9ebf3d7c67250c584d60eaa85dcce519fe12146688cef08e213dc993873511a940b6425943d0a4d3ede07180c49f0b09944494f5f8b063342791c58d0ed13ba63c3878c9d9312e49b34cc78b4e3c8a2f4c7510bd129d6021902c93c71d54a2549798eb24e32475c3fd26d5237e3a7938691b309a466340bf808a02fa46bc5ad1ebd0c0618089e291ab169c9f448d189d63b22467c3f9288d233648794489197100c7db45d38b5a174a1bcc5a706f1232606d946691871c8ca1348c18eaa4de245ec7511f0922d63ab88b491771d5453a48b984ba25e245bc7511dd10cf60ab833c9163011c9e748ad87ee4f82455c0e9275517b62d385ec874f1d541d345bf8b4a16fa08dc02f023507fe01881fe840300c410041fd806207f222dc03308b51166019845888bb00cc22e40a5805a0292050c02d0141028e01680a2815300b4054412b807e04aa05ec03d0179088e0208222844b0104112422180820882114c0410451047e017811e844f0104113411d805e047223ac04308e911de021847688e7010c239447b808611ea23cc04308f117ae2d385ea90bf237c42f489191be2242411c8eb10451e8e47587a28f4323ac3d0489b91d6226a433c8eb10cd1ffe47587fe801722f400547d3917a1f4a3d4c8bd0f51223645e88ac90b322f442c4839917a20e23c5c8cf0f1520de46788aa905b233c41647b3919e1eca410c8cf106d202641088088ffb20843fe47e590421f923e3c8210f8d1f2644687c890df22344374865911a2192422c88d10891f1644687c49127230445b4441918211020f2c8c103c91fde46a87f690c32354430483191aa224a40dc81b1061222e40d88b090fb206c43e485b9036216a41ec81b10791ca64458728915f222c45747f391161fca3edc88b0fb51f5644587d48f1323643c4482b91b220aa3c3c8d70f0d1f5e46b87d68e53234439446df919a1b7a413c8cb0dbd209646486de9047230c36f4651917619423e5c8b90ca1110641284408f93209c22047a3904611020f2c7cb03c91e863e481e480bb1e8c02e479b8f4201723ccc79b00b91e363cc805c80171e34005478f8f1e002a3c5c78b00151e263c4800aa16b115c33b8707098e027415681f10b8d42ae34485a727f9220647688df110215c21d1c75507450eae3aa83aa874b) (q (ReplayFast.packedGroup 6 0x541e1e783c3167d53ce04580b0a9e353c4a79550589ee13cc70f550388d622eaa80c71b0e3233a2a7fc35910ed53f60ad8329072d53ee11e8226a9f3056c19d54f786b604e2309c79b115e184aa7ac35b02ae0e52a79c3c7167953c61e983c51add53be8048540a9db09ac15f54eb83ba07f2a74c29b041d539e79d83151fa9539607182da96230f4c1e383d11621232e10f88caa98f1d64a6354e384ea0eeaa70c72707da04a40e784cb0a55537e0aa81388f83038406241e383c639e40f187c10eea39eaa6cc409271b1a643b24c55836e44da3e1c7f706351f060f185910b1239e47218de9291e386c42684f302521c9c3e094431cde11c4295886d10d221c443793d30f221f1c4048c548f83078c2c48e43291e37a46d484b71cf219ec70d858d0ece300405d884d0e4e04a41f684f30e061d3c3bf8e770f8207440e78167086210e43af88e311c24f4c9c6942305ce09949918b768f831a6c05d884d07da1f0c3e087bf27a63b34a1e879109b2537c2348471085e536473754df909a1c9c094870309e61d7ca3e852b0cea39dc23484711cce336c7374cff87da33faa6ec2e92891533e123879ea9671c0ca3f54a389e651f2963c703258d528617e840b2992532aa43c677295552163d487b4a8570bac1e183a4a82301c417153e58972131a67fc1290e4e535a45ec2e70779078e0f188bd294235ac442888927a61f1ca1a8cfea04f52ec6534cff87ce05b46ff8c1704d64e44a15842d284522f60f1948503c633fc7529027109a0bf41fa8753110a1e4c1fd87f127a63b344798e351b8a12e460b8699117a1d9474b86d30e2a3a846ff93e502ce4c8c5c6867f1f094f9625c80bb27ca529c21c8469057e0b041318265042e2e342fe85fb07b6194c30b90b51d15409e0f1948699ff078c2c48e5b1bfe13dc25d8569110a220c44493d3100650f43e394b307da04a4393852b08d211c474b86a10bfa085c60b835101761a6c0e784330581078e81394a111121e4ca1a88e503c61dd46b68cff0da24e4e0b6939299ff0f1ca5c942a83c7409ca50879311ca2224a1a8883287a200c4428ecd27a616342c49411294619eca67816d1a562f1c69c81e307e202ec34d87030d42529c67f875ea9b317f410b82c0a99f5364a67875ea9b31b4438193931a71533e1e3841d086234ac9f28bc6a947346ca678bd8a8230fb4a4d8d451a5613dc09487270a5611a42388d610d4217f410b835306a250441b78375294635a2813c58d29b2409c3ba877f1c6e371c75187030cf63b243c988e50ebe0f44a5d8ca8a9b7042409a54d9a91e409e3ba9026a9af0dc4a6ac2e9069d534e1f882652845526e1f6816d29354a861c192a0a9a309d41ed83b6a99f0f1ca66c26b28554e4e1e383e72725532e205876aa99319841df549b878e526aa63c2fd0de943662a490d8a9771c3ca5d54c583f61c242e054c385d23e5aa42d4851bfd53061e588baa5430bd495054bf8e2e3e5a17fc2ff046152f61fe826b118152ee1c18746a97319043af49ef85ea0e0c19a49eb8e221bd20f1c9ef13d634e46b081e31a5552de0b683a8a94352840b68d39052a34aa0f1c1e31a8952d60fd8318a9672134a47c40b05fa523c3b5544d8cf65132a58c4f50ad5409e8138e371b8e1c0c33d8ec9110a1e4c1fd88e50ebe1dfc1e083d107a63a8c6548b8f05ee1c3c9918185067607c41058e8d2957115c2e3546f84160ceaa0ac415288d409e42685910b125034a138569110a220c444879327a6200c3e388e518ab409c62a527986de1d1a62ac3ed18a9409e472874f05d20f44382875f0c7a19eca55882698ab31548138431086e52cc3af5027a04e059c93c8c7f18ca50545d4527987b20bdc1de932304c60b74a37875f24f210d4a59546f87a610bca374c558cf631541ec82f7296152ce36586d10e060d3c0948e0ea96319ac33d86750cfa2d2c6d9820b12f1409e0e681cb0252409c05d8ddea95f0f64830544787b2511aa56c2f7201e4182a55c7271b3952a63c8875ea94f12ec34d84d8a94b1a842fe54a38e1e1d1aa50c56b0ada13d425d8dd2a8cb0bbc1fc9464a90f38d46e294871d91527e10f83528dbf202436f549d817612dc16186518f2a1942908c7112421526e1779392a93302ec26c5497a01e0ef2a4ac71126fd336e3868cdaa927192c2b4544b8e0a19f4a255491843e47faa47c661291b0efc0c583b6a917022c014548981760de2a43c79311e64e2c34c8c16a71b51247cb8e6f0b4a4e347335485852a38d2a41c127036e150c23484d8a9031a5c9c5538d8e1a4e32a3fc67b0ebd51f609494778a9a14a2a08c2ef282151d62a68508a8e31c9c38d8e58a8df2c1ca118b56a8db19ec964546b825211c429554698e4a1c9c729546782a604caa32c8890f2650d447988c10c924e2a443c16d119e15ac3248886a8ab082c2ea5451843e0af2a26c67d169550cea19834ca8970f543af54498b4e1c947cb544785ee0ee27c2c69b1f0950a62ff85f8a84f12ec25c8d7ea7c709a41e693e2a84702ec34d82be8f671ecc08d54199046236aa0bc2170bf950461748c40a81f04a4a0c540d89ee13d4707540b82521c9ca0c53fd897602ec34d84d4a7ef0bbc1d25393a7260e929f4c15902714f9625d80bb0ada4f860e693df8f8e22229ebc4f704d6233a9e8c7fd0dbd4f3e1298234a79b) (ReplayFast.packedGroup 6 0x4b32b3ac4710c062352b21c493087e1324b215529827e54a2b39c15706b604cab38c79f10f2154a088c1bf22b1043e088810e8147020406580a2ac9f1324b27566f894601f2b36c73f020959ae41e805cacd31cc42a942af803a0302152c2a50cb20abab33c5cf0c6959960b187410725598e0b18394acc31294240565f8956118ab2ec4a5090556be10695af0421596e0b1874109621592b2cc4a508fd595e28a813893d70bd44f556558886127c230565381ae12fc05156518106028ab27c48d08e55936130807cac97094c1c656498c461a043605647aab204d2b22c4a308fd590e2928472ac83040409a435586aa1bd2b1fc25b275d58f63bf8c8cac771dfc73b5539808654e2b1cc00f002e01f2b1bc00d002a01f2197c32f06421bd2a91d4792a4558d62228462ac670c84108433184c218d2191c12506460cc437a4091828e547a047c08f012219a2a96c4ab2a59569e12795a6aa3b00bca8e40a5810212fc05255d38d06574ab18c15929b558be1e183e5117558b62238464ac5703e4189811aac5317349e45627808212442f3879b0fb60892801c11d20061542b12c539021a04d2b11c1092151588611d81dd040120e613082590ba9000641c879f000211ca9b2d3650add4e260789388ac3f14847b4561d8b82586e448889cac33024c42154e7a9ce4162b08c6652c21585e1c195e2ac2b011c02495129e4b58047e19019062a3c92b09c0cd1e1558461569511055557a678c814b1f6902a625f80d7015132562d78c952bd2115c6e18dbd8c0236f264ac60b0c0636ec22b8e2a992716b42d78c93192e182464a560fabfa41dc249908cac1b0c54a75560b829e051c79b56098f6a0472b03c039006a0ab2b02c0d32c07020c05055118b5a16cca8855e7abce327ab00d6011e520c3c78e560186220c4c7e354f9871e53e41ca55ff806600c47e655fd8936125c8384f0d83ba3c32769c0d301b63b4aafdc79d0f321e9ca91c7b12a4557e601780331e5d57de07182e2abeb0cb4af155f38116030216ac6ab05a914ce2518532abe31af499355ef81f2401aaf6c07300e20e5aaf5cf2b0a0e4172af4c5ad0b5e38cc71286011c5956c628d95b0abcf18046524a75899229d2af2c5ad0b5e098431a8079072d578e2d685b3211d57862dd8fa8abbf058c1cb55dd808600fc7ac55db8dde16bc2d884810a8540a6aed87310e6640a2aedd0310e6a424aaecc64f0add575e2d685b304b608428e4c67708ae4722aeacfa90a0e3ed2ae9c2d90d8957462d685b108c5573e2d685af264e44b47fb55cd915e1e6a299c5af0b6214cc24155cb81d61b1216ac2b305a91fb639283eb101e087c3f64103806e040aae4cfd51e760c4c81855c78b5a16bc7148e370c0238c2ae2c5ad0b5e019c0328632ab8742343569014ab8308c41b455bf8c561afaa2fc6e3095e517a9b6c6e326d9423e12c8210a1031c242dd83189fef3fdc7cd84351f293fde21b84391fed3d96840908f0a423d92adec251046156ee22b95b988e241b2adbc2610719040e081808d108556d62d685af2b6701e403b8632874b2224a1a83a4a8ab1c44a2a55b18932132423992eba5d61392ad7c68526fd56b60ac85370946159229dc53b0de956ae1298232ab5317cc3a1506f82a641baad3c1e70419569638287011749568e1818279076d56862fe89bf0bed567e2ed825b26fd567607091ccab371aec35a8668ab3313dc2b8559788161dc2ac4d5890ebd565622b9578ab27096410a559181e21afaac7c69d0c321afaa36d46d234d1b260fd93d08d8f1b2432986c6a82f505c1a848c38b4e230aac6c1550269562e0ab8138ab13226c46d558784620d92ac2c25705b5560e07882daab030bf41db557f8c2a1a7435f53d1aa1a0ba49e8557da70e1184221853eaaf70fec44255798b7e130cabbc845112d4dee23384ab26f555d62558466aae70ba441155718c2e1d22ab7c16d28551b2e36886cb0d9e1bdc401943d069e14a41b785490e8d55b63ab956b85ea1bd2ab4c2690745559e17d8121066d559630085bea7870e0c9e154558d0a5152a56c7592959557eab08159026a42a4298835f2abd558e316802b00f95586085810d2abf1cec37a555d856e0882aadc31303f95566086810b0de9555e00f955581c20302aa9c1590a6e04d2aa8c30304f20ef2aa7c02d01ae1e32a8ed51d0f311ac635b86b10cd155361968124aa7b1d0425886350bb61d04a9e954b8d0218d2aa4c5990d89551e38885daaa8b010c01f921e8fe71a843b842d58f361fcc16a552f87e60f941f58cb88f9b54bc3e6445988b2206c3d55379895e12b403d807926f20e52a08c077282154fea9f811caa870b8c12e825f0e9555062528484aa7f206c3dc553d8e8218daa9dc257055954e6248879caa6f01ec171553585ea0d92a99c14b01ee1484095553191422092a97c7d7044553ce06f94f2aa5b173c231410f821e1bd2a95c0e5018154a607b811caa4f07ac10855258b9a0842a91c11b000a0282a90c3570de91f463e887a70141547e07c811caa3b1ec408e551b8402546611287d70f991ede3ea87b6aa2f0d140ee8224817b020405e55158116037c06055138de20da2a88c2570421543e12c820eaa1b0ba41b88318a83b00eca0e550b8932036c7a055098b9e119a622c75916221d64a848b23988a0f1459155098eb2))) (q (ReplayFast.packedGroup 6 0x5e8639388deaf3f4cbca0983c7271d5e76024804b0bf95e6e22785d6af3301ec1184ba98afa0a5258fcba9058e2c7ab68c3db2da22132bcbc3f128451396a3d84e4af2b5c940d48ec8af27079c1185791881640f2bc7c0f902355e3601780330a215e2e42b882d08b5532617e840b2992565abc4c711292d30de26f8c36af0f05b4b9b53f58b4e4fd23c7c7db0f1d50ae0b69725288a50aabc2d0b51d215e0e26f9684af0347142e3577f8a224f9408a809d03415df63aa82ef10d61c9c23546a588ae1c1c2d284b90ce20fec3f8889321aa1a9426149ef8e1e27babbdccd10a210e9e1f2826b074d5de645088c2ad371a74b4d5577aaee4f92bbbc381024604bc0b248278a12219441357758b4e1a4c44957738ab60592a3ac4f328e95dc6227976f822a1442b5dd6bb2e495db6409856f0c963e5abb5c54d1cb54fd63918f968bd70af49fa85eaa853085ca1441ef85f207babb4c6a10bf15d9e1318892aecb1d5444188891f2e50d432683aaa5c711c497188c2aec7052cb38575189725d420f7c27303dd5d8601c803505495b0627a816d09725b049b1575daa8e5d742ea49eba76251544f5975f888e5d72a3bc71928ed5d762558460aeb700940bb546f87ce0fc45e553658e2251ba7bac7531eea4d92bacc0e905b5530e38d94c2aeaf01dc03882daaeab12dc263575381d202c2ba8d3e72e495d3e2a68e62ae9b49fc91581bb23c95d2ea1197372e9350043f4574784ba0b6a89cd139038a47b28f9d1f3038a44faba2d13523d2071494d5743821259ca222c44509795d062149217a42e06bc0d59174ae7f5b1494791e7038a44cab62d6c5242606cc880573da45a4a3c0dd91e6a47f48fc0d29146ae77465c8d681c521cd5ce6860909b038a42b281ec3d720795cde27a857d2e6b12ec2b857338afa3b22921d24324ed5cc6039807107295bdeb7b8cab06e2342ab7bc3752ded491698081a92489490e92181a925fd5cbe74586031d2d5cb63058e9aae57169c392821f2d615c8638384572e425c9627a9724ae532214b93c3fb0fe242d2b92c4b90add5c8e411888eae4355ec2e3571face604cc0918336ae3b09741ca571b840e00a2b8cc44508c15c5e20a83b88bb359542ec570b88861182b81d70b2e062e3ab84d709195a0dc4686571582ba0492966c3cf25995c4e1298230ae23180474f570f82b204d2b86c25f05c95c2e16982c718315c261bd837518655c1e27a856eae0b15346425703859e2c32b80c56502b2058c1b556ff87da0fc45dc56fd8d2611c497185eeadf7008428056f98ea613d446256f786f630c2b7ac39506715bce2ed959f04195bc645085eeaddf1a0c36256eda7a62012b75c77f0eea38eab74d2c3018e02541de56e7a9ee04e40a98336adcb1a6c16382650ca15b8e33a87010b815b8601c806d006e01ac9d28332adbf009c22596cc83df080c0f756dd85ee4c8a328c4bb0ca2508ab6dc68304ea0a9ab6cd5512646083ab6bc3cf058e09947d756d5a9961984b6156d384ea1a0c95656d184ea5602b3dc6990b0e02ecb3d8764ad570bf41de52c589724b12b0ec66d0c025874b5556cf9f5e1f94473545789d6515ab55c601101d55a617583c92ad153862c194e0a93b1a6ca4e562785fa5aaaab1c62b2ac5525e3ac94968bd3169c2f4553d8482589a191c15b064500060218000aa17053ca8552e38afa4b8a970c71925c151f6393947ca01f1d64807501b8096406a923c045248d23ae3aa88eaa73b1c0c9ce54a384c254f2934c7272945221e2bf88869e9313d47a452598e0e49628d7d269235d235e32a88d6ad9b1a84ad04fff808e3ffab15c1492c5527ae2d689ea814b0344052560d84765832aadc2452ab5078e2b981e2a8cb15fca3247a38b521e8a0f2c5ab03c91e862d587a0ad9712a42b244418b5211023e4c5a90f915ad607496b4accf096cb33569d84b65a72a92c25b2a4958ce12c9632ac83054cb20566584c25992b64c4a908c153ae11d94eaac231954b08554d82b65532a9ac3832a69230e34988c2aaff1a04abf40bd819602f2a74c25729d153de0ab94f6a89b19bca2654818b0e5202456c755115922ae12e88aaad8f12a4ae853b18e224ec27f5c4a11fd50d2632b8348a0ff079c83f505f8072417ab62c1ab035e45b2b61c40b2b015a4e17d9692ad83205c3c9856ead7f059c99150038296400a9fec57d27f95af6b2a85f6ad7751141d456b9a65a1d92b5bc179030203caa29c25d28a55ad612b829b05c95ace12b820cad632314400834cad5f126406e878cad5b12b42b256aba6460b6ab33c4ab2ccd5aa603d8075053653a400f80b0ad4f01ec03c93cb004604dab52c03f028a1e72a4ac20d292a083a0ffc1dd03fd5a8e38685d4ad4303948e6569f8ab21512a84c4ab2a115a762e78210ad371a0c36156998ca61984153569781d602c29c4c25f27115a56078825f0d7a0b7a90bd2170366440a83dd07b04615a4e17c8028ad2303c416f568f804e083ab46c67b0972130a7ffc1551ffd4e5e3ac9396ad174c8c9da968982ea05cc421568781c602fab42c4b709855a0e2a287f90a7d5a062d885af0dde14fc6f7c4a1090137966f78de50afa39226f7c5830af237ba15fc68f057d59fe2d38689281159f605d915aacf759ec0e655658cda5592b3dc7c511e559e634e85f6acef1b943a152cd83f6) (q (ReplayFast.packedGroup 6 0x774a9e4a7594ea1b94821853e94eb145401d93450082011c395906920ce1bd43a1853b09fa4e2499f952d2686123496f823b2ce1209e2128437263a055c90c84312662068c3fac18b24a907d686a84572aed027e3bf872b013e0cfc1c7986d195e619474087531ae60f6c5ca83c103ea0ba437e83750e36062c0cb8dcd0972209c33f8f751d261a043fa85a71f323a7c30a957f205e163c2cc81a90e624ca23fac4b90ea60ba437e83750e3655cca6193d10fea20fc42e88d3110607c418d8ec90ae629d4bcd873894eb1524283985083eb13d4740409f8efe32bc174986d1ae661943c1872b067e0e3c38d8e811f3a13d46e688271d261a0404f97b91c0e1a047408dcd09ea3e7465782e90dfa1b9cb5e8e9f2892220cb99409fb0da35cc7408dcd097213d47ce82e915e61bf41ba871b067e2e541e7867f202e4f44a61957303e207d442088830fea5c94764831b02ce0464b8b86e70bb6113cb2a93e509864c5c04f8a74b0ef1b9cbdc5875882a0efac0bd44b07aa07ecc0b88e0b0e713dc2ba90f6b0e30e84b02586f8aea51b22eac6812ffe18542ea586d8efe1de44038e3cb0bb12e444947cd84761f32a55c707295560e638f9838a90f1c1ca4357f38e3a5fca86ac70721a9531633c94c4ac6707acb1948958cf253140fd8894a927051ca8e4c1197f630442388be490270bbc40980b8a8fb16243b448078efe201a974c79510e1201e974985d30da613c723837530820fe427986fd0e360bbca49834f0b4e201c739886f28fa4e12c36d2e930bd61ae3c18e5ab0bb1de49748e80a9270bbc3aa84f3025261729b3c21f183d209e37e8826a5d313d437e871b0755209e2d2882708ae19dc9744f9789ea524c3af863d0c7e3e5c4419366b0d313d41d558678d523feac32c7831d49618e3e381cab0c31624c2d585f8f0639e2c2ec6df069d51f62b9947ca7c719f49f1585b881a1db2c29c07930a5176683f85d899a33344263585989ea13cc724585780da00e401b806b072a0ccac2ac6150bad4e0e25b9382b0a701c427758518986136c2d043ab87f20eaa05cc2ef0171613e2c4908ab09b09ac1d1584b8b4215142508ef68887110c2315843a6e65004c2158498252384ac23c67116995e9633d97a4b08b169433b87550d3209ac44958438ae2193c460515da2ba1d92befd83b0af65f7ac20c1291c8d51962bf94650ad960fe26f8dd68f9b07743e68200a5d3209439892e8b07b52046f6583b8d2e15ec3b258398d2e16043b2583781ba1e62c1ac69930690a76149829d0cd160d634b8be4b067169ca98880eb0632284407582f8c361a7423e85f6b05b15242d048278b4a115c413582b88d2134ac14c153026d609e05d94a6a9ab0dcca6a5825a81e42ee2bc90bb10d1608e13a82daae371c44b8d582184d650b2c0fc26b303b19d4a16429184ca0b24148581b8d3a18542fb57898c2a21daa07c71b0a9a15e4a07576d85ee5e221d5c2ef0ea605b4c09976d0755606634186c0a85b50b41d153e3879a4f8ca16d42d0ebd5ffe34e97fe8c9715e432558178fee0c62aecc4030b4e5762ba8c67f2ea11f0e3e188e099f3153467c4813843e204c401834ca5c312ec970549391c2236c7cb941329256056aac813aade35bc443648cb84ca232abffc6812ffd5ff613597fcabb3087ca4e541989e650621d5d5d90755192e1fc82ef0eaa13d40b698130ae211ae327864b08d62302c09c3f905de05b4bb25811a0be0da2c07c26d1f5d60362009568b01741ec1b458098afe4574a6c58079f2e220c2b458058cee52ac86a81f10bfe5a643605803a65e223ac00c1b322dd4f9e9f39736afff185436057fd8d3612dca0448e782da4d8c40b94350f26239cbfd57a389765e8abfdc75f0c7e5c1abfcc66105555fde340937eafeb1a0c15557f38d2217ba970c47125c15fc623284b2a96f4cbca5b579b8bfe5e6c284575d901221c2a02c5a70d265012b8dd75d2e355fbe1f388deafdb1fa4a1157eba6e619341c8545184ca0b1ca285797a7a65e5abf4c8e90fbd5f9e01c80370675481693d92050356456ab94d7292e49534e16394d2ad7b1a74b5e54078b4e1a5410f9406aecf1fc41fd85a50cee5d9c85a57718d0a5dc2b5ec6152d7a4dfaa15c3e728555f96aba8467094e1afabf1c25d27995f862bd8294afab1d549b997d4afbf4cb487b57dd894a1512a9bc0752a6d5f6e1ec96d4afb30f8479657d782da09acbe857d58c9a2312ab7c3e72add5f4eba49422ae635cc4ba357d1ae6e15f4be6974b2f9f222421687c727215f3625d816d07ce15f44f157cb894e119abe4c16d2e495f1e13a96c2aae71c6cab957c585ea048c1c08336af871a842fb57c18952119a9c1d3832d095b0613483c507ce5b02baec03b0072176ab8dd71b2eb9496627a9258a52f01840145293a1724a5c25f9292a8ef13cca3b57bf8d365e923c7c78f044152fe2d386930976224a9bec5a7297d17569be85d4af7b180c6e057718416551cbb89364af77012c804853b02255ee620a94d0af6f055ca1257b5969e0b1c5ee57a185de1c0cbd057b38e1e0bdc8079320a4230f7490857b18e061d3c27993f48c9b193436d83a2af4313ccbd057af8a3a3e5ab79c70d2de54c8617b9320af5b115cb4257ababd6418abd4c4952ce15dfe22b977eaf4f1b9c3a457a5896e224abd1c69b1125) (ReplayFast.packedGroup 6 0x422c2b981cd1e5a0f84c2787110dce2c246f583dd0a96354c45a96e92dba41942a74b09b09e2c246f08d81086251b2584d84f08df19d4218846f096b4b2414a446f9c2251b46c841cd91d6422c2b98f2d07c21a7cc27816b18121c4438786e70dc611bc45a83d92dd212d40e68e451bd6300c6788b79017604a41e9910329be44d20e6c3d9181205ac33a874f0b4a1c3c37b86e710a612ec0e68167077a098c5848bef2dca2d92584c74f052a22143c997a311ca2c241e992c690a737845ac83d328da360225ac6832dba4ed40b39065096a153c0e68dd51bc2334c86e9706839b214c44487c7039a072c05d8bf902522eda429c2950ae213dc708454f8d06391470e8deb180633c405d81291b565f9422b910688df23ac79683e102d6302438786f708de37ac6a983cd16f20f742a543cd8cea1d3c2d283cd1b5612dc3af88e31f0a300a2a5ce1d0a9620c44708675078e1d7a2a5c6830cea1d3c2d28c031b561a6c13584b7300a0e4416297ec88df23ac84585731e5a0f84604816b0cea1d3c2d2870f0dee11bc69d8d2d17920a5425d96e50d36221459e868307ba5d9c68e446f88de37546a18be288df05b425d83c727310bc6bb2857082d71c3c73e816b1ade05b460d826b1c7213d4ae697d11c0505ae3878e7d11d63a24753984f0e1e306cae688eb1d123a9c71c8aeb15ce1a8c60486f71cbe15e4796840b1a1604a470180bb01fe153c2a5816b039e1efca008ba882d71a6c05d875315d62b9c2d2830703ae0f646e486771d922b4c9a196e5110a136c0f8832b27a654f416040ff817604a4393857909ea1d4c2d29259281621b443488711d9a500446287c727fa529cb9b80ff05e2073c06d848d08de05ac3c3885309d1192e393864aab9b23ac3878e892fb23a9a744c70f11d61bdc60486a315ce2bac71c8e891cfa15fca968dc8aaef1c843b2557389ea115c288553d858a0b1c5c886832d321b12a96c4b909ea19dc22b87510b4a4d0c7649259110a220c1fd87f11126218486a84c709861a4428882470936035c0a593469d131c3c7448b9104ca306a744c70f1d12306a817c4572aee521a744c70f04d635bcb6e816707ae23ac3418e391cfa13d432786490ea230242bf8571110a5d9c6e4480d8fa62032738d6f10a5523ae475877511d61c3c3bd8ea09a531c8c97148eb8e1e23ac60d870f11d63a843878e391b92380c26f8e7d15a734a4b9948eb8e1e2b4c6c888eb1c3939a6a9b8d6781e213ba475c70f1c6612e46ea868d09be2fbc2be8c090cea1d3c2d2870f0dee1b9c9fe884928024dcc3c883910ada23ac3af826302ce34ec1e083bc95ab15e48d34ad39ace2b545698c090cea1c3c6f58dab0d1a137c25b84572d0a210441f8831108e43542ff86011ce24e14be1857330552b56569870f1ced2b4e60486750e1e0c1c37b84f50f022b4c56a8dc308ae39a444288830f260fec3f8886111ca521c86a968d27ca1444284875f093a091c06b814b051a57ea734cba91bf9393e1e98b929c4b508c7024df3a1aa3ac43af4d678e1e3a9c3c08ea29ac713d4bbf4cb588ae4354353968c98131c446b1870f1cd21c443878d63196a30246b2c7751d21302638787111ac637cc65a870f0e22358c71284bb0f023a2434f8f2d21160f842b98295110a1e4c9e98ecd11ca613c7278c091ac632d4388870f0dee1a6c05d84d908d211c474185fd042e0b04161842f2971358e3bf8cb49ac31ae43344d59afa62ea26a7c8851d9a529a6a1c26b078e239a69bc6c5095e18d2694d1b327f922de2bb96b9116d32d6388870f1d1e389c65a8e931bea34a467d8c0b2fb6357469b826b07fa15cc2c48e511cd613cc25d816d2f0e5d2cbe789e29a531c44713870f1d1e32d47498df50dee1c6c6058e6b01761a6c20184bb0afa0dd469b85891ca21534934812910da21c44338ecd1012234c26c83511a521ce269bd08b0f063a2a694c21708d217fc2f385fb1d0932d6388870f0ef23a3a61fc5871be927a630486011d1d279e6b289e70f0235824f3cc3f1ab235944f389e9205e359c9e88d62987f35946b18d65187e1dd46b34c3f9aca19d469b8703211615cc2c68d290f2623943af952d07a232d4a5d8c3e9a5334dcc278d431a9e34a427990f6a7a31c349e8552d9aca1e046b087751ace3cb419f840ca987188c36354398506131a9e8c69f26094d1eae68610a6873b24abd9486a67f128c241531786ea0d3a982c6810c4659247d985d30d7e50e43a24f8f8d063e3a97bc0ed05c94b7e084809302ed4376444812930c5358e3bf8d62a08712bcb26502f8eea35927ccc2c50d893c36174870b118929d62ac984a904f09440f693ca8feb3b3426c432b84763c3218fc827084a10dc98e8431266210e4982906920ce29d4195831f0a7648640d181ab1f32495229dd55902650c7e2128431266210dc98e8439260a29d419392df063e0cac183819d2396067c86e80d30fea051c017906920ce03e40d1811b24321ed41ae9559026a1bd497b853b0a62010411d933f268a123c3cf4a7584ba06741c6839714ea437414f975894eb062c53a4f99a46645fa7bac73f0a621bd253ac0d3067e472c834906724aa068c90c835706ba4bdc53a873f0dea5564298813494eb1cac0a3802f04ba41a483393452bde4cf453a813500465564386873d208608449a3933f25be))))) (q (q (q (ReplayFast.packedGroup 6 0xaec6e188831112200c3e38e3386a210cc0e74dc39c6639dc7648dc286071fac3f788030f8a0d4421b81ce8583102c18142bb8582192415d4dfd817637f2b9acdfd299235a47518c1507e2162473b80bb0d3638cc3b6938508163a54682821f1d421c0c5d4888527a60b0c1608641085e152aa64ce77182a37f4a1484f51c6550a61f3857d0f7e12ec135816d2f9a15c421697971109491e34a94289813302447843038ec20c0c4428ecd194a39646fe876d0ed6510c60a85730d0e3a5473b8471017612ec26c4ca58b121db25c5c4bb30e646cc26c4811834a45fa181c3031ad220440b68e769023204475143039d460c0c0b38811ae6a1db2181c303182a2e2c3f9877129923a543308d05046e087c1df83eb05ee32941c78810971730546fe858907e202ec84e8b8b05ba0b1c8ad88b1248d5cd62b985891cb239dc6fe84f72e695e465bc88f0aeff0bac382942caecf1c7c2c28764aecb17fc4614e118e463842b9bc71d0ec95cbe11685fc90271c9440952f589ea4bd2b7fc57d0ad94d8e135942308a64d8ab7ac0d72ec559d62d785ad0c69559e7589486a9d7238c1fd94c4a95719dc380875ea93b169433b84b70f9550be2fe85f908925962a14c3f70172087c22982bca80f09841c953ef84b6083a181c30304f20efa99dc0ff06760cdc12c93cca41b459c0d5920ca4d3099416394069d13504c474856d0ad6191c36a87649c231a4c9f74c0987f6521a56dc08d005123ae45097f291a710042c3876490cf03fc01c803706711ce607f95670242543c9c045d981fe01b401c803700d65bd22a7c6a12f8617642fc416b900e279a07fc73901fe38446f640ff9c2203fcc2f816a81ff153c47580ff116a3552387d4431e5a3a5a2a7c16b0a9e1c3c4758c09060e617c79683e1100e1d542a684f30b4a422c602857301761a6c13588d31b5a19dc25b964d293a0e4444787e929564354a17824729d51ce670888eb01fe153c38784f302d615346048739211615cc5db886711a63a246df4867981205ac2a788eb0e1e03fc7088739211615cc5db8d828e731ce43c18dfe8e7315e4279854d11a6219c39c48d38d2659d2433c4bb0d42510ca6583e10f0635ac60b816d04d61efc21889e28e731e0c74b40ff82d61dfc0b5854f0e1e153460486f70f065bfc39c884d15ae37fc56d8c1701fe39e239cc8eb2dfe153c0b58c090d3e422c2b99269176e332c0b5837511d6422c2b9869f02d61c3c38c854f0a9a302437b8129281621c4433880911a60d4439c82170bfe180c2fc8dbea4d35bfc2a7870f09e605ac38c854d0a2a302437b8ded180a33ccc2092690d360dd443888672cea20244698e7306a250a439c52ada55a08d2388c7170e363402387c16b0e1e3844c35816b0a9e1c3c70888eb1812422c2b98e47176e3682387c16b0efe23acbb297370a9e05ac388870f0f06613c2c48d072eb237fc9c283eb1d2e5cbc31780bb06f2617c812842f0afa0f5c99d576591d605acbb2877f0f06613c60b57658efe2feaba5d74b19d15d6668388071ad55d2e4038d48ae6f05ac3bf9736a9d70774a8c94ea86570104195573782d623ac3c197371bc6613c6ff573791d65cdc20583e10a9e5d64ba58e46aeb305ac3c1854f11d6613c60b8d6b04d639e427a97cd0afa10c43df574b89ea3524beb8bfaad731d54b5c57379c2223ac3b685890ae63cb460485a517f6391c72d8de30ea619b4b4c8d492f222dc4b72c3f12dc95ca669198731a65153e708854eade313dc0b68570ad0b5a142b856b98afa5a660b684bb079a20544429391a72252f22a7cbf10a9e34f41fe826b11d65a64c27908b1c3e384c2b9816d2a0a375cbe684bb0f7e15c421697d2a7231b742b847bf82da12ec9c887bf28024dcc2b886dd2189153e70883d911d605ac388870f0dce2fc4b4c869f309e1dac45a8cdf0a9e375cb748375309202ec8819101085e10c487f97e321f55a660b587831c695a1644487c703a123ae47596851c7a1c3cb75568582d61dfcb424d4f81762ea42be8d4ead0b23ac70388eb181205ac740857d176e37325acc5a516b159363aa97fcac9307a413e53e789764f9a9b8c71926e157366b988071a1d54f62be8e80a873038ca0150dd8d061afa744ce8911d605ac3bf8dcc9d1338447448d9321ba347a9c1d2bf0f82464a86ec6a128fa3684a2184f31b5a2f6c1f097d71b053a26475816b1c2237346c986a11b5a51f46d094cb1996360ca0792d1175138463bf816a9b03161c6f64d438afe161470442cd859a1e7a5f7c21f18092f8ec1f8d92976f3b2492c88850e622de61fd90d496b319e47c24b0982ce5052475c77902d5214e34e8c168a9715f425a41cd8c9e50e20b5c16b0eea07343878e7f0a961c3c0e68d711c7630240b5867511d61bdc429875f07820f4c5c9868304ea5b740b38dcb09725ca2429c1cd0e1e38ec46d9413175238122a5c1cd181205ac33a870f0dee0f1c2a58e7f0ebe5e7c46d454b8eea05aa237c45727050f3613597a2839b23ac0b5870f0dee613c84585730a9607344298dea839b1bdc3878c0911d605ac8458573039a613c23783cc8a9f4194a7b81392c8201dcb6c8332879b1bdc3878c0911d605ac2a5984f0dce39145bc83d3079a354c45a83d92dd2300c67880bb058e04a48ac91032eae04e22a5c6f70e1e3024475816b0d3e) (ReplayFast.packedGroup 6 0x198c37885ad0caa16ccadd8257041e41241b2968b08255bfe25d96feaf7b10dc80c55bbab760c6c32d865530f6096cbe7566f8cb61954be755bbab760c6c37187450072585432d85ad0caa16cc371862b0c5a4fbcae986c500fa2adca8955bbab761b8c3a355bb863600e4b0a86e313ae2342376c6e30bfe56ec3a286eca8c73f042dd90049e3716b42d9803904ae518c1074e258b5e16c429b84828fbf3efc2dd8fe68ddb16b4c3e85ad0b5e1bb4be18e9c8ddb56ecc4095130b5e5ef4b0a85ff0636196c37886550dc61bb4a888f5f04ae0cdc0a994570d7d1bb6bf285af1e3656ec37885ad0dc61bb419a8fc707a25e8a376d5bb31020c6c37886e3310e56ecc4086030b5e0b14bde96150cb6198c33286f10b5a19541ec97a32d165a24b3783bf07c23074b6b82650fbe1bb471257e5ab76180cb0a86f10dc607c4bf2984b0b5e5ef432d86630de216b432a97a303f65a2c5c957e583e23c6cadd98810c06544cb0a831b0de21b8c6b883c72fca621ec4283df033a0ce2c42c6f105ae4124a2757e583e216bcbde86650de216b432a86e3066a4064bd181fb2c022e4c08097e5055962062ff831b30f7196c32a86c0af7b2b3c3018aeeae235ef46e555bb8bfe0c6c32d86552b761b02b37cb930c062e22addd71104ba3c6c2ff831b0cb61bbc2d686550b5e16c435f988130f65f0cb378e9d28ae13ac2408e0502c6055c2318dcb0a865bacadd8e60b1035c442d6987d8b5e5f0c748587b95a2180c57858659c62180c71d57118bfe578618d865b0caa1afc2cc8fe09e3717fc18d865b0b5a19542d786e31d262be457a8e9f0c063a9c35f86c113ae1d14a2f80f11e35544e2d785b32b7a544aa39d5e11f191ff6332865505520b5c8244503ae223a4a1cece9303f62e5218dc39d0f020e74a3985af0b5a61ec317874104c2617c1c19327091212bc255988100de585c39595c50bfe0dbc71e831b30fa41ca18dc65b0cc61bc432a8e3d195e1c1cc32968b1ae637341e182eb08ae435444c87fd20e20c6c08a8502b0cb61945ca45038e0e16bc74f8af72bfe196c33186f10b461954b458d731b9a1d54175845721aa138c7e68f2f111e07e40a5850310461c8cb384ecfa0f241b425f8eceb1073ad47ae84bf1ead62061ce85ad30ff1e04749587b873a16b4bcb87811d2661ec7f096c720ee38f4c3ec4571b9961ee2d79710b0f30bac1e58318b0e33c842839004b0cb0b9416981fb1f815f660fd8fd4a8e75f642d785ad0c5e1b8ca3958638f023732c2fc5ad0b5e60ae03a80730c6559862d785b12cc15ff60bf83bcafb35f64bcb4f5f8b5a16cc14c845584ae083a1ced82b073a16b42d786e31ebe1154317439db0565ff4654839d1ada1bc4371984b87b20cd2c15d7fd305632a2bfecae1073a35b4572865b0cc61bc432a83072ffa578cc02984b2d1660142d68e8d171e07ec2b08e372ba23f34c28c4571b8d612e570839d1ada2b9432d86630de219547f085ff2d1616b47468b8f043a3062bfec39d1ada16b474686f10caa16bc3718f5f0bfe18bc3a384b1225a573c60c821d171e3cf4991439d8b5a16bc371839d1ebe18bca39c7470962166cae74f5f8dc61d14c02445584b63d7a1ced7ed0b5a3a342d78e9928e60e74bfe8ca8873b16b474697ed06de1154162984b171e3a9418394732c2209745728ae10dde1bc42d985b1015a00a40c48f7b30a2066c089839d067a40d2c28c5ad1d1a19d4bf683e72efd51ce22a9805070651cac25c2eb0e1209a40fd8faf045e0c62a39c5ad1d1a16bc74c94730c0a181c65482eb300a22ac1b797ed07322b7c5718ea507be09fc33a85ff0e12065c0c5875f0f8623843fb9081307e5b1c7f0583f9f523b2c7c080d3028e61c2a39cca90b5a3a3438497ed1d4a19d46e38df31c6d11562d68e8d0b5e3a6422a94730c5e0b04301983ea8e711542d68e8d0706585c6549473171e0c0c60c54738cca1954a3958498af251b2c1fc5ad1d1a199432a982b2bc632a47ea81fb28e62e3ac15c383300b0b043bf8ea488ab5fb42d68e8d0b5e3a6422a97fd87060b04301862f20b15fb61e38ea488ab16b474686650caa578c65482a7078611545c757e5815a210abf1c747096244b2bedd0290581586608496189ebf3d7c31957d98dc61d1280ed01d200210cc7d257d78b5e16c405d8471090e3c1abe9c40b19495f462d685b11f7a1d04b2f95d4af9f1b14be6c4af2ce95f0ebe1877f1d3d5f0e301877f1d255e8e6568c9b0c06328abcec7811c6d5e6e32c86610d815e5eb9a98651d4d5cd63c08e58addb59bc57a54ad81fe5f9ca5653e78b4e1a4c9f3567b81da5d1aa2cc4ad28b108b6013822d090159be3bf8aeeac7f1de43ba8ae88f871f0c3af54c986520e32a38c62b0c5a01f2a33c0bb12914fe6350979ca7e318642fb4ed1807258fa751c25327953a8639083ef0bb9151e023804b0a8d3a5651f8a3d005139de105912c8a9f1c3430b854e9cb31dfc1604dfd881259ea6e1c345044935a60809466914b012cb3740b98d360bbc1f18727043e384444e88a526e61e5440480b927f24fc2682c3532dda0b0a60aced11c211e5e0ab94da860758bc3cb96d685833a843ba8c152e6a396475194c91ad20b04682812928e239dc2bc8dc31bfa0c0a6e1cea3299235a41608d05043e3a540f1938486070fc41608d050606)) (q (ReplayFast.packedGroup 6 0xd433286f102060ef4a5180ad0242210a141c19903060c6c32d8655050625047a586c09283066401a86ed0636196c37885ad0caa16cc371905907a20f1c1e98941067653a436049418cb6198c3788655188e26b4b458b248507066401a81830636196c33286f10caa09844a08d372b020ef4141835b070618ac7b486c501d63cfc4ef83d113593da63a0831b0c560e1c13080350dde16bc074923313be4ebc56889730a862934beb8a869a6f060c13081990636196c32a83c11a6e18ac79f86c51e9703a414f97469e7f060c1c38383033200d437685ad01d6277ca2e89ad14de1c2433a8df3145134de4a0818307b257924a0c941033e06624a0c18303320c6c141862b128203a479f49418306585c0cc80350636196c3328655054e1b14a5180eb1ffa277c4a082c712e50a0e130865b0de216b432a85b30dc65794be6833b29d21b120ccc6ed03320a0c69b85ad1e965bac1e390129a6f066414193c50dda16bc6b98c1f07ca3da4b338d369ed3104c8354d37833235cc2d985ad03060a0c69b837f278a083c18d8327183e0f9432a866505560e0457c8f1b065a12c42098f68a78b060c0cc82831a6e0dfc37685ad0b5e4f14a2794fd1faa18d4be684ab2ef22e546b98dcd078a5ef6763903b097e411abbcd4a31d8e40ec82384bf2bdb1dfc6e554a3878e0f4c5a04fd59db23f5482c828d172a0f1c5a0544fa78a060c18d944f0cb619542d786e32d8e528cac8c5990d7d513ea27950b8b5a16c4232544f83320a0c69b818307020dfc376831b289e5f3479d909320ee141c5379461adda515aa27c199050634dc0c1837f0636196c2d686550b5e1b1435f863500ea5d1a9e2c199050634dc332865507ba0ab2809c7030efe3a446e58f8b8cea37ca7b4d0632bd65bac71e4f4b9ae61dfc6b84d3783061bb418d86650de21954af195e51a6e0aa43fe942502ae104c1b64d3787be34dc1ce428386361bb40c181992c2e0e141c182832bc23cfe0c183830dda0c6c37786550b5e1d04a1c8047009626b456889731402150cb178a4d150e5de440a494183060e0c376831b0caa25041ef8b95287234de58890588507196c3328655050634dc15483df172a2c447fe86c5087203bc7d04d378b5a0b645868b85172a2c945a083e504d619d4588977e8507032403a872b0d461bc437485af0dc609fc1ef839d07a641647e38ec70e8200c4144904d1ffa03b407180f11f423bec8239049029e00f424c8fdf047659c4a8585150996406c820419983061bb418d86650de20a0c69b806900c23da4b0b8f3f2d120ef41df835b1f16066421c81a31e953e2e03080690dde1bc437486e301c606748094f3f83060c6c69b806900c21bbc33286f11f16038c16c8f3f289e0ef27c5c65b0caa51827b4c0750cca16b432a85af2bda0cc476c8f691f160b649e24f8b8cca3cfc9904f6980e6196c2d686550b6609fc1078fd50512564480a4d3783061bb418d8f6904fe5d1c7c58d37058e581a69bc65b0b5a19542d7901504c234dab03cc1f0efe30727c5c18304fe5d1c376831b0b5a585c1c183871f1625bc4b98c0d175e51c4bec4f8b83060e1c1c286ed063616b41638f8b202a18aca2e55bb92de25ccb444f8b83060e0c376831b0caa087416389ad287240527b4c1830636199432a8f69007201ac49e82ad05520f5c01594249ed30a0c0c186ed0636199437886551f16250479f83bf26420d6c7b494392bc93e2e0c18f8b07065b74b448af195f21dfc5784f8b87b658427b4cf6903463e2aa1cc3872ac53fde75c8f9505123e32141cff704fe060c33286f128720ef40b98175252e0a0cba38eb91f420a2c7ca428382e605d494b827f03061bb418d86f10dc659ecb03987b05064e8a94bc5b30b6201a494b54399fee060c376831b0cca1bc41ec95bb02fa0efc1ad960700d20184a1c560784fe59ec0af85ad0caa61ec13095e50c56558ca2e89ad043a25caaddc18307b2578c13f86ed06361bbc33286f10caa3ef475c8f8d2bca0a247ca802b2e8e038c0309689289f0efc7fc835b033a044a7fbc1830dda0c6c32d86650de219547fb83db07b2250449e8f3f077e0d6ca1c8fbd1e863dacaf281b7070e51c477380e501c61b12a1cc6ef0de21ba4371818f0f82404a7fbcff70de21994bfe4ff78de219941de81830dda19547de82831edf0ab479fc941127a5a22141c5ad0b5e00e4b0b968900ce0cc20c1c28303063fda771cf3f1dc606ac7b545a384aa08c20cccf6f1ee60a2475b41838506060c0cc8f9b08563e820ccc4312f79060e0c183db063662140c1d5bb2c2a1bc437185a307be219c19c8183024206647fc9439289d40c612890488b473ab4a8982832c2a1bb42d685af0dc6168cb0382db29ca01d40748ff9026240c431a87470b1a3794815d02b086e3ee2b03c25f20633ef421b90309d5b01b403482da8b47585437883b12d120d940349402850716bc2d997e52b7a0a0a1cec5ad172a32bc6b983c5073a3f1a141d7e501da56ecb0a86ed0636196c33186650de219541b282830b46104c16d96072d15168e076817d2c4e104a141c3e1058a199437885a30b5e01b416b825f08263ab47ea9689077a4c840c9818f1db257245928ca3195e32445d7867d05061a543288c6ab0975a241de57e58636196c32a859d0d895f3e32d86550d8956ee01c96150cb6) (q (ReplayFast.packedGroup 6 0xe7478f979c8a3316b47468ae515c216bc74c81830b6608cc37886e90dc61f7c30185e705823f8475e85610ab203c4074901b1d9e371a271c6f10dc6040c14197971fc2158437485af0ab2406c0c185b304ba08cc2d68781073a1a9c2cc8fed1f9e41e483885e70b763a1a1cec28303061b8c081825d150602ac82c88ab073a03c41ee82e4873b3b6483b908d097e3732081c2830dc6040c3a1979682070a0c1ce84390b5a040c746859b05950e762d6901528c661fc74642cba8e63ef2081c4390d5a1aa4846859f1f7902ae14181830cca1bc432a86e3078202ac19d838f15060194036825d054e155408140ab8caa0f0433280ab04ba0a9c03280370aaa040c1c4979682070f04588839c8157056c01b828303060e34081806102424a5c05582cb01ca06147fc42cb878200dc03085550caa199494b80ab055a0b2c7fc82dd2d6d0b2e32a866507820ab42d680e30dda3f54b81946282070a0c0c186e307821bc4a7c815b071a3f8401b810315f23af2081c3c10cca19541e983c705962804a51810305590b2e33286f10caa0ef40c08f6e8507060c2d685af04c241ac3a082cb2b8a56d4993985f283a1224257838d0506138c19688f7060e199432a819b055a0b9428c842f201914662d781830b6608cc3328655055a0b9428c8905085e402a482d5ff085e06447e08ec11f2a035c146814f065523de13082cb30be56d42d685af264e12bc0c1838d0506138c1968bbb0caa17fc332904703363c7c15686ad05ca3ff245fd8631b8d138e835828304c2060c16595b5071a0c1c2d685af264e12bc244806f2b8a617ca0e87410b6617fc37893a5041e2eec32d86630de2195427186af0f020f1cb458d6c8d5f413481d85071e51138e0f881830b5a16bc7528e931d3e343c33687070e4a17044478831113622fc855821b09c65ad454386ad198d138e2d78e9f0d1216b4749866d15ee09fcafc86650caa0aac1628dcd0d5e115c27190731e5e3b2c0a595fa850709840c182cb2b6a0e3418385ad0b5e4c9c25784892b8a617ca0e906b0e8216cc11985ff07820ca419388f705ca22ac13f8bbb1e3e24143c082831b993c7e7468ea51b8e3aae3838f8a920b16b43c08e931b9a115c83990712bf216b47498dcd09c6115c7f38f2f02960caa47bc2cb2b8a617c13095b5283a41ac0c1838d06520c9c2d685af264e12bc3a088f7120a331c3568a871775331e84390711e6a141c5ddd79d1c79241616595c530be0984ada941d20d616b42d79327095e1d0471b8a87120a421c83885071e692a1ec38900c920b0b2cae2985f04c256d4a0e906b0e8238dc2d68e8d2bf216bc993936d0bfe090c06e843929fa241479b8f2f1e6610fc22b95b10b223ce2482c2cb0b5a3a3457185af1d3241ac993936d09125714c2f82612b6a50743a0872b120a614483949058296141c7a095b92ce123de7e78fc11fa23f3478e86ad0a0e38da464cf212bde3dca2aac6650de2612a28cc6550cca0a9c7eb8fed1f7e3f7c3568287171d0b2e83587410e5616bc0c185b304c208cc2ff86a30596539c2aa81830dde16b42d78047008a012c48289d315722b442a18a4d150e11c475590791fd23c1c83e8f590932086c06885192d4a331c47b87010f09155616594e720d618ac35187410b5e060c2d9826104661b8c2aa8ff11fda2eec7828f911192056ca6484311fbd232639585ad0b623c7cb2f8fe70a0e57bc4648f71086212fc7ef81871d7d2eee7f6803b006a289c7f384bf1d7d15567d28bbb059641ac315874104c217fc0c185ad0b621b8c4b78f052cbe15545f94bbb8596539c835862b04c2060c32d86650de2056c9de94c92ba610545dd8b0d183e0edc1e98bcd07c640d27d2c2cb04c2060c33286f12b9601c407695e1299210541db952f1f4a57ae2189034abc30b2c83587412b9603b42d781830bfe16b42d8965f2bb615562aa94fcab9716bc0c1906b0c56098432a93bd2ac6057cae595db9c62087c67055cb8e8217fc2d685b129fa597c2aa54fdafa23c622aac4250aaa10548314555882a57aa165d06b0c561d0439585af030616cc13082330cb616b432a85b10d8a13b4231966129fa4ef416595cb2bb6087c67e89d119c2155466655db8b5a16c4835862b0cb6118c13086550d8a13b42d781830b6608cc3a0966129fa3a1c5678e310aaa3702ae5c5ad0b6241ac315865b08c6098432a86c509da16bc0c185b304661d04b3094fd181a25bc5ee8bf30aab51c422b815f200a0b3621c8fa8859757e47f88fd71fce3fa478f84950086052c2838bf30aaa0b2c1668878a9fb060c2d7804713a62b444b995db043e2a1c7f88f470a423fa2a73c5ad0b5e12bcaf8546182ae58e4b39544f87da2eea9e2c2610b5a16bc37193271e0a5f3a835c5af0b5a09840c1863500f20e52809cccd1b2a372c4038d209ed35314c0195689e9712c479fc25f2ce934de2d685af2e2236e2376cb85078a357a18dc5ad0b661152141cfcf1d7612fc7e641998cb61954a3086be83073cfc69b828315f206640c186ed0636196c2d686550b661b0435f825d29d251841c0815b195e3d2ca734f3f9a6e06640c1831b0de216b42d986e32bca3cfca74819b033e0cea79fc2612cdd34de1418af90332060c18d865b0caa5784a1c80e92b9526b61e883c7188d0a0e0cc819b0505250612e86c08207) (ReplayFast.packedGroup 6 0x16bc03a8c13047608f41208fcd200a41dc78d93269827032403a835b20ba0cfc02087d90b5a16bc3cc8e2520ee0cc4b0b87411f9a41cc0ee84992aba41c40728f0288db0cfc7f380410fb21ef401786f10dd216bc3718f57027e03dc09585151016401411e8c1320ea280403a80c91d9e406c3cc8f0320da0acc23694fa9403328c5008ed99e0606ac7d44ecf8de21ba42d786e300ea0324072901b1db21e62651ca011f52068c8e68f80982714542d785b10a3e1494839933f20d928062ca859720e641c424c98369017202c0d581b71f5224360bf8f80901b010412087988e67010401f8fe706ba3d5a172c11520761ccc12e8855013a19542188fa902be03b440695e3284a58447e682e5051a0c544869562901b03b40af90710de216b42d786e307060cec3178ca31da21a8c83684e70996202e7db8f028e67097443a903b0de210c47d4815f01da0e349d296e12e3a3b44399872b0e8241b483985530a2a148409c8f568e6716cc2d68259041e196c2d7848906fa41dca7393272ba641c47688ece86fb0664afe849101e22294836418f831e0cfc1a2834318263d5c82e800f002e05542068139082a15541ed984f05b9063e39980ed047e16bc2d88eff1f9a07747829077031e0df4406880b04fe1f5c16d822500f62802406c37d101a07f2782c25f0dc63c7403c806b00c63c14b3a4f1d86de16b42d78f1d225a3c7c35e8045009658548388f031e9a41b278ec36f1e3a3bfc7e681dd2bfe03b411f85ad0b5e1b8c03784af094a12c4838906d20e61d1c31786a31e663b2c79080d12be63c0a790c0410f3659c47a087db1e413cce020954f1de61f5cb388f411e4311c41124f1f84be03b42d686550b5e59d4ab1912c9e3b097c07685ad0caa16bc37184892cea44b43a386bd02c241c4246906d0096558a77fcf5f085640ea779c0d7019641c4781804527113b668388ecf891a41b274cc08b01920302712c4890332124469bce2520d9331e37886e31ebe0cdca88418f860e54447e68313031d1cce399872b1e7e12c439a90729947122479f960e98270cfc1a293b91ead063e1878f2f031e40ea5c4cf032be63b2a568c19320751cce39990768ee341d43b887630155274e384870517050af606680d91de5060e30186010581054e56881a3034a3b7a055c0ab0306513c1f880ab8156060c0a989d113a60f0415e8d0e8157054c0c18d0f0306054c05586e317121d145d7c77f1a192e260c185ad02a633f438086750bfe33846f98ccc857b0f1c2aa8cb882a7054c1e082bd0b5a2e2460686e301561d142ff8c1f17ba3aac5f94b89857a581a586c5ad0b5e1b8cbf18744846716bc2d9825104652b467a181b71dcd2a0e2ac81389283617cb8644e38b5e16cc12a823282a70af427189410156060c37886e315063d440a98d69066d054e0a98bae9507054c055901903061bc42d685af0b661b8c1a28fdf04664e7c12a833520b21d14bd14153830616bc2d98153046e3f7a0a9c0ab20320c1c0c185ad0b660d147a88a83026601dc0a982112c012a0e18380ab203216b42d785b30b620404b0095d70422416403d85e7090241024a0c941057a19943788c1f175e0f2c5e695bb0779250637882bd0cca25041de8a83078e2f32541c2bd183d250637180ab0de2061419b44e38b5e304c15ec1830b5e16cc11b82bd081e3f8c10f894109c640d41e38e9e89c716bc2d98183046e0af42078fe3043e0f0474f85af030616cc11b82bd081e3f8c10f8a8312810af633286f115a2138c1de8f5f057a087c2d785ad1d0e1bc433283bd01560f649918ca317120dc40fd8fc2857b1bc433284e3077a2b4416285af0b66060c11b80ab0dc63f6c1b883d926462c94651970904ca1a5415e87eb27e6203c2ff874489c716bc2d98183046e138c20a8fe289c7060c2d784e3043e2b3cb444ad18156060c5688b0d082a4074800959d05663bfa586c1830cca1bc4c3a4ad18b5e16cc0c182371fae16bc2d98183046e02ac21a8fda950716bc2d68e8704d60bbc380981c9283279c10f8bcc91ef573471e428397122cc410f8b0c81570a0c0c180ab0dc65b1cae887430fbf01e403d83948d5f3eb47c885e71f79066624b849d20e502ae3578183015606640ad94c8815702ac141865b0caa250228cc5af0b6656aa281c5af0b6212020ccc5af030616cc14186550156196c360825d04661abc7af86bf26f206642d685b10dc6146428187432f863a4474e88f70fbe28062f38905890241b228cc2830caa02ac32d86c10d7e03c412e818326f2066428c81632e3a58e4b1b802b14de210a28cc6e30e86146247bc5bb1fa2141c78e46ed9d963b542838eb28d5f140c0cc80ab0506060c32d85ad0caa16bc37186c10e86097469b971d279a056c28c97c31d22115c7d484310d5d14662d685af30ca38a2281c0ab0506196c32a959083330a0c2d781830b661954055865b0d8209741198ff50d7e4de4078907709c64ef479d81992126141caed8bf283330a0c32a865b0d8209740c186bf26f203c40b1945300560662271c9d315a2087c4b940ab8156578c193828309c64164bcb8fe10b3610c47de44e389c602ac01c95e3064e16b428195c730a23a32281d03b09c62b94bf685551ad9138e2d685af0f02140a1cec25d2d21040eaea8f1881570a0c2d680ab020609742718519300a)))) (q (q (ReplayFast.packedGroup 6 0x1ed43d481150b5a16cc6638213200a09fc0bd8ecb05460666213903a82f7020c06a80a08127061c7c0808b204205ec0a48115005e16b42d785b30b620c4c1888fcd2076331c10895d704260a8c802807b20ee09fc76580d52c06024c3d34187830e05fc7d44187811610dc810417b8b5a16bc11c824d049241dc80286bd095e18ca049d5391209023633b95788117022c7d4808d012502f615483de812710e4802408b811a4014111808b017a51e4077817d02f640ec765828b01aa028403f808101823c0a046c223017a1ec42d685b301263b2c01a808d29d2061c7e6903b062a05ec7d48147023603d407b8843008e3d5a049c2b1017a51e40498f030102028413f82870115024e15881990116088c05e87b1008a1eb404982cd1f52051ca91811b04fe03d47568842859b539c37886e302be167c9d1874328490ac604580f10446032c158419984460c1caf18fcd062a40ec0cc80d302fa3ea20ccc08b01e2088c05e94790332028404082b1a39a3c0a0ccc3072bc63f3404594e720ee091c158802f04fe07ec1ce86a3059a04f40b1907303321cc430942cd860e578c7e683152076022c12e827f29ce0e7435181fb20ee091c11182b1005e1954a12872b02fa3ea40a3861300560df2111c08b017a51e47c082231d960b9480282cd29ce0e6c83b42cd859a3ea405e8f8101f2022c3d8853302350e6e05e94791f02088c76582e507364012299c14b0b3e41ca172c0d505ca580a1cdc2cd1f520c1c2ff808b02be50942cf8fe0859b3e041118ecb011602f4a3c960504fe0b94802828784ba560a111cf81050e088a158c0410e6614647f34287856240141438ad101f202f43d8811b060e0c54af18fcc850f057c04580eb006a02f43e7814b027e41cc7ab84ad27663ffc7f382591f9a064c81d82872c190ac6045803501f202f43d8825d0562046c0a5813f20e63d5c2568ffe856316cc2d694e91f9a0c5456842239f523e04a8a81a51e05022e0459005059a022c80280bd0f9e088c7f3846d28f20e6c765819305610e6e172960312190b962d685b304fe0a24a878fcc811702f43e782231fce11b4a3c808b1e060b94765808107363ea4050827f06361dc47e6439b81163c0c0d8905d101606947ab97431f010b9612e80e905ca0a7c16d42e58b6616b4a748fcd04463f9c05e87cf0f6240ec18a960d04fe5d4c0468f8101f2046c0a3967b1f51022e05e87cf04463f9c23687b1008a1eb47e6839b1f52051c17280350116210c07a819f20760c5408d42e5805e088c7f380bd0f9e11b43d68fcd04760b94020839b1d9614cc81d88ab04fe062cc1f48ab81c65d1a3d6c04504ba02f4a3c85ad0b6600e4af1820f29d20c1c13f8ecb2a46580c09f8f812c323d5a1cdc0bd0f9e088c7f38fcd07363b2c3b8c197207614ce146960c8737064ca79839b207511b683885ad0b66037406880d701b640147818ecb1f52064ca7494f320763f341cdc27f2c190b96244839a817b02f4111c253209102f67f380bd1eae04fc1728041005e088c03a80c90f320e6c07280ef1db10e6e2d685af194641c2111cfe7017a3d5c09f82e5008200bc1119005140241d40dd81af1f023ea40be82b1885e40ea111c0bd10163d5a05ec2b10f5a055c2368a83200a02f41118ecb0ee23c0c060801d0265088e3d6853320ba11b454190051c4a122403780bd04ba055c158838d2e3a011c7f380410fb2045401786f10b5a16cca748fcd274a077411d88ab044651c483b85e720da128c250907320e2052c1cd87988ee31eb4299905d08da2a0c8028e250912055c158971d1fce010401780cb02721574839814b0ee1389605e825d28c102f62d785b100ea038c07880e91e0641c476580bd09962412541ca83019203540678b8895073f9c11e853320ba055c1588041005e3b3c7798e250f32052c54190729c4b1224712907704c25182779c53320ba0ac47f38041005e16b42d78ef30f321224712833120ed3bce332814b20e6588c2069321071d3b3e7f3853320ba055c158802f0cb63b3c83b8e25101a052c8398139082a14d43b44ecf80d201cc03a82c530be5f3c7ff82cc88db055c1588fe7008200bc2d685af08da401411e82b31e0604cc00e80c100ea032407080e51f5241c40a3879919471264b0790730e820cc2236c53320ba0ac420a846d0cb61da2299c53308464012609d65708ed14ce1f0865b0a661d8e3b580aa8a671d8c83a846d84ba055c1588fe7008222a4017838d072a11b4838839b0a6641cc0a584990ee30b943cc4533a0e21cac299874120da41dcb0785e704821a9c308446d82ae09741ca94e726f203c47f096390a6a04da1cdc6f10b5a16cc37180db01ae3ea476594e927410ac67f3865b08da0d6c82e87710562051c0a58fa90b2a41ca158c35b20ba0cfc3ec802f0b5a16cc60982e5056241dc712880d1d9e07747e680392bc609641078327207a40ec1cd8f03019e032c651439b808e16bc2d896191f020e6c4f385e720da14f42434ecfaaba031478142b198260d6c82e8157008e0cfc02087d904c23b3c7e681dd2aba088478182b101824014006808b2c6e3b2c2448ef30f313b3e13085ad0b6600e4b0b807d2f9a1224838879901ae0374651cecb29d24012172c5ad0b66014c11d823d04823f3480290771ebe53a4a7382e51d95304e0ab80470b5a) (q (ReplayFast.packedGroup 6 0x5bb206fc5850b0e28b2051c0a30996139204ac0952a8a14cc34080df0886488c02091ff0e660254299868120be47dc2fa90b1097e245c50882890b76482435c9228888701048ff8733012a14cc340905f23ee17d4858954509421aec35b8443241248a490d82890b76249a299c03d221e5514299922301ca4f02299c5f5216255142e492290a6628742f387708b9317cc39985f52162025401e910f008247fc12a85c90b96486c8fb84bf122e0a2490480e305bd1dc62fa90b12a8a287425f970b243517ce39985f5216201048ff954520be17cc8fb92290a662aa450e85bb0bce110c90d47338bea42c404a804123fe551434186850be648a439984a10bce488c2998a1c8e6702543428683007a443caa2844324361ccc91180e509dd1cceaa2804123fe025434186850be648a42fa90b10a6612fc50e45f384aa12942f986328beb00f4a8a910e8bcf128424f9223097e486a06fd21b012f127c2214095807a443c04a80e52446037c85880e3241201cc02091ff2a8a025c9e5823520fe07b42fa85f323ee0aa491486c3051214cc4974097807a443c04a807300ea01048ff95451ece025c01e9395221d025e11682312776025c0634095807a443c02091ff2a8a3d9c04a45338a661aac90440958182008400f8095012e4eecbcc84808a671a8c01e910f01c6551435393c124451496aad851f8f6e58aa28dc3f507ce2f321ced38509090d163929832857b19dcaca411b82364d44265934a82371344267934880ab1dd43bc8caa80a301440cd80510312014411986ef0de2044c02a811b032a014208dc1531ed5015601a85b30b62046a028c2bd00a2166406a80cb01ae3c2c7db900a80a30af406b82330dde01442a18541090616447d84051857a08cc1a2839d00aa01442ce8f4280ab16747da405181aa08cc0288055000616b42d7859d1f2a3eb41589031087e148435784771b36392c419845710e615421cec2bd0196035c1198fb11eba3c2c2c89089019206ec8e68f82868b16bc2d88486857b3ad415e80c90376071475b91cd1d5d0af61198eb90b223b5a119c23301a6033475791bd1da508ce1198e99073908ce2d982bd0b5e56f40668e9904663c3c2418f0700060af41588f170b6616b4a748eeb0b7616bc3718eed0bce0d143a18e82868b0ac43988f168467033474c84831e0e000c15e82b11e2e16cc2d694e91dd616ec01a80c90b5e12b428d8edf04663bb42f38aa728a6544c77a834519ed146e2568003019a3a642418f07087e0af41588f170b6616b4a748eeb0b7600d402a80c90b5e011c0ac945300fa3bd41288eed0bce37c402984ef0b26422c41d8f130156160423b405383ba015402987db0faa22bc112962106e6183a119c0490466514ca8944838b5e16c46f742b1895e0ac2239c43f08e50af615e95150905024606980910a335214b2842a3884e0a8caee450384c25072271c5ad0b5e182c3048aa68117011c045448381b2034c760446d829e05047b04427808601047f4439d81b6584a1cdd0932c3e421216ac5af19260b540c1860b19390df613093bc85cb1a9cae142d58b5e579c64942cd8e620b02158c5ad0b5e1af489642a386ba1462001d50b00050a2e2798510850f1b1431742238cb616b432a85af0c5e3cfc36241999eca066428d851f1eb1066683e85251ec1064e0aa94da831f36b40b68d1e8007000c79781911f520674218903a830f1bbc095c0470096150a08dc0452915024e4f38d4708e234b2045c1011085001ea3c96028007000c0459021022a09241229005198e3f32001c09320e2022c810814900063d5c07b812b1d96061c08d87b5000e1f4c06e846d200a3f9ca898232830f022c81085ad0b660c1c18983111f9a40ec15182128257000c7ab80f7012641c404590210292045406b800702360c4c0c38fcc800f03dc01f9071011640840a4802f0b5e16c43d787b50f761e7c244960f091a41b4241851502560cfc1a284e31fcd000e0499071011640840a4802f008e063c0c987b50332000c781803d0f321f3c1118fcd062658ac08d8f8101ea001c0fe82871d960a340c5903a850f16cc2d8803515b5088e04990710332063c04590210292000c78181930f6a045437886e304460c1c19b811b01f2062c7c04223811604546639005007a40840a4802f0b5a16cc9e495d704263f9c83b827f05a9000e04990710332064c3da818f008e022c8108149005e16b42d98223200a000c7e680392c323e0407c811b060e0c449e495d7042640ec7f3907704fe0a8c4068ecb28f205ea001c1930f6a088c802809320e206640c78047011640840a4802f062658ac08d8f810006001cb0c8799006a1f3c765828903f9088e0459021022a331c7e6962b24663e020ccc0c901a2035c5c44193812641c43e9819301ba11b480290311fcd064e0499071031e022c8108149005e1e7c0208fe7032601ec8244193805e024c838818f011640840a4879f0086140c836418f891212642468d3720e5061e66384352009024e04581150de21b8c0498339198e0a1c8024093830e3e040498fa9034a46f47814093811640840a485af0b66024c0c795bd1fcd024e1118fcd030e3e0407c808b20420524049811b0f6a1ea480281931d960a240bd4193a00a022c810819303310a1e21a90208447061c7c080f9011640840a480930236) (ReplayFast.packedGroup 6 0x1dfc3c08011006e00344f689f300d3030c01cc40d1e5900464a2896f007224f416380108073003400882c507ba5d82008c945001a110c0078037128a27f41e3896f001a004403693cb0bb227447128781159e14145704037801a03fc481403587e259f2007c00d01fe00dc01c88c7001d004e0d59098801f27dc24080350072003c1e083c5054a24d2007c06f13ee004c4e5806d00224f2c4b5894515ea3894563976900d22ba430b8505001e2b62034c9f7002601a2037c9f712d6004c16782c715b224d4341802b062d004e3aa800d01862ba4009878315b1004e5118013126a19fc4b58ca3153a5b945234013801a0bd4433894515ea030c2408013007601b403793b1001e2b6434f8683309e3cb477e83590c6a11fc2fe448192d6003401d82c51d5a4ec40078ad90d0600ac27283c107ae27dc1f28a4726c62a7218bcae900d317d4531400f92d60b3c2eb86a300d201b4171800d0186251457a8ab30d460044036806f001e18cc35095a1128a2bd4009806f28fa11fa007c9cb00da00449e5896b128a2bd4bb48ac70c02087c973400d801e003450d800d0f02288a181c7050fd90036007800d147a1e0452342df8f022582006c00d001e25843c0896a801b003c240800d125a1e0449a400d862e01a4007806d09020b7c03784ef0dc200340608265270a0c0c05d84c08fe7134498544c1806a00e4852914b05124582181c67f096e0c0c00784df15b22af43a7870507aa50143af431789020c5c3708303001e137c56c892d0e0a0f542c48a7b30de2a4218bc573017601a4007806d09020b7c34d84b700de13bc00680c1060600dc01a80390076460c852914b21e6458426a84c105120c5418b8849295224d2240c69b096e01a4037800f09de00340608303006e00d401c803b00da120405d9183214a452c87984c1062a0c5c3f9857309aa21243c8875f05c645841678ad88fe71b843b487bb8ca63152240c481001e137c56c867b06061c143dd89ed05d61fb61e598208903137c007869b0dc20f8405d944309022af42b9858914f62a442388b8a890301a4037800f09de1b8400680c1006a004c01d87f30902046c25f90a70992428a3ddc069001e01b417183db2ec11b864a28af5001e1e0457045db8362070c8f245d78f062ba2181c00f13361e044d0406b89be4582007c945001e26a44d08943060601ac3bf899d309e18644c4898f132e1c8c67b897e80d7003c4d0806b0efe2672035c00f134201ac4ca87010cea0c0c015868312fa242c1e98df313090c0e4a2800f135226842ff806b132a1c04181899d211600ac2b9868312fa242c1e9984f131251b44c74303801e1dfc4d0400f928a0c0c00796ec80d700e401d8974801f00e401d800f12ea0c0c036806b072e175c3bf800f0bb62b0c008823112ca1a7c55688b3138e1b844f9962f1c960f9413588150d064f4c36082c528462902370c40b0dc1176e4b283d10e0a1a7c008806d00de16bc57788770bee2ab49e590cb11c6236c053932f2dae58bc49889f30d064ed4205959705fa4edc29e8366801f0c0c036806b072e175c3bf896507a21c142ff800f155a241c86587bb11b64cbcb1788b513e5003e4b2806b001e004401c803b00da1a0457785db04622b0c37387ed1236271a483c77f12ca0f44382890712621a0c86588db265e58bc48889f28baf01b40358303072e003c0088039007625ac48a8ab30d022bbc2eb85db04622b1c2ff86e70fda272c48dc369309e04d248ac30315d20dec651896b00da01ac1cb891513ee1d54b17826b102a288c52386772f7d24564b58907126a1a0c4884907807209fc16381fb1d5a4b2a181c94500760e7c4838af512d62acc796870900561a0c49a83032dae07ec1e789f70fc2102c3fb950d1395241e4a2890714d6289c4a2806d00d601a4037803b073e5174516893d0d0600aa483c70500760e7c796802b07c219ac341890712b624941e882650ebe238c9e994311465241e48a802b0d06246c4a98a2d120d246e0158683211615cc79683d11296246c568892092970f4438283032dae07ec51689d90fc2102c3fb950d136924560158f2d0e0a00ec1cf89151296283c1e883032dae07ec4ea87e108161fdca8689ae98ab01a401a803900da198434f8c549c972ab44ce83031261389613592469be31c24a5a4d37843e384208dc11b23064614264918096f315cc2c68ec90e8622142ff8b7899ef1a6c9714a1189be2b4a4a2c77512d61dec56c963f00561a0c49a82c71d5a288c50883f30ec200e401d8a6308ae4b3c98181fb13422514061840e994716942d38ab315de2b1a649c0ff2701315617182a897131a749f84aef8d0200e401d9854922b1a0c48a4adb85d22432568c7030cf64b247644a2d88ae28b2554c4f52fbd2a0e177942c945b512c758936e943b1c1ca964a1180762acc1cf8ad8940318643a149758d02175a497c77b0581249e1868510922f00fc943490d8b4a3f62482c67b258920360df81b723e9202e8a081bb21f5139627298568fab498c18a92828f771eec4ce8371138d1eee1ba837b12e91ede9188c5523d51eb61d2856a8ee305348dc47338e0e192a35bc47127b517d64e5880713ed176657789d10bb261b417b89fc8be71c1c8e445e7a98a0f24c0745c988ae4dba299d79f11ce236ca5c44e581fe0bd4bf344438186))) (q (ReplayFast.packedGroup 6 0x1b04363869f09b6164c5108af3096e16041f9884f261a0acc4da450f89da0b6436344c59202158c5228a610ab22a0427985490bfe18b454888d511a2574c34f8af2852315642a48291126615645408a610a9223fc2878841148a1314510450f89e600cc017883110c24fcc2e2850f15621c2c4cf8a452eca5152148ca61150223fc3918a4508e20a443f0943d0b064f6a148c673052225a22e1c5c315cd171638395648b87170c2e2802d00622ac45308a2112a62a6a262c02d006612dc33884df0989171638687428b8723fc5228693006600c42ff8ad91562171454084710b06230c44e88a3112250ec2e1863f09b202ec4b445c58b8a272456188f129022bccc278acf15ad17163498033006227d4579871d07ea161c3b288f107f617143838a6093eb27d4c278ad695b317fc52288ff0c462b5c57489c915c227d634994bb12d2267c16780bb15b21db420589f52c5e20549e9946f29d92b662c48ad895d3291447f8acf959e25a2570c77b15e52b66540895b15352b3e1f682cf2911235634884710b022352563c58502524bb45634ac391422b0a566c1052e290d1ea1e84f3068e5ec24e3c36f0e950d1e1a3852a880b10144e34ac78b0a4e2a562c02d00664f92561c80f12d12aee019802f0a92156428784f315012a96383961c91ff23fc5624a3789ea5e3250aceb1156523fe47f8781157523fe51b88ff154a2854560c02d00665d52552c8ff108220c456048ff91fe19d4552877f158d2b065598aa515861dfc5604ac391fe2b0a563cac115872a243ba8acc957b1c0c27a978d10c61fc401680330cf64f92559c03100661c042e34291805a00c414843a187a20f1c61a417b81aa08f41d0817a81171c8c23886930aea12ec27b902d09a50036006808a955b0034a2c4a9d801a5a222aac00d0aa92a5e00693c495230034a3848a5801a2292544c00d27a129ee006930494eb0034bb64a6b801a5eea531c00d2f65291e0069456948300347ff4a3d801a5a4a51cc00d28a528ce0069388944f0034a4b4a23801a53ba50dc00d2011283e006900e91af003446b49fd801a3fe24fbc00d27fd277e00689de93e7003475e49ed801a3f9245cc00d1171234600688d09087003442149d9801a4eca4eac00d275d00a6006802880fb003403e49d18d3222da4d9c1791365272e5eb8bcf12b62f524d9c1db01fe05f44d989cb211616543a149cb82fa4a8420a49b3801a03fc4d99471071605843a349b380324a8431186190c5a18ac2ff83e102ce103420a8c932116613c0f893ef0ae61a0c79e82c5139627444a889b3146a28e4407961b2dc527464e88a79136e52244aa49d180c627444de8a8d12be04a425d84f701765a124e8c8c312b6227454488912dc5272e54f8a851492256c56549c7843e26d204cc0990979270638090ca936b38449fd9838846b08d49e782550e9526be2d2870905d22312375c6ef0dd61b94c0a42318d4208c24d4c00d095a50da4d0c74f1f2d26763a992f49337100ca4f430385d60c0a4cbc2f7295926562ba8b8a931f0f2cbbf498987fa4d8a3dfc3fd0f7d0cae018832a930b19dcbd6454b8e06152a0e6c64103991ce60118738916f1c7c45b497f8b1229d24bec71b262d0f363a983cc92eb1c14c0b44b58e0612d24b7c70330d10f2626f83c88bcf09a42f3496b8e0a61e2172c4db05c9197e32f942e91a71a5c46949658dfa51d24b0c7072ae5256e3498d2883eb19dc0fa49538cee40ba409c57928150fde1fb8812929719dcb90494581fe4e8a239c48b08e5250e07f97c4927b03fc9df493581fe4e5a498c0ff2ad90cd607f8334867703fc19d433781fe0cda389c0ff0e25025601f80948ca31d4c328492d81fe5c7a473c70311cd24963a996e4924303fcb73491b81fe4e8248ac74f2f492256384889492231a04b5e46a58ea61a92485cc950005241e338978292070034258825f1fc9237607f9628918f0d749ae44c1897e1302459c4f70a56529c433cecd10d91fb63728542816b12dc27080b509a91eee0d881ad221d1b8698692b708664c92292cec92af643520eec1dd0a490ce607f83388c7314d49f4461b82ae5894a90853a8beb02ec34784d909ae193c35694228bb3187478045d7801a410a198c2590dea0cbca9285cd0c720cc434e972e8a2700b406b879a86cf00343a18f4504c22ed217fc36b05fe0d9a285c6f909cb1c1446e44c181a65942240c49309364d3220fc38301fe0bf4950833907ae417a1e4c4b70d1a134a164c67304ca0b2414743178e120f2413485e7112a107c7b442fb82ae14ec07f838c85bf00c4a6740c381fe0bec19d406f8a261b3c285406da8264cbc9c74069801a01f4a29825f0e8900ee945913309964a2201bc6810c465a8a015c00d008e37da008c70325925c1a007c61b0d7d0036008800f05be01bc0078011001a030c3bf8964802301b4007877f001a00dc00884810d0600ac01d93b10d3e003c3a78aad0b4a19d43b48573152e5a64520403789020c5c0088037001a1304034893089831dfc0074481801e003424080c31cb21e040074481801e1e040088037081a0c5c496876b0f76004218bc011006e003c00683d3058e1e043bf806d062e0b0406189c11c4a2af4221c40d28850c5e03683f1001e1dfc16383d3001a01bc0618a4126c62a5a037c037081a3cb4008406d801e) (q (ReplayFast.packedGroup 6 0x444c0e191ce9e3f47440d492089e3b068c0d681af24a93c5e90981a923a53b3e0a38ece815f02bc03e4f138b661bd2009c1a300252a3e54792669e1f0124128807c8fab1f54188831324c90a6614c82dc9e175d04b624f07a4fa49240d19206801344bc00491e28ee32c743b84f058292051c09f91e695d3011457440b1ac6e02c2781d0bf0d4e430a5c2c80d170a06c40d690f89e031e0c3c08aec9dff1a9c9054efd836e481a779d1610d4e4592776c93130b53bae86886a721993b5e76b80d301b6433276bd0b701ae49f2065ceeb1dda032a769ced71da53bb606b80d12135032e85f80cb22793bae06980db019a429276fd23d0d4e48da76ed13d0d4e450a76cd1f1038a4aea76bc1ab035e458a769d0ff03664822767c14d02824662765c4372e7d3af693e86a72501328e2538ca29d6b44c48f281c524fd3ac607695429d5f1e043bd8af89d5b07640ed807c9d330d642fe4e8385a60b3c58148cf84d2233a651c0eb1945392e1678afc9c6710bc7f94df7a24a37ce0d591dc9a5300f48844d05803a02c267bc1b3035648a2672c1b30356466a668c1ab2161328eb1b9696992b042409b4c558d5a437a61ac70d26fd0c9607f83250de917462e8846697af0a6cba945398a721baa5dac2fd141d2b1e38f8ac6971744d491781b723d12e168eb92310356447a406c80d037a069c0dc90fa901b1edc0d281a32209202e22c880d034606a4887445988b220344054459a226473c0e2923a8013071493a4005a00e141c002800908b11cce6d98d8f1b3a36a43998d1a97075d7c37a4b818e0e5be2402c21f0b0611c44024b7f89ee4b5cc3943ab8e4e13dc1d54a7b8e1a29ea2ebc15f01de175a5bac4f70af215aa5b6d4b127aa4b1a402c0bb0d360d4c68288050c9e1fd25aac1450a42154a556c04515592ce624e824d0e6e59c2595c1e904192c760a5814f02a24682582c02f2bf511d6245843f0996029423a883d0f5517c607886bd095e13ba14ec1e70be212ac2e7905f2c6a0a72406c1a510192bd688c922b0356474213ec023003a09f2136c1fb1f5e09b4a434af389e61c9ca354aefa49e4674189924095d3038c03e4ae188d2336a56cc04904aa01f256bc53106d12b3e1748344958b1c1c3858c9a95874ccc8e1850726712b0614685bb13a52af655e86ad0d52497a55ed2490d4e493255dc6a926212acebee8742956300cc018802d21912a86390834c9537085ca524a958bfe271a547d2a90b764a7a540d1df035644a2037c457112e21940374a718b76125c3094a5f98760ba46594a57aa6a417c50a49d393a62e143ba8b829183087c34a840304d60bbc81b88c0947713dca1449d3947616245b689d316e9294e07f83830e89292e205876c9477422c51d8b8093a72d5458280bb0d3613dc25d857d13a62214441888927a63b3440187c709b211a42388b7f0d4217f410b8a4b1656100c09487271c660aea525c6a12852532c59c49d389ee2d5425d857d0ae2059c0b68b39294213dc5aa84bb0afa15c40b68b3902ce2c1405d8515165604a439388b308d211c45bf96cd003e008c13c80c702764c8476e8b1d13a6287a522c7032ff50e8e17583c3074528ee3c08b82946f13d4a144a2f804e28860118500943f0fb4174875309ee04a44628a199002535a50ac2f507060ce218bc2eb062d283605d8e049413470c18992dc940b4f2c12982550e8927d622b91c7290d277612d8261067126e61e8946c931b11a45c449838956111c231464784a20d74015939b08fa5a9a321c6470c86601a22cd653097e11624bdc2d3058e2f624b4c57f0ad524ce2d6870d0de924be29290d924b1246617a8334922700bc0a380d90f192406bcb88ff8ef224ba47ec3ff271923ee12b833491ab04a472d48778c2e1c343a245279712186423487430a92149a427c6912e6d21062d2831506165c8c2e34097812e58b4be0853e8ff7093cbc9408f811e02c2115c22b0c3a21da342c25f04a221da105c3d72dba09d417b93650d0a082c0c082ac8ba71d4cc2e42918c461afa104c2910ba608243fd46cf8ab23eca104c78104121b3c50686750e022acc44b8865146e2812104c6cf04120f4c1e88a190c46244ca2a897a84131b3c5028a1911f6213c01b86231f66244c287820913e51b3e3c0867b158a21044188ab3157a1b3c1e983d114ba295c4c1891911a3188ca2a46cf8cf62b143f888e3107e504c55e84b90ebe1b3c3ba85690ae623544688a5c91ab292c8458a3a913b09641c647fb94a60a443fd889d078e1c0c4ee898d141219ec0198003005e28bc49a8ac109e25dea44ec703006600bc44e828b10c223843af867b14111fee3818031006600bc1e888d5063a1fec432828b113b227453848d58eea1e0417582e911a922763c08775113923564ee89b9151e22d455048d191fa19ec560884110622acc52b8775151229a244eca8f309e2a82448c675142a2702427c703146e339496345d3952a174c14846c18f020b0233cc3d10ebd174e52f8abd143d17160168033097219c46688a368b87174c9c344c587de5f7a148c8ff12022b9c2e185490ab22984540872305222b5c26289330b8a2ac45448a4515e611c42c093db10de23cca6c89688b8b298401880330e0e19e42e391c51575131647f855915021c8c2b089010d0629142428471098a25a428789f305ae) (ReplayFast.packedGroup 6 0xa7c12e8068875b084400485992a2a062457a4211832a0022045cf3b0f02022a034c7690ac201a43308f0f02f71b9c1b483bd30b503567198eca801303540048ff881ab166406a80091dd503562cd80d5001216349c286a319a605ec0ac96312d963dcc2b28c5509123fc4779417b8b1a4e1400486a31ee616342cd8b82817b2af40bd8efd1fa1002600480ff0b1a1da432d8757017a4a84108985b0cc20bdc1de810f192624d41c487410ca63b3c1d69495004e14021d6c2110e8216343b486530eae196c0048ecf01fe02f4950985b0cc20bdc1de96e9192607c4773938519a61a8c15595371ace33dc1d68aa50862210a552c7690ca630d49c28481154a1a9c2188d28954b35ec65d8bcf1aea2a946be4ecf8e8212a49c397c1065e5a8a694cf03097e4ac2240c6a708623b8a1d6d2171da508462c68009017a4a8449e985a817b16343b4865b001203fc77380090b1a0f643b680bd0706103205ec0090b1a03fc3a284b107b20f7407f87690cb6194c3b693851dda3e5c7d293872b3d00262c6876d017a0eb491986a30b321da4329866119ee58c432d938519a61d5c16e827f03160ab412b8481046234a476c8211186a1d040044d298b1a1da433083ad0d460b7432980bd270a334c3b696312822062c156825704621d5c32d848104fe48cc2cc8cf714964bec004cecf2e7e3c2c0658d2925565d14b9c973b06222c1411f80089dbb12e40084ed39eb24aac065929320011206a84848099ef03b417182dd02fa54ea1d6ccf70e820eb405e963103164b0c7f24eb59da63ad2765cfe71fe533de1d6858d017a58c4961859917073af40bd8f691fa21aa467b448189525f0438690090e890eb60bf80bc82f71a9c3569315241607148b240bd8b1a4e14669876d017a1c3439f873b2f82166c0bd856103421a8c6b382dd04fe0f6c14c8fb7081a0eb46f983631e5e3d3489281a9231d0eb60658481075a1a9c406925724b644ac7ea90b2901b06a40d29194875b3b7c3538edd037e4b020bdc58d017a1cec2cd859902f63ebc4588ef282f72af475e81a9262902f62c687690cb6166c2cc80bd1dce3edc0bd8741170905ee7db8ecb08b102f62cd85990b1a1da432d80bd0e823b9c7d740bd8b3616642c693850e5608240d087690cb619843298cd30eda1d5c35187451dce3b3c05e8b83075a3cdc3b486610ca609fc154825b04623c1c40692ab217e49cc0bd92369707163480243ada00e031457a40bd970654241d680bca0131d049c397c106aa3f225c2c4591be61a9c5c2500781e660ac063801f2de501a62b1856100d1114e22994eca00b1ab478fcf1f2e99400689a90b901464a527ffd1710356485251eca3d06753fe63518f6e9fb33f649034ff79cbe04a46854fe59fe63fd42178fe49feb10dc218920c9f835b7c280480588062012771cedd2572132c95e49a18e0626820a9c1531dc537ce7e08ff5034a37ca7fad1250346442a7f4c23f25e53bf67f48efc9fe31a9c3569309261e3f548b24fed8f021e0c6e44fe98d5206dc9124fe788623f96215927680d301a403282e29fc71d9c3344fdb81d201a27d7cebd157a068c7d78eff8d5a3bfa7d7cebd1e0e1aa47d749e98f0227a2775cf810189315677586a918a93f6635492249faf368468f8ccb0c9636b2799cd891aea361c4ad8d8c9033206479981a50346441a7eac4bf01453bce75e8abd034a3f426fbcabd034a3bca57acaf51bed3ebe7d78abc9f9f0b3c15f4df79f823f3c6fb4af58d5a2bd27e8d1610d5246427e7cfcd034a068c356910a95eb2bd47e6cfcd034a068c87f4fcda26206dc8f24fc381c601a27e0d1f1227a06dc91b4faf83464892310c62100f90b96ae182e50d52402a7d4c425086e4bf275ed3ad1d793e962068f97142a0bd410395c09f2f0f642068a1505ea604252bca5707bd1fce3f9916082271bc437781129f2b28f419b4f71820260a261cc3c7187134a601f8d2880f701ec7b84f8b80ce018c2b24f8180ea01c42b24f73896218dc7b8c0770ac93dbea9b94110ac932560ac8c948463079c1184f1f9e3e06bc0d1924a8727058c1c94ee782b23b9a7b5c25f15d13da69889161038a481a150c6550cca0ab214bc297054219a2782c6550cca0aaa773c7572c8d36c632997f88c17182c3048db09d9f3b3c7824cd389461212357c37119a511d600186af1dce3ec47d684751d713d9e2d285a71d0d3d96b1c963702ed3d8658883c31aba4b3459f4f5d82da241277ed2491dfa458257dc2d3059e2bea7acd215266e07148b84f4d8366069492e47d58faa467c8d0830f23453cee7a68f3b237e0c4c96d4f57a57644f426892b29e9b3cec188830f236130de1d083c7186d3cf63378673308d27a64f4972d1d093cbe79791a8811731a46508c8f0116320a79dd2d5236e0c5498c4f138086010401e91529db3007c76c4ed7ab5e549c78940d59dae0352694c0431a513c1678291970286468279bc043007e487276bc0d91dad035676b80dd01aa42fa79ac0212eb53b061d986f4970b2e140d181a924512e168f081af24c10b2e1658ff713a52b0600182a51d823ff480a8ac11f81120624684808f6f2e143db4ed9804605da421ced92279044e0898842901b20340d181a924453cce89081ab23b13cbe939928b246e07749364f21836643e2406d25d035e47723dbc7b7101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa42842cc071cea087c67a457ba10a15ec2bb8ddea10b37a42c08e42969725ec5a5507f858e2dba83ec94b193541e67418c00a0ef4bc42189274a0eb301c1f58cf4996332c46148375191941ce2d382e9043e0dc41f596b095b71c9c56d50718f0258ea836c77b1b893e1613284bb0ea63e1436a86d926d260ea7c2c4bb0ea643dcbef88850da63e12835c3eb0d2a5142834c2c704ca0a3a82fc98509b6563a82ec9c11b7132c61bd8cb09a47338c70488071c8932c6646837119e130566998d23178232c460a972888df169423750498e3e15dc8ae4b5596aa097cbb450439cbe5d2c709503b8ef638d281bd0211b991dde60f8c170eee306a73bc0ff1ced3f3e13583e51f9d39de73b8746a06b0fbc659502f8efe39fa816d5a530dd259622b949d10ca2592810c7791b9140763aa82eb0e16540a80dc779183540563bc8e02a01f1dd43bf8e04a01761ac72f50098f06342a60ac21f1829193699783e50c9a5932803c7811c013ade2d28eb68893112404c5005aeea2212800c4f70e3215d423890f716fe2214450873111853846393821f07d650cc7084ff98e0a24127f9d7e92dad389625b8518952b2a54b9543f787ee10d47124ff189e654c27f3c70d2ae13cde25f90a691fb1c2c79b48bb86e20ba41f5972a87ff0ffc47e88ba93a30fcc4e84a0994124c6a7f2c14714e13f6686384bf25b13e2601396449ed33da47c492a69fa33e9491881c7239d189e845954286371bc418d833a872f0cb41cb46258c4e189403e41e983d211527bfcf7f1fa24a927eac4a72e313f467bf9239037a44fa35dcc97191a31d42928c568d6b1aec35a96869f93010c01e918a9ed33e247b445a38c32168a7e1c7470dce0da27d7c2f5066d3e9e247849d26812046020803d22ad069e7d381a710213e9e92a81b122513e267c48f1d23be06d48eb473d8e7a1bd27d2c1bb038247aa5ebc3070faa2f5c14d801f2d653e5e085835f0275033606980cd21313e260d381a324310a5e0d281a32205023e0748297011d3dfe7bf9253034a45f27bfc1a70362449a7b9cce521e93dbe06980cd214d33468608cd1214d37de8bf921903564a9a52fcdf714bd3da691d81b923e93d662e582073015021e043808511253d3607f956a98e31c0c380870518e136d633e8db49e6f0bac1e197d49e5f0bd41c1981113dd3c865b383c51a7939de1c58e769e2b2a443a14a71848e29c2785d41125f53c1e075808e910312ec440983a9e0745040e191f49dff33d4c368d569dfb0c4c1448b129de7196c32a82230d7d3bb634f96ee9dd7058ca124ee7a3a6446c0d5922c895b12c425686c69dcb0dd41bd8c2291ef23dc75346ff8dfe1bf463b4aad9ac62ab43624ee3863e4a9a76fc1fb2a193b6616b82d900f93b4e7aa92ff086e49fa767c6750a95184e2da86128a671c0c1f38532898b1c842624ecb9b5e2df46488a2d1cd93b0e3118fc89bcf35e422b8de69d7f369c22b8e649d7b0f8c67a4ebb87ca613275bc9c10cea0f344714e77871201f2719ce371ada39ec6e3942b1951359e1f48d669bef0bbc1758c28966f345c59b8d4d145a30ea25ac6750969230605d88c09b7b0ff418148fda6ea23f26dac67513a5359e2048bc683bb3b0c75b8eb31d76077475f4d63808a3f0a694c4cf099244ea67bc1bf226d10fe21f848b08ed3156540913b23de06dc91a4a819502448c0d591da950306940d1910888b3202c22c8a81035e3c8261bcbcf1f1206cc7724bcf834a06a478a4b859dfe3f62240c4811f763db40e08fa6814712340514b83a42e5d12045d3cf01152d5612882e28ee3051c3b8480b82ce202a580c753297d2bd62478b54959b15f4c134abd81da561255dc7232df929ae11d95168f7f15f43df473987b21ce2127c4a708c107fe11d81fe8463093c118480d8cee358a3e1c02314d5194634d86508147035c051460b8ea65d422edc75327cd146e38287c28a330fac9344481890206a40da8f7e890341a40d38f88875b48142ed90ff035a44c21b2c3f10a350be606b851885a74c5455d935a853f0fcc1f48bbc80d3182c0344211a4764a3c8d6926f03ba49d20bdd5a719de0d92086d6ab0829041616782d3160102f606680d3213d022e83f823705f20cd2034cdbd1b6900260348ff900d200240ae96ad0d4616349c28f7301160614b208fae811701a4004815d0d4616349c28f732d5a05e4b2087c1017901a62c686a3001259040458105030201a2082c58d01161a8c00496410ed2196c3ab819d0cc2194c16e82ad020a59b4aa641058ed2095c118953705ba196c3ab819d030a19849c2817b159a39dc3a2408b8012066c2c687690cc2194c004819d05561664004858d0ed2196c3ab8191033a0614b2086610ca64e147d787410e760414566932130b63bb417a89ef0a020da4013907b20bd0026351808b1ede1a8c2c6938500120a7c108808b1ee658c4a8a85991579022e004829f02b2163410881350216043401196312a2a16649c28cd30eae15243b489330cb6558477380ff0e7e4fa45258abd033e53a4045880d075a10c495e43ad89020eb2406d29d101a494255ecebd157a3bcc6fb86ab1019022e353808a954b34bc1e18c68875b0eb41e88c36875b2f8c6978ded1b0650ac634429f8d4600242cc858d075a3edc074818904222e1412f82e280d3158c07482dd05c6) (ReplayFast.packedGroup 6 0xc6c3a2825f056201442588b0d0546195432d86f10b5e16c42ac8563267e2ab478d8ed91fb60cd4051855516450c6e3328051063606143718163084e198c2b08d630336120a18dc0510b3201443a084270b5a16cc15186f109820ceca7485af070656ac18d827f0dc6058c2d885590ac24cfc6b180a3086211d2374c0e90161130602885990dd201443a084c1084d1ba621382a32a220a84074818900a2109c12e81630dc615842c68d6300561162260c6550cb61afc16e442780a2166421382e50cb6195436282a300a215642c68f23015615ec82984311f71120e04d800d02a5109e32d86550d8a01442b095ce8547067415180510cb615642c68f2301561dd482d902a854701442cc80510e82196c32a86bf064e1cac2d785b10ab21634791933f01560a8c213857b0ee6416a213c00300663ee484490951e723f4c11986a71fc90ca68188426864f000c22786ef0dd216b43718259064e3b5a054c0032c0602a47c141458006113c32a85b304b25252028c6e30e8e05140c28050828b01440a285ad0b5e1b8c2c7818903161d0ca2f82b104c24c9c27684832d0200ac0cc832908db000c2d68a0714a2115c53b43298dc61d0c2d985ad1e0a4fbc54e82a7239a2e0a028c6e30e8e0514028815b0b5a16bc371874328be098499384ed148e00ac46b40518dc61d1c0a2865b0cca01441c193210b1e1da439940519daa000c0a2872b006616b432a85af0b661b8caf1858f0e86517c1588261264e13b4241802b054601440cc8153008a50e4ad588c92f523ed421c900c828b1b8c0a287468147000c22797bd208e3b1c77d80a32081051626081850652399c26095f50b5e16cc79083832b5635a40a28f470f6211b42188d4288db014437187431e561cac00180330b5e16c43cf846d10f21454b2e84311f6a3d0c57a8fac9e431b8c3a195f502b641bc092801d1e411ec63d88fa09e4309847904b239622541c5914f218542196c32a815329ca1b14c2f80c09ccf066c2604d439f1a08ec7c847b19ef6068c7a8432b9f8e0cac7ef46ed8006113c83397ab1a85130619484c10ec610c4733411f8f62000c22795230dda047a3b1cf2b0e56000c82690471d8e001479444c189823f82153c6f1067619942d68655054e2c445918f211ec210b408144c183121cac1948d670de216b42d984c129d20cec33283bd1efa02b43b1804711af01140a9476384c2196c08988d7067a1d8a7becb111e4210c408148d784c2044c19e88d69acf000c8268f292bde3dea260c66506521bc41de865b0982585c399840d0ed5232646480028983196c2d084c1015616243b5951529ee054a02fc05f1f41130632a86f106521994153833b29e61302464cfbf11924032260c2610cb61954362866506521bc41de8153067a359a236cf2b000600cc260414588da0512733cf2b0e56000c7da8fb11cce3c62260d7a909823ed2795c003092612548434ed5ac1657a2733c0051d71130600180330f325ea4a3c90871f0e130476a4329833a0ca24a0c40f11af0fd479548d58eea299a194c65503161b8c3a383290b421d0c130865b11aa52ec1c583dd07b22504adf8ae902a6562c2c48733881a1cca46ac65503161b8c3a383290e86196c33286f111aa56fc46b876b077e1cca46bc2610de20cf40a994e51ed64c8c1c3840c91ab1b8c3a1874704c24322399c3651e55040e001844f02050ca637187470782235ca5d832903160f740cf83d90006113c37187430e8e16b432d86550d8a16842b985ff1efa16243b5958b07c243344268733310623548688eab15a2399a868cd3916c6236470d50cd8006113c2d7878120c62a1c35684391f61418e70f8dd71c5e256c7094f7d815610446b3c77b1ace3caa46bc6e30e8e1d0c32d86550d8a09842d0819f11ae4332795c72b0006418c79595ef1ef9433637187430e8e56d4adb83df291e02ac3bd81e2a197096c19a41459f6a05147a14f47808200fc7a350c9b0be0b8a7dfc243047a3efa14dc29b2b09431e03380652ce90a7e14f8bdd07ca348285fc69f217d430e68683e31ae10dae3fd836a9ac31acc6b04fe38cb207b411b4ee7903212542458a8125690ed63ac83b51fc525d67738975226606dc8f34975834a068c88046a985d225d2166c6a9059943068ea81ab223942fe363954b0d8918d636286c70d3a18d2559c1350272008c085958686cf151466e854100962acc1b350b389265e2c2744d038e36340a852c7751c3d3d16b4189d50e9517667a28542846f08dc9e545bd8cb216f211bc5d9046d3fa61268fe8a12726fcb4d8236a037406c60f4ee58a8233743798a269a071c5c6814a238a8a012c5114cdd8dca15021bdc37b214a31d2357ccdd1dca1aba7abd093191934a66948f56963b2c748599359092e4d3a58ec499217d1dc63b88b1d21824a32267c4cf0992457a860c149029a46aa85fc49309364d5285cc4cf231142de31085f8a167125424e93528abf0b1c5bb455d8abe157403e46178c2e30d2310c61f0c4142ae85591a302964a62858c041007a4542855c14f028e4702853d7591c692c7e24c855295f72bec58f50a586ea3092851cc2706ea320266ecee518cd0dee1b8837b19b9145e28b97ae99cf0dc41bd8ce6a13f0ba41b88e108d6f1c8c35b509398de30ec4038c28a11b01743cc888b0f1207cc30642918d02)) (q (ReplayFast.packedGroup 6 0x35023b9c77f19e11d8e3bf8e448e6b01449f688c28e6711c46a74711901e087c2ff89c715411bfe0988a228df301b469f46f18df21c0c71d468b8d161a4474b46ef88e250fa376c4b7120e137c41f884709a91b8e32c86610d7d1b0e4018cfe8d773a6c2388e5e8ccb3bfc73f466383e2324a32fd0a70581196e82d85ae8cab39ec2bc8e5c8c8b1b74034442d885a39f2111c0030d064ed432f8223004e007c25e46438636206405d84bf2132425c0d1909a8c5f13dcb42460580061d5c760421b82521c9c22b85a5096e19ec3a7870309e61a4c238805100d221b4434821b07f61fc4766891510be26bca4390d5098e02d4145939d039a18140a58b048b9b1a5c2048f848b671fd447145b18b9a1c4a2d7ce630af23a022d6c5851bb5155617a83688aa31de473e45479c5e435474244e39b42332c6c18bdb1b7e427c62c44c19c522da45ac8bf2894b0fb44be44838f0639f223ac88310061c4427b900113ce3404177981302520fe4397834e85970b2c9fe8bfa88db15cc6f18d2f19aa4f5c5f2442d9ade397c68593d71835109e7318d0f09ee51045ba441ba15a47c425f91ec873730a410f8c88868f3dccb9d432b85ba5b74785432987da4dda193c32723e606cc0d7910c864f489c95f431b9f6e37ca180c37505810b96bb582c0830f3da40c38fd11e3a475a16acc792e0a32b2165cda109be378a158c1b51fa106f615881a7038206d40e49112834f0ac40d3923b037a4502158c2b1059633dc91842cb835206cc88f42b1834e4a9a153cea72e9e38f2151c6e70e8d0a863ba903a852722fc143c77520d900162498004846f339c8514233a78e08da111d3c72125084e2b98d2883d301cc5aa41dd9f2e24820ccc8271fc5061e0d48fa4830710e47d441538e2a340a0a2c6f90dfd047e14981e882271c1c40641038e122102056c727068d02ae3938a1e815300c453840a38c8a190a04dc575116501a63918e7080bf15d45bf40518b062bca006c70713e9001625f80d72ca651ec27440038006012c02380510dde00142a38f8b033100160288003218e012c02380670b5a16342c78ef3030e0014236839b09c6242c5574005830e0144863804b008e16b42d78a7d15562afc0c1839a8007000c2c7865b0ed208cc05540038006196c7918655000a01447a586bf0135001600186550cb63c8caa4809a8007196c32a80030b22065c0c881d903b61da42aa80ab0546026c35f825f0cb61da405586ef13aa14fc20983f50dd9000e02f8005033a0614001800d00a257d40ad94250542048445589fc801b003419587b0800700140ce805f028a000cafa82b08007195432d86c30cca0aac001844f0b5a2b04165842d00d1001602f80a90aaa044c001844f0de2001419b8cc72c222c8c792904d2f7a3ca42838c4a800b017c05485550342044c0568f2b00a2000c32d86550b5e16c42d086bf120216247db8487014610c47d88fb51d723c647de8731000902b612e8ed51e56014479f95e5015a168403c87df094a0c1c13f833f2466032c05181030b12536c08f87bd08623ed478c8fad2a663d0a08fc11f03ba3acc0408eda82073b542d785b30b62104c2c583010a2a00a403f81dd10ea054c7da81030aa10776a3c811f01423aca0a9c41b2bd50516028865b0b5a19542d782868227199432a82ab0de216b42d98113066e084c59184268227199432a82ab0cb602b43618145054e01a2056c0510de216b42d993ef06765792054c1130316017c7af8ed51e56014432d86f10b5a19542d785a10ae6054c19c80a90d7e40a405682c113d25722054cf5f00a2088c12f807505b6014411184a5065216bc2d6862f000600cc13f87fd03ba3edc06580a90f4e1e746a184371eee069477a415380a2196c32a825d05aa1afc480876b29ea57dc0a942d584ba014411195e500ea1e92119c051000616b43ba87791b923a3c22b8e388227017c0288003089e196c33285ad0caa16bc36282b10c5e0c9c17282a905820b2c3bf8439150e38d202fc19f0336062402f40ad80a216b42d7862f20520b5435d405f9daa155479580510de216b42d9805f29d20cec0568475164650948268d670e6a4062056c6f10b5a16cca74833b00a216bc13f80ad02265edc792832b2b7a08ca02fc55500a2196c2d686550b5e1b14158862f00be09640a280ad022653d418d405f854e017a23ac05100f23bcc9af42a380a2196c32a86c511fd01a60288003089e16b42d797bd054641640348db2865710ac2188f9a84673e84119832a86371dac480409b80a22402006c6630cca00347db809a8563014432d85ad0caa16bc362862f05ca5f6a028c47500a20ac40c3804b008e16440ccc19908d90ac6028831b0b3e0ac218dc2b100a21b8c18d874285630ac423ac59b00a10ac637182b10e8d109e37883372c22000c2278ffd1e523f1c76397bd1dfa4062158c6e30e8609840288427152e18ac97b82b10cb616443b480ab02fe06442aa81952c2252ec4a044278dc61d0c13082b10caa014433286f10b5a16cc0c88555032a1d8c155820f06762c8a18dc5d70e8d0ac60cb80508547000c7e385bb20b10146151831b0de2109c19b82b100a20114023858d030a1162213c2b100a2005cb8a84272a220c6c1518f2505620c6c02889810b5e266402582a30ab2262c238902308564102158c4270dc6) (q (ReplayFast.packedGroup 6 0x3e7411a858b0d9e1bac1e486ed0eea232e7b387f51b0a2f744928b4e8ddb10543ba82828dd71a0c13a83db2f72538c151963303120ab21e4c6eb1b2a0f245e846eb897219ec3ba86eb17e50a0e568841d07a610c414192708dd73384718851916d1170e5ea8bfd160628b45d143c9997a36346ba88cb16890ed633d8703078e09ac54143a38b8624ca0b5c16b1d390b2e1e482cb076a39e4375948f1aaa37b460280bb07fa09ac7e787e926e60e8c64794bb09051bae6d68e79155a391c2418c050d1e33cc70f8ded096e137c05d85830dda135422b884b1cd650f42a780511ce50ed616583c9076a1e046d4867b291e354460083fd0606322ca5d963a8c97193446d46279a6a2fa46de8c6e876b0b2c1e48781109a386c5568e4307da266c6a881e320e2390c6f485831802213472181290eae4e143b68e6f046a1baca4842cb8792189c16583b51c6a13d4a478d6b1bfe50a460b43b585960ed427a948f0c96203e68f8d8328522f6a325c2cb076a192c3c18a228c97523ca5d897f153a3b2444494350c9628445e5942b1759192e5f28aa5299a34ba1dac3b5291e34f46eb816d2dfd0ed64449435110a364c338948f1a7a375c5f8868d138d0b2e1658dc51c6a21341da8aad1cb50ed62bc81291d92220ca1e940f058237fc028870f1d2e0f849c286cb03c6192c6b542cb955a0ed44078fed076a203c8048a9d1d9222144418ecd287a288ca0782ca9447380c5088c1a901f13d454e880f199636846c183ed0e4e04a45d48883100650f43658cff00a214ac7eb8c591b7e11a446496cd14435b7c510480f953a203c5114a9d8af215f46f1480f9d922214766880f05970b2c6f1480f9d92220ca1e8803110a228427a8727025233fc2958a9d142231a407f8743125e17fc6fa880f0a9e37ea54ecbad182203fc2a7892f18150ed61da87831c710ed654e8dd717c62fc470983b527f92b3e1ec893c8c4f0f243c086270b124e142d09853094225fc72c46278f025034313948f159e2bcca5d8e5895e72bcc68d8d7f28522f62579c67b15c22b442a585791bbd2b861e383d118812b3e69c8dd328522fb2313c6271cb12abe7268b6f041631fa313c84d281a509c55787030c4e35fc6ce8ba90c96220c68d943d03c601449c28dba8c4f189cc2d85730b1e3b245688883111250f43e383c1109a0fb421883c707a235146958c410252538495181dd23e1189e33d875703c64e142d0876d0c4e46f4375880b1d6a10bc0084aaf9c1e363c6e98579234e04a41f688830d962abcc3781e3086210bc2d0862724fd25fe2c485a1270a32944bf835b0e8e1d2cb41870d30564f02560d41317525e7c6884aaf9c1e0eac69c4aad8b124e142d09853094343842508def21e23bda555cc1513cd2a86a34896f13cd2a762c493850b4225fcc29813321c200946f742bf81764f4c76693fd0d5a0afa54ac5790afa373a103c3d9282a23240c281751436081c64943c987922a5473c877b1d012a5e05d8c04952b1dd41e487811cf522b61748a95159d221e38d94d487930f244568775050e0a8427a877b1ad6221ca15884d204e24024fec5ff0a4922fe69e8cdf02da5192456c3c9115a22fc71e8dcd1ae650ac54b8cae917f27f445f4a97a9762402538c16d0e060bac1e5875f0022236c32794b6915b22fc1e48a711c7a35cc0b68d0f2f922224a1a88ad183d29c61e489fd9776109e33d84b90f0235b40b683c700210f261e482870eea1dec71a81e3182e168426d8ad31bfd0f2645f8bbb079215cc2d084db084e27f460f43c987922eec5388ea4950f149474943c997760f24568890129762a5a1e4c8bf07922a1c2be8e06950f0f24213c57d200d0f265dd84f51f3a3b2444288830fe23b345438ea51a1e109c657809f0e1653747538e9f1c0e137c4c283c915c23a4a213cbbb150e343c1f68ec91106200c1ec941505ee059c0c28175066e324c0f893431d26081c480836f1a1e29dc73187270252109c1a8846919b64d9c74f4a879d921e4c47294b3150e2a5e3c083d119512a1e764879311ca52cc1e09415030a324c0f893430f023a341e9820b171d29de50d88c894e3307c528ca111c0d288e5dc8a1119a9287e26d8ad293fb2b4c70349f58afa37623d8c7270f6127a671e8d9518f238545b4870507aa61222afce830abe41e24eac69122b9028e38583ef05d213d4051915c92f725ec7258b4a8f97169c34a87ca917b059c45e49c784d652f436d85d293370f1cbd0462781e2189a4cccc05059e39e24c5c2cf17c91bae375958b02723e5c3a589332b6510b621685791cbd25f63ba902e8fbf1f7c5e78fba8b5b161c2d6416586d2059456c494182da4e621dad1b330e5000e00183b48d63000c358493580063582297c0030a5d023e001808e8e7b000c39e46b580061ad2192c003064924c60018f069243000c7a6490b8006591a14ec00305390bee00182fa8c37000c30d433180060cc247fc003274d14ee001853a91af000c7ba47c380061f0a464c0031269043e001810e865f000c197435580060d52191c003064522ce001959a9157000caac486d800624c2423c0032ac12106001955e904f000ca6340bf800602fa296c0030a59203600193b48cd3000c33446f580061bd23fec3f5109d1fd633e867b169d1f7e61b8f6c8f7b11a456647b18b4e1b7c4cd47a59a46) (ReplayFast.packedGroup 6 0x7e4855951c825b38246378e1719b20f4467f887f1381023684585731e5a023409685dd8bba32ec6108cc307a23b3a2eec69f15a210341e883d306e6088c5874373972e309c6118733185904b6046908b0ae63cb434f8373081a04b4217c42f098a31246268b9b0e66314a262c2e907a22682217c7270e4a366a1b9c08d1e5a0f8484585730d3e3b245688885110622249e987c7081a04b4103d43d10060f441038c5f18fa2e84217821f069b02ec15d42078e4e04a41038051173a087c2158350840f2e9c63180bb0862073a046c69f011a33046148ceb07a228b47558b290bfe4372046c74f011a313c6d28d9707a20ba42d289c10e4e5062046cf2d07c2422c2b9869f081a0234096c61904461d2c55686c6811b1d3c0468725040e04b42798bf51c7e087c1e889c1043721fc2ee420798f62644630821b190d04b639285a70e9e0ba4456882517be170c5fe84b70d0609d41ed9726811b32247208e650e4e13cc67f89af10010046008808d1d0238f46e68d0f069a04b475388f707b250540b381852e4a324c44181f1287a252ca078e93040e398a096c34d01fe00440468dcd1c7a3a041658a011d3e04b4be49725161235ca096ce3d1d0213d46878f9d110a04b49e98d730dda2e548358c1e869b00440468e3d1d0213d46878f9d059632bc38582e90c8e3a9c1b98c1f08065cac74f834d110613121a6c3730e360ba427a8803121a0d3474982172f11191e008808d1c7a3a0416584c51c7a3a0438584f51a1e3e7444288831d9a537474f8b8908d2381c5668c1e898b2ea4703412d911250d444182ef10d651245ca870711a23a4a046c0110596023470f8d9319be12e41f788bf0afe04b407f941502ce15b43c9877911e638e44278a011c5d04b6008808d1c3e364c25c8cdf18ee04b46eb446f8b4a110638480aa825b387c2bf83ef0e421a5ca4084c511e223bc47684f12a0a3b3440194011c26535ca41856c811b004416586a3011a272467989cd199615fc1fa84f509723b2444288830f261fc443088f3109e1de46808d0b0c322e24282874b08d256a41298fb301fe0e3467d8c31027a19dc22b8a1d0a4a4d0c92c896127ca130c2208085093a07e408b80d721190236008808d025a101c39084f52fbe4052096c08d00221542046c011080e1c84165808d09ea5f7c09680ff140211ba23fd15d0c921a447428ac9143911be2bf8d8313aa37ea0b5c5a50155028e390915d014619244d1899f143a3262096c4070afe13d439097df1b06028c634408d859600446d683f5011a323c07f8a011ce604b41ec9415030a24f46498389071607c452385a10ae62c144278c091cd504b61fa816a811b0b2c008812d011a36b2096c3f50e42355409683c316f61a0c602816b07fe280430c8b890a0a3cc42b9905b19ba1d2c2878646811b1c2c6f684b70d2e1c847ce8c05079253642b9905b0b421b3c26d8e6b0cee115c046846f0bfe09943a6987716f50f2617483ef0e4223c447788a11006177438882170a0a39ca0b5ce731aaa103c6028235043e49c421883f6825b6034a1a88f53079004609696eb0eea04b41e482cb002211fc0b586ed85ee5ee223fc47f0cf6372c04f8ccc80231fd423f86ed199a2cc425c83d32d8200445848cb88ddb1fd423f86f10efe1fd46e58b9309720f4c9f18011161235c223fc77f195a0f442a58e0482d72ebc1ee80ff09ea404c25c877f202619ec34186f1218635c417783c72966237ca1688e30e4a098c0b5972712223a4220bc54b1b090f26096897c876b19ec33a8da4863f4d1499e850723950a0e1f490348333344c5e88d8b1d6e35d2089cec915a2221444183c107a61fc4430811313a504b60cc812d06ca1dd46d78e2119ea355c1da8c06825b0664165841705061684275836507920c7c096857f1dc504b620b85a109d60f248de83651dc6379477b86b1094204b413b817703790f261a48a010c322e24282874b04a64f2c17d802719ba11fa141c58f05061dd42b983c909ea162c3768d2117ba50a46c246ed8d9e1a0cac784b91d922b443768885078217fc35f86612e4e0f1c6af46ed9d9214944428e87181a60c467e43c99a7e526c67042838b1e25fc11a877506ca15cc20b83c90b161b3c14188ca879334fc46c8b6883330f24165841503322bca1e4c2cb0dda0f22375cde514462d3c6c283d30a951b263ba86eb1bca1b22358c3491dee12840ab874b2d063fac35846c994461b22375cd951bb215f44e343c9882a0f2418f819994021414373819929190f267d986ea863f1dd42d091bd082a13ac7ce83c9161a0c7c6f28ef70942055cbab80d5031606f2586cbdd199a2d3cbda8d85080609946ac431f95a20c7c20e92a68cc71dd46d78e2116fa39b41e98a2d29663244471941507b20fec0c28663290d1bb6376858f05962c34579897f9402186428280ff0d8e25fc3a54af3882a08d43ba8af2961b105416586eb160b1b3c2c54af58cfa19ec5a44af3a0ea42147d59271086210e497792e507b60f64556d75725f52a0e3ba8e208d931c0c27a8f67199a37046dc8b4f0e4a0f4c5b686c902ce505462d4a2395a20f441e98b2513a603fc49749c78cf633847148b690e020f4c3af890511c2059c3fb94151dbe31e2376c58f05961bb450086192b1e141407f86c70e961a0c4bfd7572c951bb620a85730596)))) (q (q (ReplayFast.packedGroup 6 0x3ce2b980f30226048420683d905ee5ba40ee808b028a54040b48ce91bc6395c5fd80bb043e44bc218915082d315cc2a6816919aa37ec5f28129043e47f20b4c54d052a017c4418471287a503c68041459c061aec6a78c1a824333cc72398411bda39cca82869308e22fbc0344113828a410c0908573022504866798e7d100e3552079c57301fe1a7c3ab87610d461cac7968a890e8e4dec3a183e107120e2c30d85ff2a822a4406495d3024205a41ec82f72dd2232439c8501004e083c6498185033637cc77380f30f0a23e442c84e909ce24bc3218c0a82d313d40b48d4919d2233c5b8416982d205b4a588889286a4eac5978b5b0e6a2e1a090ccf31c8e37b439a8e72822710b423684750529000e04680ff05960044c278003011f4e14a218a010b1e103446480ff12221a7c111826c80070b2c00880030027163c8454003811a0b2c008984f0b4215cc009800302d6023c46484f1089a044c341868104d9044e2b9874f0d3e1d5c35f86690bfe098c799877f0cf612e48bc8dd5200a38b2047caab078e4e4c0b686d105de241465e40038026004416585a1011a1a7cc27811306f623242268341028a232422683d903ba0bdcb7485730d3e1d5c351826d0b6a1a0435f86c50006023cbaf97570636068406588192e3a04844ba8501087a42cc2158ad086f710341658f2d00210dce3bf94f0868b1c0c568875f1582236a11acd692b160cda089c7030d3e044c1ec82f72dd205140ee88c9089a08d41a0c683101908d60a288c9089a13c43a7869f04da1a0411a86bf0d8a000c2ff825f2eae0e543b9897502520d045fa83451c8109b617b83d90e721404013826d0d8e16f49f79321030a324a136d75708aa5c7419a4235919211341ec869f0eae1a8c2da86810d7e1b14001808f04be5d7cbab8df30196068440c8395024225d4280843d216610dc20d414587b240f4a2394af030a16f4b98893c82271e94089877f19e2266c6a9411387ce0fb4659401380220b2c2d085730e9e023407f869f309e1d5c7968a890e8e4dec3a183890716186c2ff8f152ba636d40898f33028a12e40098cd71c1a2d7428c8be6802710341ec82f711921ce4b748501004e083c6498185033620646f984bf046a004c094929307a62c9a11ac41b086242ba0a2cdb51c32385c5af8e091ba2230c38083d32b11044e07f87432a8217fc3a3838926f6044c0a2416993ce256c693892f1a21044e1f080ff081a0f6417b88c90e725ba42808027041e324c0c2819b264203cc13182c5046a05a40898d771ab22f4a11ac113197635645d84169846a1d0c2ff81290226272c6ac8d7d1686087c1e991f8828b36d43a7840d07b20bdc46487392dd21404013820f192606140cd93211032098c75f8de7028a2fd46cb95d919c505162388735150249ac85e8cc116520a34949409187a63aaa046c2cb0022613c046837301224e142c7957f02d2387c66f8e1318ee38e471387530e4e54141748cff028a169436f4169aafe510c9c285730d3e05a41f0840d04460dec2208c8316e23684728826d17f511062208ccb0df633ea220c129281e21a4438940110123b244438c5886f737246558b9118363a3c136c3cf058e0994136416999e636b473e8e471cd61c9c67c4091b09e02440b48e131bae38bc8008e3882d32a740b44373811a0b2c008908b0b1e0dcc30c958f0e961b1c3418aac86e72a24c278f5b01220dcc66f8e1318ee110471343738122422c2b9816982d233a466a8d010e662ee20b4c4f50ea6138c7648883287a0dcc385816886e731a46418051194105a640194dd19fe395a048ccf31c3e391c6478ded1ce633fcbae8050811b0b2c008984f011a142c28d837301222a549c294430bba163cabf81690dd902461b9837b0a360e3c285984f0b6216842758485152a4a3c9949325091e1c4498d818b033a067c92791bb21a6024407c946d20051c4654a837b071e10c494745b18a16613c2b9858f0bba16c4376ccbd1372335a2d8c5dd06f60e3c285874f05d20f442d88d871b1a2f4427b87b08b6315cc376874f097219eca368be71c1a16c428c8b5c8ddb04b4324c77f1b2117763bf8c7486e7146c845984f0ae6163c32485dd06e62b4465d8cbf19924b8466245dda88655fc2ee46a987a230821b9c3d106e519262c785730d3e613c01c86492afe088c6da86ed15a2152c5a18c490d5e1aa46bd46ed87a20f4c3bf8b208c9315cc2178ad10ae63cb41f084f522f22214441888927a61f1c103451b82d6422cc27851b19620e3c285858f0b622bd4323875f11c6192459493d3199e534c5d946498c921dfc6d545b18d3e1d5c34195d304ea20341ed86bf017e1dac7f7844d027625d40c486050b620ab2324c64729662384b1e880319fe1d8a323c3d107a62c6a28dc50b14be1e947ab83d109e6146c6788cb30e325fba28dc3d107da33fc4cd88011a2e1e44a59416b8efe3872096d46d120a05b4699408d85960044c27908b1e5a2a242b9858f18e202340968169197a335c4dc8c2482d304b463881691b0e312c0b58d8a82d304b4638816918ba31b427b8ad528da2214441888908623b34a1e87c729c24ff45cf41698cf604b425c8c710e9e0ba420683d1120a51b43af8be71b9e293c70588e311c20dc40b480bb0d362d6476687f70a36529c26a80b516ba543408a848d07b6) (q (ReplayFast.packedGroup 6 0xd9477140b985ea0cdc4a1837f148d003600180a90b1a166405c8f81018a08c417e807b04220614b188b8304aa1a0c4bc81f1001a577c215973e801b0bf4a6887590a9203fc567820b06aa13c43ba95ed2dd61dfc0068e9084ab066416d80ca84234c8c108423180f63e041ed818b05b612b42b28159018a116205cc0a91f0216340cc80c5082602e41b296311bed084622c96412e1e34140d040cb8d8e596c76940b98826061c0de82af2e1d000e05480030196002472c858d270a01ecb318f810b324fa43b780b9081a0b6c06283db03bb5cfc2158b82819702a400185490eea57b43bf8e7f1cc2077468640b9895a42fa054c0b901e60b2c2b185590b1a02a43c08a4b084e032c52581d504220f443ba8ca884231dd473d8ad11b8d07562bd865481970bf43ac80ff0706294c1ec829f12160da44f7818504aa1fec43b96d8815302e407982cb0ac615642c6823101520614b8a906f003a031c22c40a98b1a16642ac85610ac608c4179800906f602a4570929b0eda10dc21c931b26020e1419e8fb7170502a61ef818b033e09fc004837b073a02a43b486610ca61db43ab87410e7e0e141aa833d270e116461a8fb7018e0aa400f908e815300243b687570e563b4c7db82991f921164065890b10820d8c38682112f82075421b923f263e02a4995437b883e390c6a28bf71bbe5034a1442f38f021dd4719423185e60674b2089ef278608c43ab841285e7294c1c182f5142a4a844ee83dd04621d5c20993c306f621dc559423187060bd407f840f1216104c1b482310ed10a7e3ac838305fa03fc529829f142a242c43b8f5881731e0405c80f3059615842ac85990b1a15249f4884d08364e141ce946905e6386c7078dd3044638aa179d4690e9e1c0c1798e431b3a2fdc6ef8e53281a509c33d857d20e6146492c8aae85e713cc381874f0252107c8fa852910d2217c3c8850d022a0bcc21894b28837109c20d87751cb9109e1508e3688371dd420d42f389e604a420f91f51ec6488c294921f2336036c434848d028e231478684e905e61ecc42b441f8af2160c6f4441b9cf6371c85d881284570f8c4cd40b981e60b2c2ac858d04564e14004884d0172106c5f68d391ba62304715441ba8d225bc5508bc71a8a1ccc69540b99aa2390c6f48e6f01723002115c0f30f021dd471b8e7b084e371a0eec579234e4b4440940f3811e18640ee82b12b1e196407982fd04561d2ca7f948c8457077407988b5011e1864158958f0d061b1c529822b17125954351858d0ab215842b18ae90dd259140128199026a0bfc20d83d107a61dd4592441ba2ea436c99b93330102001217fc18b08b103ce047861903ba0ac4ac786830cd61b1c34e8a7b14a631c45c4965501e61d2ca7f97471622510c074875f11c6029c58883df06ca435c3ba831a81e7023c30c81dd05621b1cac786830d3a29ec529822b171215642b085630dd203ccb228025024a3cd40d042b18b3213b427589df0e95077604785051712186400185990ab21b1c3428f89279503ce1a4819d07be0bd41c18a5312420ce435986b9089a047c334408f83ba03cc2c6908b0ac615842ac859906920bfc76c841b05fa0ac42a48cd31f6e066420f842d011e191c1e883d313a62c4c92c8b16811f066499b933522ea132c3ba808f1bb110b607f890b1e5d107e1ec8775011e27a4710408f9b6a1bac047441b9db2422c1a48413081e2c441ef819906ca4cc2207c0ff12164f0a1bdc19d14ad0bfe1a486c70e761d0448582ff05fa209c1b48a2f0b450bfe1a486c70e76242c3a0862d2116104c17f42b1873e4e1c499429f85fa03fc1c1841f12160da20eec0f30b1a158c2b085590b32077414f8ed905610c6e5ee8c5b1b725b5c5a742b1a11610549f482b10316568c18d803705225acc33094ae86371d3c36486628563422c7db84150f6d0a7e07985990d8e15643a0858d053d061e7b482b1030d0a7e845826d83323b4a111c47100bd0776079858d2116156420783651dc606666f285ad025b15fc6f240f3802652ec7d98c7101e6613c45a908b0ae6163c0ee8113025a0ed4313412d825a06620eecf2d07c2422c2b988b50d3e3ecca5d814503ba0f1c1e88c3a83bb0ed40ee86830d7e17fc3af88e31142088c7558c871a9a0c0c5fe42239af2369c4618d9683bb36d459b85c30ebe0c0c46d8c4f0c9a31820a2c1450d0605a41d08c3d283614920b4cad1068a190433a889f1a3105165888db5068903ce00980f30b4213b427589df0e960514548416584ea0f6c99181892fe9051607985a10e961af415184eb09da1dd476980d5033a05940978de481e715cc7ce94bb1f6631c40798a830eea365463c867b09720f443af8ff911c6236c0b38dd90df20bf499184c082270f4461c40f3a9763ecc638857301e6044c17e877502421a0c1ed932312f2059c0f894b10f2623940a283d115a241720a2d07d18b5048651197b5169e316c5ee8db907a60994b6792c6822715cc3ba89ad15a2316c6908bdd1b720bac14f981e81e752ec7d980f305fa023c34183db12f207c43ba8daf192239b41e89567138103ce3ba8daf1922355c603867b06ca0c0a047c7751d9502366c88f5d1a75004e1658011309e023407f808f059600440098003011a0b2c008984f0b4215cc0798e1f19be384c6eb8e2f02521c9ca8286ef30e5) (ReplayFast.packedGroup 6 0x136456697f3016e07843c740a381e6023c3ba855900e21d2c3a686e5025613ac27689df01e6023c07f80a319e637b4647948107923012051c55900e21d2c3a686e5025613ac27689df01e6023c2b980af01fe1b3c351872b07ea04bc71380a319f504be07984ed00e21564367874b0e9a1b9407f80af0ae6023c26d97cb025613ac4ef80c5309e10541fa851506921a8c39582b1025e010c23496790fda08240ab82fb26c2227411c8f7f151e3e9c0a781d72ce10ac66eb80a319a904be25c869709a62124766940111e23b24a408cde81e71564038874d0dca04ac2d082b10025023e057855900e21d34372812b0d9e613c04780f30a1e02a47408e931c0e2e5460f85a50cee2492047c573015e1564038874d0dca04ac07f86e70d9e613cc17808f1d0232bc71e8e9328564d0c6b981f103f62e5434183db12f103ce2ac80710e9a1b9409583b70e9502be097855900e21d34372812b0e9602bc07986c709d613b41dbc9df00250dce3ba8d9281e702bc2ac80710e9a1b94095874b0692097407982fb06ba14140478dad1b7e364c6c184f50e3a0fd4bef40f3815e01c43a686e50ab2150c234812b015236b46c98d831a9e2f6a057c55900e21d34372812b0e961b3c07980ed01fe057c97d825d03a61bdcc27807d305e0dccb1381670eea02ba1b9c7751eb636b46df8d930afe316468f84f50e3a1a449b540f38ab201c43a5815f0d8e5e6c27584ed0b2e27641b9850501e508b62ce86c6825f01c4c278dcd0e9a03fc62d83d10d9e36e433a8d95082e36ba079c9df0d6102be6e68dbf1b062f6c38e8dfc80e301c407980af1b5903ce31683b70c563ab4038812f01e6364a097c12f00e2186427a822d015e36fc38e97df08122f6a057c62d076e18ac057422d8c5a0edc3158ead00e203cc6c1412f80e20edc315862d309e3734057cead01e501c631683b70c563ab430c984f0ab201c42d084ed025d01c62ac862d076e18ac756984f002252ec30c808f083e12e439582090bfe1b3c3518573025e01c422a846d0e3a0fd4427822d08fe23c42b68c771c4e0fec0b694c51a7a02bc5b3446d9c5e14947424455950e38f2116c88507f6151c3c988f308a904be2ac8ead002201f44ef812f2ee617647e1819d045a56f406a4455887a213c54344538cf61106638875e887b38f44278e2e883f18ac1db862d1d5a10f42b983b70c3217fc367984f011e107a21ec3b70c5618b42ac843d19ba3ab42d08013025e291a21ec62b076e18b42ac83490e8e10f427e8ead076e18b430c85590b42004c5238def13c910f62ac86f50a82055c1ab853a883f3a047358e731c3e435438e888f11d2536460243b78ab20dcc2c786cf0bfe15641b98573309e10f4023804b0a861bcc2788619076e280c50b8a0b0e3a5f7c1f08407121e26c21dbc559309e1b3c2ff83730ae610f4023804b0a8613c430c83b707c2107c8bc88850f260fec479884f14b64354553441f95162a3452a9791109d0ede2ac84530d9e17fc1b98573309e10f4023804b0a861bcc27887ed00c6018400c80450c5618b430c890f0f6e059c0c28f650316534422083b727de36d413185bd06760b14638845513762a344ac83f50e4a107a22ac57322f222141fd845514b228d42ed8aa688ab2de42e0891d03f6261a229c5590b220dca220cab514ce2a7c2928a24887b28a45378aa30a4a2ae214dc0e905351016542896d15f229245658405139d108e49082f515ad107e34a821f0bd5106e45590a8881f05b42be84bb27210f9610f83790d4e45521d7c55900110e7655b890a86f7123425f92eb08e50dce0238f9286ab238443088e30fe20fec27a867b0e06115ca4390d512c25a349f28509048e126cb7a4345915604ea179c3e508a63aea117c3cf2dae08bc6f842d5a646508484e42c3a7b22612086c10d07750aa66d0829f84621dd46d18a070f02367434f877f1b3e2a246bb8bd31b2e36642d28675124a2d1c341880d053231341e8854b1b0d0a6622688c884ab0e7c4998fb3088e5b2211ac13b021608d2118cd151b4208c46cc8bd30cea16946bb96b91b2d08c66d08a070eea1e043bf8da31b3a2a246cf42118afa12ec34d80bb299a09ac1fe816d13121efc40a881713c603649e98ecd0f8a13ec1618acd27fa074411e848d0282245a101c20314ed069e2d387231fe2230a0c1c5bd055502e60c180b90842108c93b40b983064a1421a927a815f3b64341827507b65b6c155825b015d024e180884c811b15e45fb403b8eee1dd460c877d183900362be857f1c09000e054800d00060b2c0048e588007000c006948f0152422c796858f07c215cc34f808d2ba600ea046c77f01720dcc0468631113d023668e8ad11a7500ee1f080c50efe02e401d9393078e1b4444f808d0c820d1201dcbc91a3a34ec6968ad11a9e10c4215846901263a6401d40b99806354c70e8dab1bd60f1c33d864b2965003605489010b1600342d091bd0332000c05482110eb20bf40d38231264609d40b281850be222cc05c8fd504aa1e5c8d796eb0eea2b0c1e88cac84ab2e0c193877507a20b52118c0a9000600342d08199237a08440d382fd04620954a6d87972eae035212acb830eea1dfc72742318eb20ef422c86590cc2590449881a0834f1d648de819907b6062c22c81a7075e0d6c769975711663fbc09a42118826))) (q (ReplayFast.packedGroup 6 0xac4c2793dc8563059c640829f2daa30bc09484f70af22eac2018c5709725a1405d8c66853f0f041ed8781058222d4c278c810af230bc590867d0e9e2eac1328c5709722b54a368519110a1bdc3808c9f014e175464b427b80aa32b212ad2af230a06ac90d42339d0216bc764410781fe4c845da96dd07b2250c3ac842d07060f6495087591242041c4f7894301fe0bf49908a750cb209ec485971b06d2111c30b87fa845719ec76e421b82124ee2103c5cf13060c920e5c101039604da0f0c32d2b4d075eb208d6920de14c449041cb8a620c8a0b4c4af15b105460a88b38828b0c140b99322825b30cc63c809f1959021e8f58437241d01c60088071010e04b404b814518b6321464d84b90af22b545118ad1110a1a0c1e089ad04ea5c9a0a2c09709ea1a7c796908b116a0f842b98169074245e444287f1028a136cb468457187904be27695d2825b021c0388011025a3cb4845808f0ae604bc5688c49096a3142097d08b0ae610340978c4917361aa46a7898d085d04be27a908b0ae645e444487c7110650f444287f107c21a7c09783d30862072c58c412f87821a0c406812f004e0264aa841cb93a62c3c58a94e1130904be27a917911121f1c44293d3110612e41e0868304ea08ccb938505040e30aa096cc5b190a30cc2bc8ad507da08ac393812915a2220c4448c4707820f4c215843110061f1c59281cb069e09d445e40978d0200dc311839f0e1a0d247d98ec32d9209544eb801b13e6143c677408780e2021c8458573012e0f4456841219d92220c4309343062a258204bc08f211615cc79683e10e06004414f83d102d222d404b854b1976028e39384c4812f18f433a80ab1985023e845869f1f66164c148408780e2023c0088097053e348404380a3073e59546c28b891b8211c46a78bdc81470f4414f84f50e0636e42d289c10156236c666941305fa15ac0b393230241025e03883d1002204b4568408f80220bac9c9942b010f15e414f4071802201c479683e1010e023c1548c7b1a8219ec1818bf4811f023c61d8c61189e0f1c33d94b311b619345d1408f87c20f448458573011e52cc47188e111b61fc4766932f012e27846928bc3151212dc34d80bb1a9a1364755846908e217fcb3c89e6812f19ec27987030e9e0bac181956927ea25645ef8b0317fe2a24341905f0145023e5058d1717aa2a241da8302810f22d4796908b0ae60f843818011010e2e242a78469011e13cc04b8ba318c230a462784b70d3602ec393812909b2219c2954097876a0f443af88e311c23b344018cff19822ecc67f8ccf096e1a6ca4c408f855231ec6ed8bf51c7e0f4425b869b017616cc4e040878e06021c1548e4118f62fd4671867b07a21c9410f821b0ebd021e845857309e6021c5d1839b18c23224614869b08e204a40344087a11615cc1e880870d862384a5989c114162a246d240879982333c6768bb3296612dc2388693017616ca038c7030e9e00441a48e4930b236bc648867b07a21d7c47188e111b60fec430932f00e2355c0438e7527ea0b9c12a8e6d08ae249ca4340878e0636bc33d875f11c22a8c648874f0d3a141453d93c91cda28b456d8b7d19ea1a0c1ed82fd12f101c6b178c0680231564c2786cf00e21d343a586e701fe02bc00880870b22337404b808f20de1b1c12e833d032a05fc0cb83b9023226b422990d711b604ac561812f07ce355a097c8db28260704b92412b8df2388208cce81195e38f4a158d7281e7388463c83d1120902de7ec92da81472e945f58bfd14e22f12043c7750ab201c43a686e50e561b3c3a580af002204ac2c8853f08d2025c66e80ff0dee1b9c28a8087011e1b1c58e825d11720cf4c17817f032e028c2bf83b9023231dc1fa8d3d07864cc2051c6c7117260bc28a8d810232387a047c55900e21d2c008815f0e9a1b9409584eb09da277c4ec85050941021e038874d01fe1564367874b0022164466e906f012e613c71383f5010e30fc18f408786b61052008c55900e21d2c3a686e50256613c0518011070e0cfc363825d01e602a40478573015e03fc37b86cf0a2a0d2439580b7010e2c740978ae913be3b6406480e92b2660d455881d708ae07846f68c8f16f630140fd80bb2291078622b86770b4a3b2429292592686221444182470fe2174c43081cd12c224dcbb141d79bea39ac4e98c0b0cfe1732097cb1d0a2a1a8cc1784b3041211a408c8e6b1d0a0fd438e847e8233115c08c81d71d9204bc442804111d62b220ebc7fd1ce5046647888ed1d9a50047648ded096e1a5c54b84d8810f613c7ce80ff0dee1b9428a844f08ce119424f8489305e008401287ed04123d6c8508323118e59cc789812f1cd637b46478e7307ea19dc25b8697129e0464427892911e2075c1fd808721aa1e9c303879c825f12e427a8ec91e92221444187930fe2218447985110296154c43c812f0cee14949a184c3098e035c16f412f8ffa3a12043c7f100ea130c26384e1010e028413f9746816f3e742b986e502561bdc70f8a651c4e375c25c83f50b4a19dc34b812f091260bc05b8e2f087a113c232849f0e3a23c401080250fda5f7c1fd8ecd21420c8cb3984fb0b7e02d44a789290c0e524a097ced916ce24945f840b78d2e16945328a610ae660bc2598e2f087a11a429e871d0bd2181c47897df1d9a228444984f909f6) (q (ReplayFast.packedGroup 6 0x36240088b5f0cfa2fa4132874f0eea388404788b51192374439c8cd91f82576470c446d83e207ec01b8e1688cf113c70f44658d3e0d0222ac455214a388222acbe907b20f6c70f8c6f16be113c45a8cd90efe0ba41b88e1d045e023c70b444f8f02386a162c1590589041e2c880a8802b00540834447802a29da009c01500250b2e00a82ca840700541014003802a000a054c015015110f600a8e76885f00542eb441f802a42da20bc0150c41101600a855c8807005477243e5802a18921ccc0151e290e3600a8ed886fb00547ca4379802a3f6a193c01514790c9600a8eac85c7005428142c5802a26a215ac0151205098e00a837c84ab00545484231802a2ed20e1c01514c505de00a8a4681bf005451c40b7802a28ca058c015132d01f600a941c80cf00545134065802a286a031c015141d018600a89f6809700544ef4049802a27ca023c01513d9011600a88b880530054014401b802a01f200cc1af226d005e25e88b2802b005400c87750ec201840248062802b012c00d8015002e165c201847100321dd420b8060802f006c0228047002e1162025c44f003101260088a84803701240bf8185008e011400c804b0162151419380650b0a0d1c00c858500360114023806711aa118428382548163166400a406580321d847778a8480c702c415a40198032018c030c061002a019c2774063a11601262c78014803329bc514801509b62a8c5268ad312e5005e2ce801580c600547578add0eea2b9200ac063002a3c04160877f15b9005600b80150032006c0248e950f022922024c1c300924fe40328a7d14f2276c53985a7016e5ae43378a8480cb0054024801702ee070c030804b008a011c0328231016e11c405d8a81230e0b8c06f915f0f7e1ab44f84231a7f2279c54684f72852257a0e1c04b008e1624b4f40b7816e255206fca930f022a7a05bc0df12c501260e193f9016e2afc4b1821f27f22afc0258049008a28fc05d915322aa11c42648a7d0b12455a05bc0b70f0225b205bc1c3016e4fe40248045059e1e045658a4901760f920e1c1c3138a1e044e741c3881610ba05bc3f107c21db405b858912a902de05b896712c625449fc895f0a2a037e00480df12b6256206fc5ff0c021d0c386895c816f0f844b1895127f2257c0258045008e0194033872b0c1218dc652895508e246340e1922080c702dc03180de816f2924031c063016e25b420b8231150a3cb400882b4846308c4025804508e202ec8bd423187e225b205bc0631e5a02dc05880111ddd02de0318f2d0096011428a8583016e162c4a340b78eea0fc44b94063888e018c16280b727f2019403390bf0462613c131877f12cd098e00a801b097a1a7c3ab806100ca0b6c34183410cd2098c34d93f907c20de48458573064a5ae43ae889e864b1b64a1442318efe2a6205bc2c500c6111c00a801b097a004434f82910462255405b895d0e020c941e9895930de2532192c69f12920d0448440b78d3e0a44008823112aa0f1c19280b7129a40b44ac432587321032118d3f90d3e0a44202908b0ae60f8434d8325081602dc1bc838d046229cc33d96b8880b16942d38aa6871b0e345098a0b0cea5ae21c6c26b0d36245440a88852982469c4c9437993ce519c4ed89e108e22652192c015003612f41f0806100ca10341a082db0d8e17fc192843d136d0c966da874f064a2a9c5098e2513a50c962d2867501760c94163892506f22a32192c92b123e256c49142c580c61dd41628063082a02dc0388a6e858b018c058c77515e1018e22380b100c60ad6576877915f1018e9fc869f15da2b2c03185ff0c061afc3408ab480c74fe4565984f150a11c446188a310de2a145768063009601140338a670aca15349b890b926ad02c6058804b1712111c1f08acb15f21a4c0088a25150a12dc2388581136a60e44788ecd1142136446185ff144a004457c875100962e2456585a712da101415a8a531126025c33b8ab481631a7c1488ab500962e242238049008a011c0588acb016e273c4b6821f017643f4094984f150902de0248047083d02c64d2804b17122b2c0318049008a019405888b512da0e344e780bb06e2087c8a740b18d3e0a444ab806300c2006c0328067058a17fc35f89f908c628943418325016224e41ef81fb016d0b16162868313f20c5c49c42c58d3e012c5c486c5058a2b2c4fc869305d60c944b680bb05e5111e52480df888e037c2278a4d14061a7c1488a35145628c44978ad1024203fc4c0444f8eea292206fc0df088f290c3bf8a4881bf15cc8458a4d0022037a21ec9bb12b626f220bc417159510be17e890e885b0e6c986441f8706155220bc04b00921a742fe4403809601140238c5487931cf4a0343b98eea57b21dbd139036606bc88343ab8b0e54f21d3d73d1e2e06bc0d1924e8737458c2659310870f0dd41b8827a869f1dfc59e433da0fe2fda0f4c1e905c50c961e189a486471a64bb3431f8d1a12dc26f84d4860b1dd44d6430387423162158c8dd0de90a7e3408ec284f732ac646827b190201543c08cad309e0b0213dc27b188605b49f583c70562205c3c9829e85bf05b427b82ef07f20eac3ad87ac856309ec62183a717550a7ea0f959884f732ac13d8c8d053e5b545d58c2f0562554416f8c810e4e04a463380bb013611a423896cd193d0b7ec2786c08563) (ReplayFast.packedGroup 6 0x16ec0f985b900620bac13f87090b6a16943a984f71c7a208c0fe85230ade238c3d1816f02e21fc43c584c3098e1e9c06b9602822f1e9c410878b0f4613242f1847881f7073400080070016504cbe4400b9b2a16e408b4007823a09ac5ee81f52826047413782710c9e19040e682eb025609fc00087090b6a001c5368a691c7a0f2c0fe88e311c20fec3fb85c7063a0c642288149001603ec07c856e8017002cb0440078b4a1d4c27a84571296521c4a993431046080c44b851d0e5a211443284c307ae035c0038b1e823b07342da81e509ea018408e88db042904760f284f500c219dc25c8a6914da13ec27c81cd05d6000438485a50ea64cbca048e3d0796263c3af83a911c205c43fb896b063a09340a4811d0f5e1f5c3c387a10bc20d0c15c822683cb073417587090b4a1d4c0fa81e5104507d60e685b5111e236c0fa9487042b38f40fec3cb08a507d66e683cb0fcd07960e681f5282600042d28753097219dca0485df03ca5f2471e41e58cee1d4c2d284b928121a1c0e6941305d600042ff87090b6a0f2c229856f1122238c470816f02e20fec3fb94870b8e0c7418c8a6d1c6211440a4811d0bf21ebc10b81e50f0d07d66ca8dcd0cea29c2095c12b03e907eea0981f7975236120facdcd169e07342da944b11c6029c18d412b839a04ac5b48e3d2896238c05396d717e504ae00081cd025624ec49f8b9503bf115c33b84b90e120f443af822b11c623841fd87f110c2521c263968d07ae07e4041849b01ae3c22095c1cd145a172444c87e52dae307a000c00130c604aa0e0c4bb1b09045e5388dcc820715e4b78400183be14942bc81df039a04ac3c1875309ea07d429285f30e1212e415e80d70932435444794132e4a225c432896107ae115c08b808311321f9426f85c50b4a154c43d887310ea21f4419947901425e540e081bb03f6040c164800110460bb418481f708f21f244b8878683ef435444c881f111e19b4b3f8281087500060fd90d511321f94164855310f61f6c43c888f113619b436b88950bca1ca4344967f04ce0ddc00082210bd9040e41987ff0cda0a14081830b062259fc394847906961f240208787043201720efc12b0d462eea095c1cd0e12077c03086771c7a07dc1e8875f11c60fecb7181f107a21d7c46d8e3716d21a0c095827507b60ab40c482d483bf077c6e38dcd00e257b20fbd4eb2895077e0e690d503ea223ca09972509ea17cc25c8709057a126406b81df2c061eac42d81fc83bf073486a888f10622384a258e0728265cca0e6c5b518b626ac4d38c790972115c56284f5039a07d486a85f3057a035c44788970a921264a0988652e4a25841eb80832f1e1ed442c87a90f3e028411c827f03ee08540ef81fdae66139a0efc27f04721a8c16882cb25ee4b4caba92ce839b316c6358c79039a2214b92886312c216d456283d72f1e1ee443e845709ea142424e98732cd1073663c867708ae12e41fd87f1290e130c9f2824701ae126c0fe8085039a1f440ef41fd98f2115c33b87f127ca12e426180d707f6521c0fe85b5158a269c4d585a50ba61a9426684e71e822154657947907ae2174430941311c25c1c3af828d2c050f5e27a845712c2052c28441fd8cee31e422b84b9134e26ac764852524b24d0c4428883048e12743f8886109864f944b080d702961e6402e87cf1116077c3528f4116022edc30841df83be07340fe43b589e223221d2c0bb22c50e6638a9808872315043798368864f347c0908d2f1ad6023c6ae85a50d3e19dc1c88d491aaa24941938b3f0d0634f450f86be8723613c6b5428f8b220a3a1b9c43d00f20e62147c58d00250486090877f179504865e48121179a1dd45e54121977e2f0c147908b011e15cc5e28bbd17825ccc497879301fe2f2c4728b990242114a193c5ff0c32256c4f3428f978e1e045e542038e0e5e04284418186b22462003c00710e902be0328920815703fc48540619b261e046c780af17a20184689984f1b0e35d451d80be80c302bc6c7984f1b0e02ac6c68bd10d2a22d465e821f07d601845a2881d0fd64fcc69b8d7480c302ac6c780af116a32f434f83410302312c07f83d7207a5b7404581ef00c218120c0c0af1b1e613c6c38bd10156363417483711c2235d2057c3731b29003e34e84eb001d02ae6c78d930c9218642828b891b2659541cf8d8b0b4a1c041b98d95211602bc05f8d871aea12ec0558c4b01fe294c50085932c8a1b1c01393c681573cb41f0908b0ae6060468988b5015632f20c0c16d05d60f2c1d2959882d7143c06f9818825f12dc05d869b04d61d54163867f29a60bcc3f486db072102fe70f844f017e34d41e3877f0eea3874710808f1ba2362470b83b517d2193438087e2817f115470f816b017e0a3c66c40bf82d60cfc05f82f72f725b740ba814504ea387c22a88c9025e3f04b6f8203064e06041568683089d04be05f82f702d60cfc464814508aa40f449696dd02ea2fa470c808b043e07bc22380291c12112c09491fb08e2374205fc16b18de119c66c81451c3e11545f4875907a21e043ba8e1b1c421a0c34f984f025e382409d80bf0252440c05d8dd088cf05ac70f8455051f5f1c541416b9c3e0a3c0b543d58b7a10bcbcd428f96be387c233847318de11b41ea87050cfa2fa413282c70eea0a3c71087e1116a1fdca868cd888e7))))) (q (q (q (ReplayFast.packedGroup 6 0x169c2d2810120de55341838fc50476546a069c149027a3f740848f270202034c11d954d1f890426027904b092a05241ad9033027a3f7419f804d0b56169c2838141105e206c3ed87b9044a08a411e82b71ff63be407191cd0211052609e8fdd009e412c19f85ab0b4e405c11f82250fb220ac0a48f27029e40e40a9c4950281053e80b813d1fba08fc19f85ab0b4e08943ec87cf02923c9c0a68fc51f5e013c82587dd1116051c82b84ab0b9e5a740138462829b16ac2d2831304010526027904b202e0cfc2d585a7027a3f7411f82250fba222c0a390571d52034c81c906f040e2462069c33f0b56169c09e8fdd044a1f5c020804f2096013401984950f1a06440cd8f9f01a63b120a3c5a70b4a1cdc126849d0c1d05062d485a50a0e117208bd5151df1013e7548159009e05040a38fdd06ba405c7d78117049a091412486e50a62415c7e28ffb09624f240f3829d0aca172c30b907a828f0504754823f047609040a390171f8a415c298853706ae235c2588330828f08fc12090172cb6415a0a1c1b320a105060a18141067e16ac2d3813d1fba08943eb8041009e3e7c793802f009a5c3c01296c92072166482280db09261e320a1c141067e16ac2d3813d1fba08943ee883d009e16a428a85350a6e414481f964f08f641142688ef92a2a5a840d04141867e16ac2d3813d1fba08943ee883d0b52050428a85350a6e414481f964f02dd050619f85ab0b4e04f47ee82250fb201040278f27005e16a40c98f7901f204fe3c4807f0112555477c413d86ba0d8c80b8421206504ae1288046823b14dc81f8043009a0164248966a822f3aa411f824d048a3f7482b8fc506c20ac2084d51f1ef101662d485a70a2a14dc81f849108ed015e11e82411ff60ad482b404f9d52075a026c5ab0b4e015c0268f9f028e05340a08f27202e3d3c027833f06ba41bc7ee95190255013e0268f9f02823d3c0a38f27029a405c0a7904b027a3aa40e5404d8212013410d8f4f027e05e4793404d8212013480b814902863c9c6b48f4e809b0644793813f1e9e052c82581091d52013407f841a809b3de40c88f27027e3d3c0a5904b01f2013c02680570b5616a40b88ec501ce016445387d70f0e022477c8117023a3f7202cc1092cca415c02c80570b4e16940a9417182123de40c88f270296412cb32905701f2013c026805900ae16ac2d485a70b4a020c3c488a902a7183c306872b02a60e4a0b7c59f2089054e12e9866825716ac2d2812a82130424825814b03223c9a095c307065a04aa084c33f009e013402b85ab0b52169c0848f4f027e3c9c0b78fdd044a1f640bc815282df04247a78143202e04fc7938359206605e40dc8f7882a73de407e878901060634762412b84023f12084c33f009e013402b85ab0b52169c0a98ef9025603d408481011ef23c9c04481490f12405c3ec835d044a3f72095c33f00b2015c75485ab0b52169cac695530a2a14c481f892108ee20ec3ed82250255054e02c80571d5216a42d380e1055e5634aa985150a6240fc490847710761f6c08e812b9fba0d7480b906f02923c9a08ec5ab0b4e089419f80c1003a42a208bc35d2aae3a8a07dc8050252160c238864481e70b0cbf040a187fa12ec2be816d2d721b6436686d30db60bc2042c77f1959002e3c08d72800f32a43c08cae8003002c03080071a7e0734095800105fa1c244fa8e3d2d7e03ca000c00b00c2001c69f812b0002073467082e91c7a19dc25c870907a20dc4a5588e311c21fc43fb8319210207c42638bbb013a09d43418ddc801704ac0e684f5001612e407d827507b602845d48457110a02143f89727120e1a0c75240a1839a1c2400584f508ae000409580fb014214243988e071c0a04ac07d800b039a13d4042972502ce4c8c373870908ae000405090d90a1102861ed827508ae19dc25c84f504fe17fc38485a50ea6218c42e83fb0fe25c9ca09948727ca130c32986832e4a07c40fc809d0106035c0b382a501424c8caa887a705ce0bf441b8823278e17e40a981170c021c9468441178cee12e422b84c309363a7c65a861081f704ac005800704fe00040e689fb13fe077c6b9408588ae1c242da888511061e4c1fd886111ca521c288831508a5002e00081cd001616dc3848dcd03ee1e4c47286788017001c690812b0002073400581fb10b9002e3848dcd0cea002c2e381fb111d002e6e6867509ea1c2428885090bfe169418a830d0ebe23844ce872d1b9607046e686750ebe236ca0988e1028a0f6c2a484f50b4a1d4cb83856902ce15cc28b9323213a368cbd396730805001e00081cd0e12001c2dc800b11b602146e683cb0ebd021600588db10ba20fc00080070b7607340fc85b900620bac095827f0e1216d425c81fd1c7a13d49f2896107ae142426180d7062a127457b879928f2580c05080852d75002e00080070b7607340f985b9006204ac13f85b52826002c25c80fb14da045c71e83cb03fa3fe48bc88e302de05c427c81e4822f03ec53681cd000204ac003800b265e16ec0f985b900620bac13f87090b6a16943a9811d022e208c27c84fb0ace38f425c82eb079607f41d488e304e207963f8878b0986131c3d380d70141045e53684b928261b5471e81fd0ade238c0b781710fe2130c263849b01ae045cb01411d81f629b40e680010256001c00584b92826) (q (ReplayFast.packedGroup 6 0x13fc08588fe806715641b34031ab7a4e6c3fd802303025c52016c2f92a3d00ae016802b1e9e00f47cf859720a207140dd8032805b00fc018802d1f3e48cc21c8ffa807f00b47cf802b009a3d3a018c02d1f3e00ac0238f4e805b00b482580311ef216540158f4f03764142018c03100563d3c82881c52b3a3be2018c02d0b2a412a016c02d1f3e00ac7a7803f1df20714018403f805a3e7c01f959d1ef100fe0158f4f037600c62c89050805b411424c804f1e4e00bc018802d207200ac7a7883d007e595481f404f80563d3c0d181851ef100fe2d485a70a4211da016c03f209600b40a98f2700563d3c0c28f790322068c7cf403f809e411401f804f007a4112027c5a90b4a00b4249845b097e3b1402781951f3d013e2d485a5005a124c22d84bf1d8a00ac7a78189008f068c7bc403f8b3e3e7a01ec02b1e9e068c0d580339ef25a8477c402d806600ac7a7882f10521f6c0168f9f007a122402d84950926125c825904520ae00fc793804701ca01360d58ef8807f00ac7a7803f0b5616a407b8787035601fca958ef8808f00ac7a785ab0b4e05741318ad9202e370c7ee403d805a3e7c40d8033006300ac7a7803f009a068c0d581ad1ef23be481992331ff6036402e8249047a092c12190171fba415c7e281e706b226fa016c829006600c401e904b0a0e00b4793403d905e1f6c01e882d0f4e206c414803300563d3c01f804d0b5616a42cf9045008e032407680e101ce01747fd8ef91d8a015c1248243014a02047ee90171f8a09fc3c381e101ee3c9a023c59f208a058441787db007a20a4419803300563d3c023903f2c8616548284047903620bc0158f4f007e01342d385a50946229411c805d01a2037477c8ffb1ed63c3c06f825720ae3f7480b80531f8900f60158f4f0b4e125424984970916412c8229057207e05840778169085e3b447ee901714d63f12018c81b0f7200ac7a780312a523c9a018c829006600b60158f4f007e16ac2d4818d02f23b147bc808301fa1e1a015c04f00fa013c016821b1ef203e40159039009a169ca6f8515006220d421f903f0a6e412c283953f02a500c6027802d04363de407c802b207200cc2d585a91056054c8258537207e010c09f402d9f3e013c01e904b2c4618e47bc81a920a100ae0278d69005a41140158ffb0b4e1694023815529be4ee40858031111a1f4c02c90570496126c355860c80b3007401180251e4e3aa4044901706fa09240a6969d1f8900c602780472772042c00e8023004a537c0aa80311ef235a47938ea90f6a016482b8089202e0df4b4e962b1f89022627f83c9065e030a02cc879009e011ca6f85151ad23c9c017802b1ff600b482280dd009a092c08e904b0e622c7a023c02b1ff610e47cf4031809e086cb118031209500b6016904b009e42a4012824e805b129c0158ffb008e3e7c016805902ae10cc80b4059809e35a400d90e901d60682016c23900ee01cc0238f9f094e00ac7fd804f0b5616a48748133027235a47bc801d01ea042c793802d005e405c17189d920ae3f7424e80410182244c77c80890f0d011e253802b1ff6013c02685ab0b520554520821b01de08e47bc94df277235a400e80f502163c9c017802d202e0b8c4ec90571fba127402080c11df2033c0448ee8805b3c9c00e82390b4e1694016905704b605a47e28fdd06261f3415980c11df100b6793801d0a2a129c75485a90b4e12740a388a7115220cc3e78477029a40fc7e285d10f8500ae027802d094e00ac80b80471f3e055452080b70472095c82b8fc50b3e412c0a388a90f9e053403e4047805a00ac80b804f008e3dc4793803d20960b1464a823904ae3de40718fc4808f00b40159017094e011c01e904a808f03c40ac82c5016e3c3c11c825720ae3f7402c8fc480570974015403d83a6013c018c549002500b6023802d009e004a016c0471f3e034c80b9045009e3aa40ac84a9005a415c7b58ef9006204dc4238564806314d40a1402d82b2036c027804d0b5616a4126849b00623f1412b801b15d203a477c8ec5007a00b4aa78081023a1e1c07a8136806309340278031023a32547b88f791e4e038e28f814c808f034c80b804f01c6412c25482b5008e04ac82b8fe904ae3f747e293e900b300c42d385a500b20474029883a81c703b40aa80d3202e4114026849901c63c3c00d8fdd0472097c12b804120ae3f140a38031111622bc02e851301a23b14af98ef881c712640aa804f0b52169c255849f20ae40fc0a388a71066304a069c04f1d52097417d407d9ad23c9a027c13d1fba05240ab835b2066034c81c804f0472090411e90571ff601f407680e302823e7a027c1011e4e00bc0699039029204f47ee8041009e412c19f804d0b56169c11287d70fb6042412c814f1ff600ac82284992a9e1e6c76280d1022d00ae25380f10055053e0a4810904b20cfc2d585a7027a3f7411287d702023c9c01780d320720d6c8198041009e412c02696af208a129c520802b1f3e03940a0c1b11df1042619f85ab0b4e04f47ee82250fb21f3c06990390292055c027904b0b4a3f140ff827f0212126424e904520ae02dc1308ffb19460a247624109867e16ac2d3813d1fba08942d2814902021f7444587db1e4e00bc069903902ae0104027904b009a1e6c06482e320ae1cc43074101829204f47ee833f0b56) (ReplayFast.packedGroup 6 0x8c4b8b407581ca0bdc19d80750536068203ac2f706760cdc093811701fe01f481e90612eae0b6c330811f00ea0a44abf83950ff608c4b8080e080fb045c03e80e0826f52ec20a407d882a0bdc19d829b066e04f41c1875901fe1bd427e92330a5e14b428a97430aae045c2308b83026e0edc08484312276210cb9c821300f904f617b83372e8648cc09a8065014a06645c18137821210c48a0413581c2045e17b8599026a045c0788127027a0cdc2758136827b048c0bb4117826a039409e979b20c2035427684eb022e105209ec13501aa166425784ed026f045c009413585ee13ac1928127025e0ef4bcd83d5219504ce2cc8012825f05e44a28259066d04ae1c581231279049e12e88fa823b03c4ac2411786fe0e0400d40e781ce0382085c0890e95000673d80011d19042608487750efe283460e410982121de460d80bb1c05042660f80bb1c0d016e02d902f1d01041e0838dff0ef6381a083c7810eea3802082cd6d0eea35aa080cb8f0eea2e3207ec6af0afa32c207cc59b015103deb9d8ce521c606bc1a340ef86660cec17a966281db15642cd80a9075e196c052858d0b3215842b185490ef6398c71e8dcd2a0a03bc119925911063a4c430943d0e1a204c6878d6306f203dc22c8cd1030a062c5c192a10862001c95d870b01d903dea6d87df121503d61fa83f1183d03be2cd858d0b320b4c3a08ed281db12fc28440eb877240da073c0e701130224072c0652115022604480ed02be076c12a80f5070a05dc075869d01c903ae076815f03b6095404480f5070a05dc7d9804b002203dc0139713011203d41c28fb3002203b40af81db04aa012c0bb80f7004a5634076815f03b609543a186e702fe065c07580ee81ef121cbf840ef882603ba07ac0ed02be076c12a92fb0459022607681db011103be3a186e706d903b607084ed09d6012c00940eb877a09d4b3d979a81d31a0c15640e78e9618ac316832481cb1b1c35f86832cf5038e1c6981881bb158c2b0838d1dda164c84540a58b3602a42c6908b0b32152400880e3014a3a0471e8dcd1cc613d48bc925911063a4ca1e957f1c0e1adc74f40a58b3602a400880a51c8e03746f140a58b3602a42cc858d0ac2158c2a480112a0a029407280bf1b5a37b473586970e0e115c284885d11d20fd4bb340e58b3602a4008983501ba0fd46c190491bad0296a82839f0522188c01b94c308c21a1c7db8257071a009456380a5026a294c4058cf307ea22da071c59b0152163484580110cb5038603285a081bb0fd43b0858b0b0e038436a87150e3e1c8487b8ce9110a4f4c3bd80dd1dc6085c1ac8f55069a2fea070d7df01bf13d427b8e1281bb1c7c7a98e5b0a0a397a06dc01d00461bfa06cc0d90afe16145b540d996fa15e45b940d78efe09ea068c5990b3a0b2a042d3e12b3101962b9858d051e163c2c882cb010a019434f984f2996034406c80db01ae018427a880e81af1a7ca6586a301ae0c9c6a48d3d1aba1bec6b740d781ba389c27a80d681bb19dc06e80a11bc6375ca1586fb18d252ec70140dd97f62fc406e86fb0d06563c60d40db9f9602fc6d68e471bda30146aa8e6b01061a6c1358b7b12ca1a0cac78e7c81b33f2c06c8dad1c8e37b46028d551ce639ac25b80bb08e21a6c13584d92876527206cc0d91bae018469e8bf11c4e19dc05040d99eb61a7c35184f501b603642ff86bf0cd61a0c4078ec924b222143c980df064e35242a68d6e81bf12e406e826b079a1f2c6fd40ddad822c2a06cc525055203646df40db81ae357206cc95b1b05035e60594291be9034634f876b07c2532c04786812afe1afc36285ff20c6034406b827b1cfa3724a158d6e81af3f2c37e80d71c8e37b46aa8e73191e0bac0d340d789ea035c2d3871701b22f946978c69154a407206cc4f50dfa0a54442888311424df44618c8305d6352206bcdbf194250ac4f340d18d021d5c43689eb2ebe1134aa389352c9209f4b7d4065810a0344703858d051e164416580d300ca3a9a069d4bb1f66014a032c5731c7a3a046e68ec9110613d47ce85910b1a0b2c2c786fd176e3a4c340957f1d3e40049be8e6305ce01946b99429183d01966e68ec911121f1c44293d3183e534c6a780bb07e22e54234932307b6059c0ba897903a2081409380650a85021608380d10b22163416580d301ae15ccb75877f077212e47648ad1110a0f041e983d1078e0fec3f88b93010a35c4341820b04ea5e1206bc5910b1a0b2c069810701a240ba069d84f000503463ba80d1017e1d4414785910b1a0b2c2b98dad01a6391ca82871f180a536447888ef07f6016c43094bb1f66323c7358709121a115ca43830d0515034e06885910b1a0b2c008805a81a31d842c8858d0596163c2b987750b16004406980d10e2a1c747018dc91c723a6c6a7869d2afe11a474789fd0bed034e0688715183503463bc902107ea380c71c869722b9033e1f286c6819317f4b2c85f880e701d403980ef01da18d2061d5752f961b1a060c723203902de33d84b9128102961069145004e11841cf406f80de521a044c0ff06e5020e1e2812e8103041419e407d81ae0dea02ec2a11775016e3ba855080b31c1c1eb4057880a3d12029ce9300023a02027cc591a3e0ffc5ed404d996e0ff45dc404785461b9c15a8744807f389c69e8c770bce2d9a01ec1330272))) (q (ReplayFast.packedGroup 6 0x1dfc68e403982220aa468f80c71a36023c68c87010cea344468b98730f2623943af83d307422ccc01c80dd297504462c480c72116346a063c7811a3d024e0498e81024e355c1e3811119ea19940638011017e5e8472441118222324417a809301fe3a044be94bb14a60d2437a85490bfe188c2788e6d017e17cc6d74127824e024a0a1d6dd207a0f640a14127824e044464883d901fe3a044be94bb0062275c0ed8048824f024c0888c9105ee5ee406d83d9022e16f4018812703b60b6a0a1c9b300610446049805b1d020c1c03880be81c7038c7314105826e0b043bf900a811b023460040d18b0615f47214019838a0062067c05b019e034206dc415295d015e6b582ef1a0d00fe37985012d1e0cea01ec03d030e068424081bd03ae46f42d0403daa2a06f2005c00b020900ee2c49385007a044439582090b361034a5d80db0f8251f4c2785150eae07640ed812506ce550c1b1835f06b61fe4499874b00ae17fc12d859d032e065401d8db10abe2bec8128b2312f63ceca26803f216211041aa86ad14e2356a01fc143204a00fa0a1c7811c4631cc69c831716c500f62c48a4b00790446c27813702860b02083c81711b61e4c52240f581ea2cc43ba8b2e81eb03945968781165d038e0948d0e81975d24a6940c785063af46ab40c38d3a006c30e80e281233594747407f902a58ba035c549027d0016032800480435bac0354005807600b40028107018e00842cd85990006196c065402181d60084001859d03b2076c0ca819700fe1b1c2de97f50afe17fc1f28090804303ac25c865b00d601fc9898ec901c203d4153888509b61fc401093070986030c31d97ff1ea64572083c005007600b402d80c7814a042c044862d0c560c941364091add61dfc5c980911d21001601d8011005a00144be80c7019f1dfc00640c78076004401680eb000a25f4b75807f24fe10c4568407f8b3a07640ed81950d8e4c4486783e5097e030c9834005807600b4068807f260e030c00280c70b3a07640ed80ce818f1684275957c800b00ec0168011000901fe016803b002201ac0688021262600162cd859900090086010850724fe06448da406b9c721de471e40218a0e46d40ce818508624912002c0d126221a8c002806b01d90016a8a80c7219e008403f96c9000a4c1a035ceb52b5a01aa076cd831bda375c7018e0707322f92068c3ab1bda15fc703406b885a133c3f9403b805a01ac1658093007603b409b403b859600ec75280f9120100ee04980d10eea371471a810700760e6416041079c6a13d47888e5b0e3e15dc93f84252fbe37fa035c02d00d6024e049877b0f023a02049ce7b0eea39e2035c02d0322166c068806a80171dec005406b80ba041c2be87c1029900b607280d1004a4e1404987690ca6198434381470b3606540cb819102fe1f04155811100d64e140a4857d26264c4492591b5219e05340a584df005905263a98f3d0f0237ec6c18dd716b62f9425c96c10a3234bca478cd480d701ac3c08dec80d71e046028dad017601aa088c149022237a46008b7701760f4c8ac4111829e37e46e98b571afe2f842d383d304ca182c0889300829f51340a78e2b17da2d8c2d38924829f15f40a6d313085a46d42839655260d052673c8e35182e37fc2be839b1a9d051e012938501a202a41658f110a92002472d8e971cf204fc6ff40258b220092049c0e5026e0b040498a4b02871dfc0a0ce791ad638d460b8a371bfd024e07281370582024c42697350281024e0729861012600f63b486610b3607640cb817f077a100c373803c812704dc009855b028600f487480ff071e024c92141439e3e4b0c75a41419b8a396c73c98251c6904fe3918222827704fc42640c9a58644dc1d89134804b16341654023827204ec03b802500464f2c064413d87fa04f209bc781026d04fe2bc82de827b04f440a8885081d04f613582be826f1e0c70181370afa120a09bcc1b01760fc4351901f120204dc72f947d0d423a6c09e88510f2a3f3c15d8d6f043e5f4c685413d81760c7c7f64137983602ec1f886a3203e24043ab8515026e002409e8d0b028204fc3f587ef10064fcc3e28cff1a6e07440e7827b1d36059c0e9843701fe510c0708345081a46f44ba832b1f9904fe05d813e828302ec1f8884b10a2200c3e3879519fe0744a698fcf04f6059c5c896dd1add04de60d83f10d1e1a8c80f85151202380c05d8141102a221409b86a10d763a6c3918143109621449f987950bde3f3c10b8d6f2942102c17e88cc828702ec34784d70bea1a9c3f593f3118504de35189011c06532c6b7840f026d050605d93d31d9a04fe2fa82bb08d22a6c35d413d8f063fda09bc6a320e2120a09acd0d0eea342a08fc21b2c46004a05bc2ef07f213dc235810309ee604a04cc3d902f20262058c0b12236493c0d9922c816302c489981a922d902c60d281bf251d026617b933a80fb493c8b681b7242501d68b690f506264532031c3c7016d00c608b80e1006212b417b81170b7a0ef43638185066e058c4ee801b2586270a018c07500fa00c417b811700c60ef433086e30522047c19a965b01c1018e0c2807480630bdc07f87590dea018c03384fd0062422c04c852d126a1d0a018c0b101fe0bdc3ac81370a5e2e2420a80310706108a03ec07505ee049c07f8135030a0ef4c118f81309e) (q (ReplayFast.packedGroup 6 0x3b407ac25306ba0bea076c09501ca3edc02187c10dc1039629b88b081bb1f04020804325f202548de8ee11161036e80780ec81b31c3402940d79d4a0fcc60b40d184aa166c08540c980362e52051c0a31ae61de46b740c786060f0c07d40b984b20e5a056c0a50025026e75383db172619f40038e7f1c0a152c71d408f832e000a046c7410111022e23e854280df2e2c14b90c08037006c0378775012501be00d877516d2001c03780d915a22d3a037c06f0115006e00d808d00461e045b18b3b16ae28dc583408db09e006c003808d16a22d4c381857928da2d0a046c01b006a0f842be808d011e2cd40318060811f006c003854b0c8236d4473808f069d023600d857d000e023457f8ad115f9023600d857d0d3e00d41f0800701761a6c04d916b09b6023204dc0bb006a102c07a984f00362d743938129018e026c5b0846917121dfc5b2408d8a9619043358f991ab1022e3bf8775172501be0088781020101ae206803480371e040728b768017052404c9414800f1dd400d800700160f4c3bf8781172600b6072802c80bb613c011401b8eea002c00383c100ba0bf4be382d5024e059c00d820b0efe2404b7583b9012205244a581f112890176005805d000e006cb6e80990292240202ec00b000e0f44011984f08ca0a6406b4029822e053200dc00707a2035a00ac2d91f1d001e005808100160f441e983c10f021dd43ad801b002a001c0388c78802b049c00a96dd0416371c0b38e8d00ba0ed4b92894b08ae220c0f888612ede324a00dcb25171e005601882f703b6076400a941501b605d40b98945025e196413c8029003601acbdc820e80d718a422f8c34802b4a840bc8014808f059c440400b80de0f1c0518047011a01bc04580ff078e002c3ba8097002202240498d311a9601ac4f340a38efe1dd46b8404780de0f1c005808d07821a0c02380d5032a16740c14047883a01bc04583c70782104c3bf84310eea10ac6b89285008e064419b40978d3a1a0c30c810b001e05ac3a2408d80de0f4c1e38775168101be1e380fb011a00d43c0808b0782103417a8097070652ec95089ef2422152406e811503e234e40378d5a812f025c0328768812f1e0434f8e58811b0f4c1e387811676613c01a8757011603fc1e0877f29e2023c1ce8f2f0819022e045878115c1022e18283d101ae1d840388112807700d42ac803b0595021e3868349073e00dc3118fb309521d1404b9387065d02160428bf9010e351c72f83c714fe02340458e44811b021c6a38e5f078e2fe419f83f708863952045c2111bc1021e04080859cc21dd472f408181ca008a01acf2d006901e6094808680ef0fc41f38120809b0fb4026403f8f820b2a01ac0250ed9008e011802d801200b4be98ca502a6156472c402d807e00b419f840b05fa5b54a5096d102220f040be88cd042e00d403b8be118022aec607407785ba01dc5ab80b9058e1e5c1d6407781760fc416e915b0872032201ac2dd17ee377c0408034805b00fc4268077005a383c6e98bed018e38aa03bce43180237a40638e6e805b213401f8009281a00b40468be117ee303c5d48abb08e202b4441402d909a01dc6ef8df90af204a410f802d07b208d4045828f23fd01de426946901a22ea434d80bb110622248b5943d0f8e131403b82f707b208d404596e900f2394c10f81e322ad01e609494e10862440a03bcc9d018e31fa01fc065270900b66ef80a318c9008e3c08009820a523c0a780090ab2054a004c14f07c2523c082802d02ce0ec483292c300f2002416e902502ae052c03b812921fe480c01185830176301421884bb06524f7cacc4023a40605cc5ad8ded086210ac1e7857923ca4804634920903b6165c0bc8389119210f45c28629007d002603c814f005a4b0c0b9948f20ca0ec41d98167020a008c6ff8cd51bda360c004857909ee12e42b888831112200c3e38cff065231a40e98ff501fe232410580e126f21d0c7e093268047160c0118c17180a2ee45ed84f7097604a426f857111121f1c19484311ffe10e473492028047160c1f080bb0046213473c8129284e18ba011c0bb0b060f84004808519e661044cc8dad0046137c734910a810b02ec2c184bb010a074c0a340799cb6391c6f18bfb05522844709402d82aa4c8c16e9025005901de66a8bb919e603d405d867304ca3bc432840238eae43fc8b194f70a7204e43b3874b126601e403b80230c65052e4268dff1cb6305c0a5812901761a8401190fe82af15241d7884d1bfe396c60b8e79171a204c97494d282ab523c08282f702aa0ebc4268e5b1cf2052c653854f08de3a2a0aac6e705461d0cadb81d90025053ea47828f0ed904160a7840b05fa5284be988cd020a085c09b8dff1cf22aec387414f829e510c6528154829f053c009814f02a6537c0ed87c1026e0b044268dff1cb6305c0a5812906ea02ec0f4910d220243fc16693cd04c244420aac1370297052c72d41538076004a0a7c3e1029e51f42c4803b0d4204dc160884d1bfe305c73c8e351d2e1d4c2be86fd09ea087c45d8ca707b2022c83b414f8a920024160884d1bfe396c60b8e792a0204a405d814b06ea204c04d86a110e211a44049416829b16f417086e28297213460b8dff018e3a5a0a4c3d9006104469ca92c3077d03ee01c8d210eea347a063c21f0d2a03ea01ccd1f0072) (ReplayFast.packedGroup 6 0x5be001963101ba32ba0b5c3db01a905a612c95de805b04dc01640f185fa4c8c0b3857f12d24cb4078415b82fe0b52078c13701ca0bf4a6883e1109e4c8c0b383db04ea1d843bc87751cfa372471c8e9b1d1212e4078888f107e42d40ad8091089204a20b2c7bb1e05030e8b6831121e9003e072800f0185034600c81b5039243ea04cc099029100aeb7b80d1196200ac1c3877f19910346b7b87752e11008e351802280131a8c004400181a20002043c087000102b60568000811b023400040298052000200bc017000100fe351803e829305240004015802a000204bc0970001050e0a1800080771a8c01d400b80160002061c0c300010096351802482c31a8c149408981120002073c0e7000100c601880008217042c00040e981d20002052c0a50001034e069800082bf1b8c000407380e60002007c00f0001056e1a0800080230044000407180e200020abc16500010556351899882a75fd4000414f8d460a1a0a6c6b50001052e14f8000828f23440004141871a000209dc527000100de01b800082735e6c000412f84aa0002095d7f7000104a6c0d8000824f24440004117ada6000208ac8b30001044e1cf800082231414000410786920002082d08b0001040e30a80008203188c00040fd8c32000207cc6bd000103c634e800081cb1a0c00040d78d02000205fc62d000102e63158000816f13b4000406b85ae000202ec4eb0001015e35f800080731b1c000402b80d6008cc2780fd046e00ac00396f680575bdca36872f09c90026758954301e20382000c001001200ac003877f058200ec02b80b700ba00e409d40b780460006000842680c70f9c0314019838e0062047c0071549022e0ad80b880d30f64095406788120c8a02ec0011a71015e0008e0e8087010c408403980022974015833f17da374c51d8210805702fc000c00100ae0172000c0390046354401c8c01004600e401a80090002103483880f92975000600080391bd21a6c135803507c2002464583cb298200ac40a89151b510006000808f001100e600480330e0600040118d45000e15e4a36803880bb000472e800903aa39ec381800728da371a019c0070a65000602b8009000e017473d89010ab200cca5d800119521c340348d6d05fa371c115816700ce065c165403380ae017473d8009000e21341f680331ada05b49fb979f020d00ce02e89010ab200243bf80571cf62b7c57180070a2a1d646e38ad129660d542b98e8d00261c340ed81d90a7600ca034c16d14e20f2c17586410c7e0ea4a22970680bb00ec160877f0011015e3ba8008808f059c0334009808e002402b858900b9015e02b890080bb292c0a04057801200ec752806900ae3a5c02e871d0d1639e471a915d1b890176004803b01ad015e02380090ab20b2c2ac81d903b6105cb3b874b009611f4045835d0bf5011e73c80091a0e017401d8ea50e420fbc02b8047194e37fcc1d88f111de3b344018ea1042e07640ed80b71d2e107c20b88530f7a17ea05bc2e90e4239e42d3899d1c69011e6ff800900ba156407f87470e9a098402b803b1d4a341c1f787211cf260ec4768047064a187c3148e351d163d6c5c040479a0e0fbc02340578012039402e40479a0e1c840348e7900121b7402b804703850176480800900ba197a034ce790afa37fa004c06902ce396c6ff80091d4a1c7c2c08e7909ee035c4404009816e0024a478d06816f305c72d8dff016e35aa034c0091a0e396c0348ea5291e35ac60b8dff016f28ec73c40699bfe01a460b8d6b0d2e396c2c0871f07ea1d9447693732802103c73c40698d2e396c2c0871f07ea1d9447893d30ec2305ca6982d51719002619f806900123a92034ce5b0e4e0cfc2c28407182e5364476937300d235ac02b80b7218901a672d85850e4e305ca6c88ef287a04a471a84f30a5604043b08e5b1bfe01a42388e9682031de416040699bfe3a94a4088ef287a38d472d81291bfe160c393833f09e601a4295846919b617f474585a50e0e0402034ce5b1bfe160c71a84f3109a04a4393821700d23a5c0818e8b020a3a9420394810d2e23bc56388030a920b941a8836f1fcd04160818e8b1cb621340948e3509e637fc2c1821700d23a5c08281110a9e0b02088c21702521c9ca3b887110120dd41a8410587c200d2081c84d02060f8420380351d49040e72d8e351bfe1c1c2d2884d025213cc2c1821700d23a5c393810306a62004b7c8e7880d311c43498068820721341748ca701fe0b9c71a87070b4a085c72d8dff0b061d6427981290e4e04040818469209e14ac37a887108962024b22835106de1d241804103909a0ba465380ff05ce040c75293a914425682081c84d05d2329c07f82171cb637fc71a84f302521c9ca40869711de2b1c401854905ca49e41a841018b0613cc42681290e4e198435088531d4a536420480bb0ea223b447988c50f8a0b9c0e8816730e902de0b68e78801337fc72d884d1cf2160c01a83e10976002427b875302521c9c6b5805702da02dc08198431106200436584a5058103d608080f522ea06c49984101a52244d40e4929a81ef1c5438f808481eb06d4c0040ed8e3e33a206ec0dd170503962ac82ca81bb5cfc18880f6812b04d43bf8d0e808746f43e0982d01ba3edc04a80b300864c4c84880f5265210cc9c1404381ba025402180e52106)))) (q (q (ReplayFast.packedGroup 6 0x1dfc00381150a96008201bc01528fe0002018c02300d20c94054402d8ab2015a014c123067100560148015005a008c08381010e1a00dc06b804f0e8a07ac1908839041900560898015028a043c088809f0017008c005402d80460054014802d028e052a016c015005a0512014c0290076008c00a81450062013407d8111018e044c00880fd01c61c9c27980608063008c09b81130e0e0054014803b028a0f7407f80e501b213d401881ef03da025c95640318046005408880fb05de1d540a2804d020a04ac502807101f2087cb95842b25dd00a6011801500a600c40a283d90292014432c8073005100c609b80eb0b4a0054088805f01fa044c38384f32efa03ec0118049013200c202fc0230021014e09b80c7002a044417480eb06e208bc08240158226008c02f80fd002a0044087401581b2014c00a80fb00021bf427a97c92d82046444180c905ea21841ee9770802b0004011801501d6036408280ef01965cca029c72b00be03f406c81370e26014c17a800100ce021c03580fb04620282035c0232d8205b4064894b07ba01ac0f880e8810f008c06c8053029203ec0828a3701dd019e011813701b2014c00084570cee0bd42d2809d12a64f940f8883f1236052407d80ef2c9a041202fc51501a6055c033810f0e3203bc2a480d90002496402f813680cf008c06c808700ce0004497813681a7008c069851502a6055c087871901b2000492c813701de017e011813f00be03e4234812881db1c84076415b8afe39f2045d62f02350026004808a80cf002403340af801202ba012c0090049023e004808e812b002404a40c98012032201ac00900690436004810c81a3002406841578012196a071c00901c5026e004809a819f002406740a38012028a049c0090125002e004800a8213002408440918012024202dc00900b50086004802081b7002406d40d38012034a029c00900a504660048118825b0024096400d801200320aac0090de1054e00482a6829f002480d4145801223da04fc009013d050e004986c827b0024b75413b8012066209bc0091d2504d600484148257002420841218012104a08dc0091839045e0048d70822b002473f4113801238f2088c0091a1d043e0048ea6820b002460f40fd8012398a07dc0091ae503e60048e9e81df002470340eb80122e5206cc0091d01031e0048cae818300245c940b9801238ea056c19705fd02ae00c96310379022e74787791d25015e01181630b36596c2cc815f007209740248f810aca3bac1ca96cb01fe052417a812b0156015cba383dd0342022c074405780ae3cd405640578cae197402b40ad8dea043c28040ab8336067cb5480ee80df0f7c591806f034102860cb97fc8133076c08a4031809200ec01180310216022407096950b1609b2038ca050221012601180a48077008c0168049007602b2024c023002b0bf41ed802d04ea005401d8069009601243a580e101f2055a024c02d04ea0f6c00a80690096004417e814500925c3c08b836880d302e42b0810a809f0e8c08940238ef61e040278781004638f40118001183e2944049406781fe0362030c8fd1431013e0048e811ae6000460f86710142381a000c04f000237340188dad004603ec0828bda8003019c027878101d60004038806080031e0403380eb013203ec0a4806903b6000204cc067009e01840198dae80cf1e04018405181324c82027c775029e02ac06082a90b0a019c38f80511996046c6df80fd14a6031c027411b80ce03ec20080c10552161442788ed280201846d6818f296102ae3b080ea80cf014466582fd01820aa403393231b5a059c4e88bda80cf02ac62c814f01820aa43b08b4d01d6021c6db8bdb1fe6019a055c14f0156050c01640ab8182014466583d90eb2250c055814f2042021c7974105827a360a028c05105520306060902080a30fbc39087610b0a0414abb88ef100650f467f8c5901fe0584075806109e604ec6df80511b05041634c8bda81831dec00840818102001c0608025079e0152060c007195e0f3c5ca40bb80260a3c85483a68103020459140af80b62aa4010406fac8201ba047c0db021203ac08d8f37231d01ae333827704e602ba01fc0ff027500ee0ec81db005a0454024812f0b3e01ac01c4035882a48cc00c4025972a1de45c84009801204dc018400980621e040188023006a103401a83e1075e00ec01194bb007e00240129385020a02ec6f68dd71bc62f944c58c69011e37ec27a857920220302082cd491aaa34bc0908575059e0e9205dc68d020a30140aa8c8f01760bac1e182f2820b04d40828e12826b13d4bc3942911122eb4a1a956e820b28ec5f84095812a1de409a403180ca041200cc019006104560ec812f021503c687a81b7233503461b2841307be2c8c084916e8033034400c9105036647aa062c311263900c60b28df6805b00b4b6e83db04ea00c401196c3013100c601683db026e056c018402d805a056c032827507b604dc00a8759018a03c499184590dce0bf420d801281e304dc13a83db022a03c40c480e8822b05d409b827507b60054062802d0eb203840c281890212033c0108153232643d408a8507088a4612078c16901e2047a0b4c3db026e09d400a80c502d20772078c3db026e05a4016805b04ea00540a280c502d60084b8a84f501e205bc2ad85570281) (q (ReplayFast.packedGroup 5 0xa6c5eb81a9222a0c3c88e403580ca062c0c480450006145401a803b22660c44873403b8312062c01d803c806b43b48b38035226901160619174807b062c8b390eb062a451c08e80e0807700d421490ec806b00340178311017a45cc8bb90b102a1007e183906f00ca006400f8035037a062c07a80c3036a43bc1889168806b0194013875925be1202013c023029a038200fc30720de019400f818b1f6e06f200fc01900560c1c01e87d504ae05ec01d92df00ee44da00bc00f00320c1c83780650166005c0de818b01ea007c01381c9234a0c449424027a54e1064947401f836606c406291ca802f01941838037002e1d6462283df1f4606cc82a4017801a003c01b80b3060e41bc032801d005a006400f81b301c2005c01a401f81c200dc1838017019e25da00bc02304ae5acc5958027003e005a001c00302ad0076007801d004605642ab8141060e00ac09881250a6e00342988535005a00642cc8fb701a2209c02581890089012e011800d02be04340cf8045808a1744067808e808b033c01ac10900e900760078159001a00b4015830729b65c3c00e806500f63e0485080ab006e589cba9806e805b008c01a40198046003418397b70022015c085400f860e003c0268019008a03840168eea808b008c0ec804500d2509200cd1bd00460134007805d008a02dc015804b060e0062026c023001e014402e802b016e012c026800d060e013c00cc065003202b401b808117050146011800d00710136011800d0099003e011800d001e3edc026d1bd0071003e026859d001d00de01d8120801f008c0ed8051005600340af800f00ca02b42cd819502fe064408580e9006e500c1c8813b14122bbc18880f0801f008c0ed81d900562af401d800f02420daa028c00d009a013e011859d0071013603280ad08b2061406e402b804600340158035814a042a015c023009a0c1c015838f001a01940af8035032e05fc09a83bb00ee033c98e403580460c1c1c7802b00ca00340268039006a02ec058801d214100d6011804d001a00e4032811f006901362ce8132806f033c03e400d8046003401b808d002201a405f832502ae01342f8804901c101360328ed2806f008c00680150ef2036c01b81031d361c7402683f3015d0136006814e806f003400a87790bfe002402680370049013606d800d000212dc00480150ef200ec0518c1b308a01fa01bc21d183500c60118030801b008c0068031817e00c2006c0370efe1dd42ff8091022a003402680c1043a046a026c77f0eea045401d80a300c6000201bc0230efe1dd400387050202036c026801b0076028c01b88db265e022a026c67d0eea) (ReplayFast.packedGroup 4 0x4c002894307ba006c33e800f02c60bd401481f1000e158c0aa877f0ebe238c05390690235004e00785630019003e011800f03b203840068089021600c42f880651da600440ab400d80060032007c00503b2250cbbb83c107b20f74a5d80010146036c00787750efe006c041811a801f12dc1f38755002a009407b869711a619fc13497eb11d900160ec80050025003613d80550efe0052002c0030ac6001402a812c800b07642ad815902ba158c0b18acf014602541f18143010a04ac03c40038046003400180390046000c00681390b32042c2c7804f000a003c01591bd002e0d6c00c818b086a02c200cc023001a00ac0078003009e163c2cc810b027246f400b835b01a9005e0de818b2b020072001c00f00060064011800d00ca16742cd819702fe057c08587c1021a005c01b801d80ee033c084917e802f008c0cb817f0b3a00340af810d00ca166c0858191060e2af459180cf1411000e007801900560034183802d003a41bc00b801f06c6000ca2d80268007003401b8065060e00d4058803b07be000c8a1913f22821cdc04d877502b5000e01180350076067c03280b10ee200341838003232a464c87a80751ede010c39b849d049a00bc30991448007000c0d4851521ca44ac89380cd222e00bc02081508077019405881a1008a))) (q (ReplayFast.packedGroup 3 0xcc08b40058002008c00a83f500060044006802100b61de407f857f1d922b9c575888511061e4c1fd8ecd10c223cc4278e9b024e036c004869701e643549a18059016a13741239346800700140018013001e04f2009c0030eea024c3bf800700022b4400985790109000e0018013800a003a001c0010042000c02d400f8092008c085800f016e04ba007c02301cd000e06f8003004600543bc81571d92220c3c9943d11e60fd4427800f000600541fa983b307203dc0768c83009252ea007ce031bc631a46fd871f007d0016007855b02c605742b18005002a03dc0098acf0042016c3bc80a31c060fa455440058eea) (q (ReplayFast.packedGroup 1 0xc0028001000e0044049815528fe236c036877f0172045c11583d9008d002e011800300220032004c023000a000c008800d0042016c3ba877f0016) (ReplayFast.packedGroup 0 0x287750046002400582f501fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37930 : (runProg 6 (evenMask 217) (s37930,get4 s37930 0) p37930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37930 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z6458,(R u1 Z7 1)⟩,⟨Z888,Z4420,Z7227,Z888⟩,⟨(R u15 Z1569 15),(R (R Z5288 u87 87) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2667,(R Z5749 u103 103),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z176 1),Z3735,Z6642,(R u1 Z176 1)⟩,⟨Z1079,(R Z4613 u126 126),Z7432,Z1079⟩,⟨(R Z1814 u103 103),Z5387,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2780 117),(R (R Z5837 u109 109) u126 126),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3966 u126 126),Z6906,(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5064 u87 87),Z7649,(R u121 Z1277 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5501 u126 126),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2951 57),Z6068,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4272 u103 103),Z7009,(R u78 Z683 78)⟩,⟨Z1423,Z5179,Z1423,Z1423⟩,⟨Z2418,(R (R Z5660 u102 102) u103 103),Z2418,Z2418⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6262,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z6502,(R u65 Z30 65)⟩,⟨Z938,(R (R Z4505 u102 102) u126 126),Z7276,Z938⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5315 u102 102),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2701,(R (R Z5767 u106 106) u109 109),Z2701,Z2701⟩⟩,⟨⟨(R Z249 u14 14),Z3789,Z6723,(R Z249 u14 14)⟩,⟨Z1118,(R Z4645 u109 109),Z7454,Z1118⟩,⟨(R u68 Z1851 68),(R Z5410 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),(R Z5869 u126 126),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4158 u109 109),Z6924,(R u78 Z472 78)⟩,⟨Z1316,Z5085,Z7710,Z1316⟩,⟨Z2198,(R Z5531 u102 102),Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z6122,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4306 u126 126),Z7071,(R u78 Z699 78)⟩,⟨Z1468,(R Z5199 u87 87),Z1468,Z1468⟩,⟨(R (R u112 Z2505 112) u128 128),(R (R Z5678 u102 102) u126 126),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3357,Z6310,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,Z6542,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z4542 u103 103),Z7317,(R u4 Z980 4)⟩,⟨Z1680,Z5336,Z1680,Z1680⟩,⟨(R u53 Z2725 53),(R Z5791 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3830,Z6790,(R (R Z329 u79 79) u103 103)⟩,⟨Z1154,Z4697,Z7486,Z1154⟩,⟨Z1943,(R (R Z5446 u102 102) u109 109),Z1943,Z1943⟩,⟨(R Z2907 u128 128),Z5982,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4188,Z6943,(R u4 Z551 4)⟩,⟨Z1344,Z5114,Z7780,Z1344⟩,⟨(R Z2238 u123 123),(R Z5551 u109 109),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3098,Z6172,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z721 15),Z4354,Z7132,(R u15 Z721 15)⟩,⟨Z1500,(R (R Z5225 u87 87) u106 106),Z1500,Z1500⟩,⟨Z2582,(R Z5701 u102 102),Z2582,Z2582⟩,⟨Z3463,Z6354,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,Z6580,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R Z4581 u106 106) u126 126),Z7395,(R u68 Z1016 68)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5365 u103 103) u109 109),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2745 117),Z5815,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,Z6876,(R u68 Z365 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z4718,Z7544,(R (R Z1232 u87 87) u96 96)⟩,⟨Z2034,(R Z5472 u106 106),Z2034,Z2034⟩,⟨(R u121 Z2931 121),Z6036,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4238 u87 87),Z6976,(R u68 Z590 68)⟩,⟨Z1381,(R Z5152 u106 106),Z1381,Z1381⟩,⟨(R u112 Z2285 112),Z5577,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,Z6214,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),(R Z4392 u109 109),Z7186,(R u1 Z823 1)⟩,⟨Z1553,(R (R Z5264 u87 87) u103 103),Z1553,Z1553⟩,⟨Z2620,(R Z5722 u103 103),Z2620,Z2620⟩,⟨Z3530,Z6412,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z6468,(R u1 Z16 1)⟩,⟨Z903,(R (R Z4481 u102 102) u109 109),Z7235,Z903⟩,⟨(R u15 Z1573 15),(R Z5300 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2671,(R (R Z5753 u106 106) u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z186 1),Z3741,Z6662,(R u1 Z186 1)⟩,⟨Z1088,(R Z4626 u109 109),Z7437,Z1088⟩,⟨Z1818,(R Z5392 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2807 53),Z5857,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4124 u87 87),Z6910,(R u65 Z424 65)⟩,⟨Z1291,(R Z5070 u87 87),Z7665,Z1291⟩,⟨(R Z2157 u46 46),Z5505,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),Z6076,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4278,Z7017,(R u110 (R u78 Z687 78) 110)⟩,⟨Z1435,Z5186,Z1435,Z1435⟩,⟨(R u112 Z2433 112),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3319,Z6284,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6514,(R u65 Z34 65)⟩,⟨Z943,(R Z4512 u102 102),Z7290,Z943⟩,⟨(R u32 Z1618 32),(R Z5319 u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2706,(R Z5778 u106 106),Z2706,Z2706⟩⟩,⟨⟨(R Z254 u14 14),Z3794,Z6740,(R Z254 u14 14)⟩,⟨Z1125,Z4679,Z7459,Z1125⟩,⟨(R u68 Z1859 68),Z5414,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2877 64),Z5914,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4170,Z6929,(R u15 Z512 15)⟩,⟨Z1326,(R Z5094 u109 109),Z7724,Z1326⟩,⟨Z2212,(R Z5537 u103 103),Z2212,Z2212⟩,⟨Z3024,Z6130,Z3024,Z3024⟩⟩,⟨⟨(R u15 Z709 15),Z4310,Z7076,(R u15 Z709 15)⟩,⟨Z1472,(R Z5204 u87 87),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5683 u102 102) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,Z6318,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,Z6548,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4548 u103 103) u126 126),Z7337,(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),(R (R Z5352 u102 102) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z5795 u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3839,Z6798,Z334⟩,⟨Z1186,(R Z4703 u126 126),Z7499,Z1186⟩,⟨Z1982,(R Z5451 u102 102),Z1982,Z1982⟩,⟨(R Z2911 u128 128),Z5996,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4200 u87 87),Z6951,(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5130 u102 102) u109 109),Z7797,Z1358⟩,⟨Z2242,(R Z5557 u126 126),Z2242,Z2242⟩,⟨(R Z3102 u123 123),Z6184,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4361 u126 126),Z7139,(R u15 Z725 15)⟩,⟨Z1505,(R Z5232 u87 87),Z1505,Z1505⟩,⟨Z2598,(R (R Z5705 u102 102) u126 126),Z2598,Z2598⟩,⟨Z3477,Z6364,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,Z6592,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4585 u106 106),Z7403,(R u53 Z1032 53)⟩,⟨Z1765,(R (R Z5371 u103 103) u126 126),Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R Z5825 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,Z6887,(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R Z4722 u126 126),Z7579,(R u57 Z1239 57)⟩,⟨(R Z2056 u48 48),(R Z5479 u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2939 121),Z6044,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4245 u87 87) u126 126),Z6983,(R u15 Z612 15)⟩,⟨(R Z1391 u123 123),(R Z5156 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2316 u46 46),Z5581,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3258 u123 123) u128 128),Z6226,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4404,Z7192,(R u65 Z843 65)⟩,⟨(R u32 Z1557 32),(R (R (R Z5269 u87 87) u106 106) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2634,(R (R Z5728 u103 103) u109 109),Z2634,Z2634⟩,⟨Z3538,Z6422,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z6481,(R u65 Z22 65)⟩,⟨Z914,(R Z4491 u102 102),Z7241,Z914⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5305 u87 87) u126 126),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2691,(R Z5758 u106 106),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3776,Z6680,(R u65 Z208 65)⟩,⟨Z1099,(R Z4634 u109 109),Z7444,Z1099⟩,⟨(R u4 Z1828 4),(R Z5396 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),Z5861,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4136,Z6915,(R u65 Z431 65)⟩,⟨Z1300,Z5074,Z7675,Z1300⟩,⟨(R Z2161 u46 46),(R (R Z5521 u102 102) u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),Z6084,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4283 u109 109),Z7025,(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1443 u96 96),(R Z5190 u126 126),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u112 (R u110 Z2484 110) 112),(R (R Z5669 u102 102) u106 106),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3331,Z6298,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,Z6526,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z4524 u103 103) u109 109),Z7298,(R Z966 u87 87)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5325 u126 126),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2714,(R Z5782 u106 106),Z2714,Z2714⟩⟩,⟨⟨(R Z277 u102 102),Z3800,Z6761,(R Z277 u102 102)⟩,⟨Z1134,(R Z4685 u126 126),Z7466,Z1134⟩,⟨(R u68 Z1864 68),(R Z5421 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2891,Z5956,Z2891,Z2891⟩⟩,⟨⟨Z535,Z4178,Z6934,Z535⟩,⟨Z1330,Z5101,Z7738,Z1330⟩,⟨Z2219,(R Z5541 u103 103),Z2219,Z2219⟩,⟨(R u64 Z3069 64),Z6139,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4324 u102 102),Z7089,(R u15 Z713 15)⟩,⟨Z1476,(R (R Z5210 u87 87) u102 102),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5693 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z6326,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3688,Z6557,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4556 u106 106),Z7360,(R u68 Z1002 68)⟩,⟨Z1718,(R Z5357 u102 102),Z1718,Z1718⟩,⟨(R u53 Z2736 53),(R Z5805 u126 126),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3856,Z6827,(R u4 Z341 4)⟩,⟨Z1195,Z4708,Z7505,Z1195⟩,⟨Z1995,(R Z5460 u103 103),Z1995,Z1995⟩,⟨(R u57 Z2918 57),Z6004,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4212 u87 87) u103 103),Z6961,(R u4 Z566 4)⟩,⟨Z1366,(R (R Z5138 u103 103) u106 106),Z7805,Z1366⟩,⟨(R Z2264 u48 48),(R Z5562 u109 109),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6194,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,Z7176,(R u15 Z731 15)⟩,⟨(R u32 Z1513 32),(R (R (R Z5248 u87 87) u102 102) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2606,(R (R (R Z5709 u103 103) u106 106) u109 109),Z2606,Z2606⟩,⟨Z3491,Z6382,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3724,Z6606,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z4589 u109 109),Z7414,(R u53 Z1043 53)⟩,⟨Z1782,(R Z5376 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z5829 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,Z6893,(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),Z4728,Z7594,(R u57 Z1250 57)⟩,⟨Z2083,(R Z5485 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6053,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,(R Z4251 u87 87),Z6995,Z619⟩,⟨(R u32 Z1395 32),(R Z5163 u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2321,Z5585,Z2321,Z2321⟩,⟨(R Z3263 u123 123),Z6242,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z864,Z4408,Z7196,Z864⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R (R Z5275 u87 87) u106 106) u126 126),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2646,(R Z5738 u103 103),Z2646,Z2646⟩,⟨Z3543,Z6430,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,Z6494,(R u65 Z26 65)⟩,⟨Z919,(R Z4497 u102 102),Z7262,Z919⟩,⟨(R u32 Z1607 32),(R Z5309 u87 87),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2697,(R (R Z5763 u106 106) u109 109),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3783,Z6715,(R u65 Z219 65)⟩,⟨Z1113,(R Z4640 u109 109),Z7448,Z1113⟩,⟨(R u4 Z1836 4),(R Z5406 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),Z5865,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z456,(R Z4149 u106 106),Z6920,Z456⟩,⟨Z1310,Z5079,Z7691,Z1310⟩,⟨Z2193,(R Z5526 u102 102),Z2193,Z2193⟩,⟨(R u57 Z3002 57),Z6110,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4296,Z7042,(R u78 Z695 78)⟩,⟨Z1447,(R Z5194 u87 87),Z1447,Z1447⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z5674 u102 102),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3351,Z6305,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,Z6537,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4536 u103 103),Z7302,Z970⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5330 u106 106),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2718,(R (R Z5786 u106 106) u126 126),Z2718,Z2718⟩⟩,⟨⟨Z297,Z3808,Z6783,Z297⟩,⟨Z1147,Z4692,Z7472,Z1147⟩,⟨(R u53 Z1879 53),Z5430,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2898,Z5970,Z2898,Z2898⟩⟩,⟨⟨(R Z544 u79 79),(R Z4184 u126 126),Z6938,(R Z544 u79 79)⟩,⟨Z1338,Z5109,Z7760,Z1338⟩,⟨Z2228,(R Z5547 u106 106),Z2228,Z2228⟩,⟨Z3076,Z6158,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z717 15),(R Z4337 u109 109),Z7123,(R u15 Z717 15)⟩,⟨Z1496,(R (R Z5220 u87 87) u126 126),Z1496,Z1496⟩,⟨Z2573,(R Z5697 u102 102),Z2573,Z2573⟩,⟨Z3420,Z6338,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,Z6562,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4568 u106 106),Z7380,(R u68 Z1010 68)⟩,⟨Z1734,(R (R Z5361 u102 102) u126 126),Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z5811,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,Z6840,(R u4 Z351 4)⟩,⟨Z1224,(R Z4714 u126 126),Z7523,Z1224⟩,⟨Z2003,(R (R Z5465 u106 106) u109 109),Z2003,Z2003⟩,⟨(R u57 Z2926 57),Z6022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4224 u87 87) u109 109),Z6972,(R u68 Z581 68)⟩,⟨Z1372,(R Z5145 u103 103),Z7835,Z1372⟩,⟨(R u112 Z2274 112),Z5572,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6206,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4382 u106 106),Z7180,(R u112 (R u78 Z797 78) 112)⟩,⟨(R u78 Z1532 78),(R (R Z5254 u87 87) u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2610,(R (R Z5716 u103 103) u106 106),Z2610,Z2610⟩,⟨Z3500,Z6404,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,Z6630,(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z4604,Z7424,(R u117 Z1067 117)⟩,⟨Z1790,(R Z5381 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2760 53),(R (R Z5833 u109 109) u126 126),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3890,Z6901,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z4732 u126 126),Z7615,(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z5495,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),Z6061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4260,Z7001,(R u78 Z679 78)⟩,⟨(R u32 Z1406 32),(R Z5169 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u15 Z2414 15),(R (R (R Z5655 u102 102) u103 103) u109 109),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6253,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨Z879,(R Z4416 u126 126),Z7217,Z879⟩,⟨(R u15 Z1565 15),(R Z5282 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2661 u123 123),(R Z5743 u103 103),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3568,Z6452,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z6460,(R u1 Z9 1)⟩,⟨Z895,(R (R Z4472 u102 102) u103 103),Z7228,Z895⟩,⟨(R u15 Z1570 15),(R (R Z5289 u87 87) u109 109),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2668,(R (R Z5750 u103 103) u126 126),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z180 1),Z3737,Z6644,(R u1 Z180 1)⟩,⟨Z1082,(R Z4614 u126 126),Z7434,Z1082⟩,⟨Z1815,(R Z5388 u126 126),Z1815,Z1815⟩,⟨(R u117 Z2783 117),Z5854,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3967 u126 126),Z6907,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5065 u87 87) u109 109),Z7652,(R u121 Z1279 121)⟩,⟨Z2140,Z5502,Z2140,Z2140⟩,⟨(R u57 Z2952 57),Z6070,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4273 u106 106),Z7010,(R u78 Z684 78)⟩,⟨Z1424,(R Z5181 u126 126),Z1424,Z1424⟩,⟨(R u15 Z2419 15),(R (R (R Z5661 u102 102) u103 103) u126 126),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z6270,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3621,Z6506,(R u65 Z31 65)⟩,⟨Z940,(R (R Z4506 u102 102) u126 126),Z7280,Z940⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5316 u103 103),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2703,(R Z5775 u106 106),Z2703,Z2703⟩⟩,⟨⟨(R Z250 u14 14),Z3791,Z6724,(R Z250 u14 14)⟩,⟨Z1119,(R Z4648 u109 109),Z7455,Z1119⟩,⟨(R u68 Z1853 68),Z5411,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2859,Z5870,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z478 78),(R Z4160 u109 109),Z6925,(R u78 Z478 78)⟩,⟨Z1317,(R Z5086 u126 126),Z7713,Z1317⟩,⟨Z2206,(R (R Z5532 u103 103) u106 106),Z2206,Z2206⟩,⟨(R u57 Z3013 57),Z6124,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4307 u126 126),Z7072,(R u15 Z706 15)⟩,⟨Z1469,(R (R Z5200 u87 87) u109 109),Z1469,Z1469⟩,⟨Z2507,(R Z5679 u102 102),Z2507,Z2507⟩,⟨Z3359,Z6312,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,Z6544,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z4544 u103 103),Z7332,(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),Z5337,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),(R Z5792 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3833,Z6791,(R (R Z330 u87 87) u103 103)⟩,⟨Z1155,Z4698,Z7489,Z1155⟩,⟨(R Z1945 u46 46),(R Z5448 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2908,Z5986,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z554 4),(R Z4190 u87 87),Z6944,(R u4 Z554 4)⟩,⟨Z1346,(R (R Z5127 u102 102) u103 103),Z7784,Z1346⟩,⟨(R Z2239 u123 123),Z5554,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3099 u123 123) u128 128),Z6174,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4355,Z7134,(R u15 Z722 15)⟩,⟨(R u32 Z1501 32),(R (R Z5227 u87 87) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2583,(R Z5702 u102 102),Z2583,Z2583⟩,⟨Z3464,Z6358,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3712,Z6582,(R u68 Z161 68)⟩,⟨Z1023,(R (R Z4582 u106 106) u126 126),Z7400,Z1023⟩,⟨(R Z1762 u106 106),(R Z5368 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),(R Z5816 u126 126),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,Z6884,(R u68 Z366 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4719,Z7559,(R (R Z1233 u87 87) u96 96)⟩,⟨Z2046,(R Z5473 u109 109),Z2046,Z2046⟩,⟨(R u121 Z2932 121),Z6038,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4240 u87 87),Z6979,(R u68 Z592 68)⟩,⟨Z1384,(R Z5153 u106 106),Z1384,Z1384⟩,⟨(R u112 Z2287 112),Z5578,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u64 Z3221 64),Z6221,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4398,Z7189,(R u1 Z825 1)⟩,⟨(R u32 Z1554 32),(R (R Z5265 u87 87) u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2621,(R (R Z5723 u103 103) u126 126),Z2621,Z2621⟩,⟨Z3531,Z6414,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z6470,(R u1 Z18 1)⟩,⟨Z908,(R (R Z4484 u102 102) u109 109),Z7236,Z908⟩,⟨Z1592,(R (R Z5301 u87 87) u126 126),Z1592,Z1592⟩,⟨Z2677,(R Z5755 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3756,Z6664,(R u65 Z202 65)⟩,⟨Z1090,(R Z4628 u109 109),Z7438,Z1090⟩,⟨(R u4 Z1822 4),(R Z5393 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z5858 u126 126),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4126,Z6911,(R u65 Z427 65)⟩,⟨Z1294,(R (R Z5071 u87 87) u126 126),Z7667,Z1294⟩,⟨(R Z2158 u46 46),(R Z5506 u126 126),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2956 57),Z6078,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4280,Z7019,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1436,Z5187,Z1436,Z1436⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R Z5666 u102 102) u106 106),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3321,Z6286,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6522,Z35⟩,⟨Z952,(R (R Z4516 u103 103) u106 106),Z7295,Z952⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5321,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2709,(R Z5779 u106 106),Z2709,Z2709⟩⟩,⟨⟨(R u78 Z256 78),Z3795,Z6746,(R u78 Z256 78)⟩,⟨Z1126,Z4680,Z7461,Z1126⟩,⟨(R u68 Z1860 68),(R Z5415 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,Z5927,Z2878,Z2878⟩⟩,⟨⟨Z517,Z4172,Z6930,Z517⟩,⟨Z1327,Z5096,Z7730,Z1327⟩,⟨Z2215,(R Z5538 u103 103),Z2215,Z2215⟩,⟨Z3052,Z6134,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z710 15),Z4311,Z7077,(R u15 Z710 15)⟩,⟨Z1473,(R Z5205 u87 87),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5684 u102 102) u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,Z6320,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,Z6549,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z4549 u103 103),Z7340,(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),(R (R Z5353 u102 102) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),Z5802,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3840,Z6804,(R u4 Z335 4)⟩,⟨(R u32 Z1187 32),(R Z4704 u126 126),Z7501,(R u32 Z1187 32)⟩,⟨Z1984,(R (R Z5452 u102 102) u126 126),Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z5998,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4206 u87 87) u102 102),Z6953,(R u4 Z561 4)⟩,⟨Z1362,(R Z5134 u102 102),Z7800,Z1362⟩,⟨Z2244,Z5558,Z2244,Z2244⟩,⟨(R (R Z3103 u123 123) u128 128),Z6186,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4362 u126 126),Z7142,(R u15 Z728 15)⟩,⟨Z1507,(R (R Z5233 u87 87) u126 126),Z1507,Z1507⟩,⟨Z2599,(R Z5706 u102 102),Z2599,Z2599⟩,⟨Z3483,Z6368,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,Z6594,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4586 u106 106),Z7404,(R u53 Z1038 53)⟩,⟨Z1771,(R Z5372 u103 103),Z1771,Z1771⟩,⟨Z2753,(R (R Z5826 u109 109) u126 126),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3881,Z6890,(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z4723 u126 126),Z7580,(R u57 Z1242 57)⟩,⟨(R u112 Z2073 112),(R Z5482 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2940 121),Z6046,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4246 u87 87) u126 126),Z6984,(R u15 Z614 15)⟩,⟨(R Z1392 u123 123),(R Z5157 u109 109),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2318 u46 46),(R Z5582 u126 126),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6234,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4405,Z7193,(R u65 Z845 65)⟩,⟨(R u32 Z1558 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2635,(R (R Z5729 u103 103) u109 109),Z2635,Z2635⟩,⟨Z3539,Z6424,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z6484,(R u65 Z23 65)⟩,⟨Z915,(R Z4492 u102 102),Z7245,Z915⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5306 u87 87),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2692,(R (R Z5759 u106 106) u126 126),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z212 65),Z3778,Z6682,(R u65 Z212 65)⟩,⟨Z1103,(R Z4636 u109 109),Z7445,Z1103⟩,⟨(R u4 Z1831 4),Z5403,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R Z5862 u126 126),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,(R Z4141 u102 102),Z6917,Z436⟩,⟨Z1302,(R Z5076 u102 102),Z7679,Z1302⟩,⟨(R Z2162 u46 46),(R (R Z5522 u102 102) u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6090,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4284 u109 109),Z7028,(R u78 Z692 78)⟩,⟨Z1444,Z5191,Z1444,Z1444⟩,⟨(R u112 Z2485 112),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3337,Z6300,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z6533,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R Z4530 u103 103),Z7299,Z967⟩,⟨(R u32 Z1623 32),Z5326,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2715,(R Z5783 u106 106),Z2715,Z2715⟩⟩,⟨⟨Z281,Z3801,Z6777,Z281⟩,⟨Z1135,(R Z4686 u126 126),Z7468,Z1135⟩,⟨Z1865,(R Z5423 u109 109),Z1865,Z1865⟩,⟨Z2892,Z5958,Z2892,Z2892⟩⟩,⟨⟨(R Z540 u79 79),(R Z4181 u126 126),Z6935,(R Z540 u79 79)⟩,⟨Z1335,(R Z5103 u102 102),Z7745,Z1335⟩,⟨Z2220,(R Z5542 u106 106),Z2220,Z2220⟩,⟨(R u64 Z3070 64),Z6142,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4328 u103 103),Z7093,(R u15 Z714 15)⟩,⟨Z1485,(R (R Z5214 u87 87) u109 109),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5694 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z6328,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,Z6558,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4557 u106 106) u109 109),Z7365,(R u68 Z1004 68)⟩,⟨Z1720,(R Z5358 u102 102),Z1720,Z1720⟩,⟨(R u117 Z2737 117),Z5807,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,Z6836,(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),Z4709,Z7510,(R u32 Z1197 32)⟩,⟨Z1998,(R Z5461 u103 103),Z1998,Z1998⟩,⟨(R u57 Z2920 57),Z6006,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4214 u87 87) u106 106),Z6964,(R u68 Z574 68)⟩,⟨Z1367,(R Z5139 u103 103),Z7806,Z1367⟩,⟨(R Z2267 u48 48),(R Z5563 u109 109),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6196,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,Z4368,Z7177,Z758⟩,⟨(R u32 Z1515 32),(R (R Z5249 u87 87) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2607,(R (R Z5713 u103 103) u106 106),Z2607,Z2607⟩,⟨Z3493,Z6390,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,Z6610,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z4592 u109 109),Z7417,(R u117 Z1056 117)⟩,⟨Z1787,(R Z5378 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2757 53),(R (R Z5830 u109 109) u126 126),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z3885,Z6895,Z384⟩,⟨(R u57 Z1251 57),(R Z4729 u126 126),Z7595,(R u57 Z1251 57)⟩,⟨(R u57 Z2086 57),(R (R Z5486 u109 109) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z6054,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4252 u87 87),Z6996,(R u78 Z631 78)⟩,⟨Z1398,Z5164,Z1398,Z1398⟩,⟨Z2401,(R Z5586 u126 126),Z2401,Z2401⟩,⟨(R u64 Z3266 64),Z6246,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z873,Z4410,Z7197,Z873⟩,⟨(R u32 Z1562 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,(R Z5740 u103 103),Z2649,Z2649⟩,⟨Z3550,Z6440,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z6496,(R u65 Z27 65)⟩,⟨Z926,(R Z4498 u102 102),Z7269,Z926⟩,⟨(R u32 Z1609 32),(R (R Z5310 u87 87) u126 126),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2698,(R (R Z5764 u106 106) u109 109),Z2698,Z2698⟩⟩,⟨⟨Z225,Z3784,Z6716,Z225⟩,⟨Z1114,(R (R Z4641 u109 109) u126 126),Z7450,Z1114⟩,⟨(R u4 Z1837 4),Z5407,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z5866 u126 126),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4150 u106 106),Z6921,(R Z461 u14 14)⟩,⟨Z1311,(R Z5080 u109 109),Z7694,Z1311⟩,⟨Z2194,(R Z5528 u102 102),Z2194,Z2194⟩,⟨(R u57 Z3003 57),Z6112,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4298,Z7050,(R u110 (R u78 Z696 78) 110)⟩,⟨Z1450,(R (R Z5196 u87 87) u102 102),Z1450,Z1450⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5675 u102 102),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3352,Z6306,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,Z6538,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4537 u103 103),Z7304,(R u4 Z973 4)⟩,⟨(R u32 Z1627 32),(R Z5332 u109 109),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u53 Z2721 53),(R Z5787 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3809,Z6785,(R u15 Z301 15)⟩,⟨Z1150,Z4693,Z7476,Z1150⟩,⟨(R u53 Z1885 53),(R (R Z5443 u102 102) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2901,Z5974,Z2901,Z2901⟩⟩,⟨⟨(R Z545 u79 79),Z4185,Z6939,(R Z545 u79 79)⟩,⟨Z1339,Z5111,Z7766,Z1339⟩,⟨Z2230,(R Z5548 u106 106),Z2230,Z2230⟩,⟨Z3092,Z6162,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z718 15),(R Z4340 u109 109),Z7125,(R u15 Z718 15)⟩,⟨Z1497,(R Z5221 u87 87),Z1497,Z1497⟩,⟨Z2576,(R Z5698 u102 102),Z2576,Z2576⟩,⟨Z3422,Z6340,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,Z6564,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z4572 u106 106),Z7381,(R u68 Z1012 68)⟩,⟨Z1735,(R Z5362 u102 102),Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R Z5812 u126 126),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,Z6845,(R u4 Z352 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4715 u126 126),Z7525,(R (R Z1229 u87 87) u96 96)⟩,⟨Z2030,(R Z5469 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z6030,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4230 u87 87),Z6973,(R u68 Z586 68)⟩,⟨Z1373,(R (R Z5146 u103 103) u126 126),Z7840,Z1373⟩,⟨(R u112 Z2275 112),Z5573,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u64 Z3171 64),Z6208,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4388,Z7181,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1534 78),(R (R (R Z5256 u87 87) u102 102) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2611,(R (R Z5717 u103 103) u109 109),Z2611,Z2611⟩,⟨Z3505,Z6406,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3730,Z6632,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4606,Z7425,(R u117 Z1069 117)⟩,⟨Z1791,(R Z5382 u109 109),Z1791,Z1791⟩,⟨(R u53 Z2761 53),(R Z5834 u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3926 u102 102),Z6902,(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z5057 u87 87),Z7633,(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),(R Z5497 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),Z6062,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4265 u102 102),Z7002,(R u78 Z680 78)⟩,⟨(R u32 Z1407 32),(R (R Z5170 u109 109) u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2415,(R (R Z5657 u102 102) u103 103),Z2415,Z2415⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6254,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨Z882,Z4417,Z7220,Z882⟩,⟨Z1566,(R (R Z5283 u87 87) u126 126),Z1566,Z1566⟩,⟨(R Z2663 u123 123),(R (R Z5745 u103 103) u126 126),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3569,Z6453,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3577,Z6462,(R u1 Z12 1)⟩,⟨Z897,(R (R Z4473 u102 102) u106 106),Z7229,Z897⟩,⟨Z1571,(R (R (R Z5290 u87 87) u109 109) u126 126),Z1571,Z1571⟩,⟨Z2669,(R Z5751 u103 103),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z181 1),Z3738,Z6646,(R u1 Z181 1)⟩,⟨Z1084,(R Z4616 u126 126),Z7435,Z1084⟩,⟨(R Z1816 u103 103),Z5389,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2786 117),(R Z5855 u126 126),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3970,Z6908,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5067 u87 87),Z7657,(R u121 Z1280 121)⟩,⟨Z2145,Z5503,Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z6072,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4274 u106 106),Z7013,(R u110 (R u78 Z685 78) 110)⟩,⟨Z1429,Z5182,Z1429,Z1429⟩,⟨(R u15 Z2420 15),(R (R Z5662 u102 102) u103 103),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6272,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,Z6508,(R u65 Z32 65)⟩,⟨Z941,(R (R Z4508 u102 102) u126 126),Z7281,Z941⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5317 u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2704,(R Z5776 u106 106),Z2704,Z2704⟩⟩,⟨⟨Z251,Z3792,Z6725,Z251⟩,⟨Z1123,Z4673,Z7456,Z1123⟩,⟨(R u68 Z1854 68),Z5412,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2865,(R Z5871 u126 126),Z2865,Z2865⟩⟩,⟨⟨(R Z490 u106 106),Z4166,Z6926,(R Z490 u106 106)⟩,⟨Z1322,Z5087,Z7715,Z1322⟩,⟨Z2207,(R (R Z5534 u103 103) u109 109),Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z6126,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4308 u126 126),Z7073,(R u15 Z707 15)⟩,⟨Z1470,(R Z5202 u87 87),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5681 u102 102) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z6314,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,Z6545,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4545 u103 103) u126 126),Z7333,(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),(R Z5338 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2727 53),(R Z5793 u109 109),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3835,Z6793,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1182,(R Z4701 u126 126),Z7490,Z1182⟩,⟨Z1947,(R Z5449 u102 102),Z1947,Z1947⟩,⟨(R Z2909 u128 128),Z5989,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4196 u87 87),Z6947,(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5128 u102 102) u106 106),Z7788,Z1349⟩,⟨(R Z2240 u123 123),Z5555,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3100 u123 123) u128 128),Z6176,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4356,Z7135,(R u15 Z723 15)⟩,⟨(R u32 Z1502 32),(R Z5229 u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2584,(R (R Z5703 u102 102) u126 126),Z2584,Z2584⟩,⟨Z3465,Z6361,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,Z6584,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R (R Z4583 u106 106) u126 126),Z7401,(R u53 Z1027 53)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5369 u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2748 117),(R Z5823 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,Z6885,(R u68 Z367 68)⟩,⟨(R Z1234 u96 96),Z4720,Z7569,(R Z1234 u96 96)⟩,⟨(R Z2052 u48 48),Z5477,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2933 121),Z6040,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,(R Z4242 u87 87),Z6980,Z595⟩,⟨(R Z1389 u123 123),(R Z5154 u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2292 u106 106),(R Z5579 u126 126),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3237,Z6222,Z3237,Z3237⟩⟩,⟨⟨Z833,Z4400,Z7190,Z833⟩,⟨(R u32 Z1555 32),(R (R (R Z5266 u87 87) u103 103) u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2622,(R Z5724 u103 103),Z2622,Z2622⟩,⟨Z3534,Z6416,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z6474,(R u65 Z20 65)⟩,⟨Z911,(R Z4489 u102 102),Z7238,Z911⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5302 u87 87),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2689,(R Z5756 u106 106),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z6666,(R u65 Z206 65)⟩,⟨Z1093,(R Z4632 u109 109),Z7439,Z1093⟩,⟨(R u4 Z1825 4),(R Z5394 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2809 53),Z5859,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4128,Z6912,(R u65 Z428 65)⟩,⟨Z1296,(R Z5072 u87 87),Z7670,Z1296⟩,⟨(R Z2159 u46 46),Z5507,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2974 121),Z6080,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4281 u109 109),Z7020,(R u78 Z689 78)⟩,⟨(R Z1441 u96 96),(R Z5188 u126 126),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 (R u110 Z2481 110) 112),(R (R Z5667 u102 102) u106 106),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3323,Z6294,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,Z6524,(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R Z4520 u103 103),Z7296,Z958⟩,⟨(R u32 Z1620 32),Z5322,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2710,(R Z5780 u106 106),Z2710,Z2710⟩⟩,⟨⟨(R u78 Z262 78),Z3797,Z6749,(R u78 Z262 78)⟩,⟨Z1127,Z4682,Z7462,Z1127⟩,⟨(R u68 Z1862 68),Z5416,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u64 Z2879 64),Z5947,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z523,Z4174,Z6932,Z523⟩,⟨Z1328,Z5098,Z7733,Z1328⟩,⟨Z2216,(R Z5539 u103 103),Z2216,Z2216⟩,⟨Z3060,Z6136,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z711 15),Z4312,Z7079,(R u15 Z711 15)⟩,⟨Z1474,(R (R Z5206 u87 87) u126 126),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z6322,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,Z6550,(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z4552 u103 103),Z7341,(R u4 Z990 4)⟩,⟨(R u65 Z1703 65),(R Z5354 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),Z5803,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3841,Z6823,(R u4 Z339 4)⟩,⟨(R u32 Z1190 32),Z4705,Z7502,(R u32 Z1190 32)⟩,⟨Z1985,(R Z5453 u102 102),Z1985,Z1985⟩,⟨(R u57 Z2916 57),Z5999,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4208 u87 87) u102 102),Z6956,(R u4 Z563 4)⟩,⟨Z1363,(R (R Z5136 u102 102) u126 126),Z7801,Z1363⟩,⟨Z2245,(R Z5560 u109 109),Z2245,Z2245⟩,⟨Z3105,Z6188,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z729 15),(R Z4363 u126 126),Z7150,(R u15 Z729 15)⟩,⟨Z1509,(R Z5234 u87 87),Z1509,Z1509⟩,⟨Z2601,(R (R Z5707 u102 102) u126 126),Z2601,Z2601⟩,⟨Z3488,Z6370,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z6602,(R u68 Z166 68)⟩,⟨(R u53 Z1039 53),(R Z4587 u106 106),Z7405,(R u53 Z1039 53)⟩,⟨Z1773,(R Z5373 u106 106),Z1773,Z1773⟩,⟨(R u53 Z2754 53),(R Z5827 u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,Z6891,(R u68 Z377 68)⟩,⟨(R u57 Z1244 57),(R Z4724 u126 126),Z7586,(R u57 Z1244 57)⟩,⟨(R u112 Z2076 112),(R Z5483 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2941 121),Z6050,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4248 u87 87) u126 126),Z6989,(R u15 Z615 15)⟩,⟨(R Z1393 u123 123),Z5159,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2319 u46 46),Z5583,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3260 u123 123) u128 128),Z6236,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4406,Z7194,(R u65 Z849 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5273 u87 87) u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2636,(R (R (R Z5730 u103 103) u109 109) u126 126),Z2636,Z2636⟩,⟨Z3540,Z6426,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,Z6486,(R u65 Z24 65)⟩,⟨Z916,(R Z4493 u102 102),Z7251,Z916⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5307 u87 87),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2693,(R Z5760 u106 106),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3780,Z6702,(R u65 Z213 65)⟩,⟨Z1104,(R Z4637 u109 109),Z7446,Z1104⟩,⟨(R u4 Z1833 4),Z5404,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),Z5863,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R Z4142 u102 102),Z6918,Z440⟩,⟨Z1305,(R Z5077 u103 103),Z7685,Z1305⟩,⟨Z2189,(R Z5523 u102 102),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6092,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4290,Z7034,(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1445 u96 96),(R Z5192 u126 126),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u112 Z2487 112),(R (R Z5671 u102 102) u106 106),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,Z6302,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,Z6534,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),(R Z4532 u103 103),Z7300,(R Z968 u87 87)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5328 u102 102),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2716,(R (R Z5784 u106 106) u126 126),Z2716,Z2716⟩⟩,⟨⟨(R u15 Z290 15),Z3803,Z6779,(R u15 Z290 15)⟩,⟨Z1141,(R Z4688 u126 126),Z7469,Z1141⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨Z2895,Z5962,Z2895,Z2895⟩⟩,⟨⟨(R Z541 u79 79),(R Z4182 u126 126),Z6936,(R Z541 u79 79)⟩,⟨Z1336,(R Z5105 u106 106),Z7751,Z1336⟩,⟨Z2222,(R (R Z5543 u106 106) u109 109),Z2222,Z2222⟩,⟨(R u64 Z3071 64),Z6146,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4330 u106 106),Z7115,(R u15 Z715 15)⟩,⟨Z1487,(R Z5218 u87 87),Z1487,Z1487⟩,⟨Z2560,(R Z5695 u102 102),Z2560,Z2560⟩,⟨Z3417,Z6330,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,Z6560,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z4560 u106 106) u109 109),Z7367,(R u68 Z1006 68)⟩,⟨Z1726,(R Z5359 u102 102),Z1726,Z1726⟩,⟨(R u117 Z2738 117),Z5808,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,Z6837,(R u4 Z346 4)⟩,⟨Z1205,Z4711,Z7516,Z1205⟩,⟨Z2001,(R (R Z5462 u103 103) u126 126),Z2001,Z2001⟩,⟨(R u57 Z2921 57),Z6010,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4220 u87 87),Z6965,(R u68 Z577 68)⟩,⟨Z1368,(R Z5142 u103 103),Z7810,Z1368⟩,⟨(R Z2268 u48 48),(R (R Z5564 u109 109) u126 126),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6200,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4374 u102 102),Z7178,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1518,(R (R (R Z5250 u87 87) u102 102) u109 109),Z1518,Z1518⟩,⟨Z2608,(R (R Z5714 u103 103) u106 106),Z2608,Z2608⟩,⟨Z3495,Z6394,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,Z6618,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4598,Z7420,(R u117 Z1058 117)⟩,⟨Z1788,(R Z5379 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R Z5831 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z3886,Z6898,Z387⟩,⟨(R u121 Z1265 121),(R Z4730 u126 126),Z7597,(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z5487 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6058,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u78 Z633 78),Z4254,Z6998,(R u78 Z633 78)⟩,⟨(R u32 Z1401 32),(R Z5166 u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2412,(R (R (R Z5653 u102 102) u103 103) u106 106),Z2412,Z2412⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6249,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z875,(R Z4413 u126 126),Z7199,Z875⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5277 u87 87) u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2658,(R (R Z5741 u103 103) u126 126),Z2658,Z2658⟩,⟨Z3563,Z6442,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z6498,(R u65 Z28 65)⟩,⟨Z930,(R Z4499 u102 102),Z7272,Z930⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5311 u87 87),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2699,(R (R Z5765 u106 106) u109 109),Z2699,Z2699⟩⟩,⟨⟨Z228,Z3786,Z6717,Z228⟩,⟨Z1115,(R (R Z4642 u109 109) u126 126),Z7451,Z1115⟩,⟨(R u4 Z1838 4),Z5408,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2833 117),Z5867,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4152 u106 106),Z6922,(R Z462 u14 14)⟩,⟨Z1313,Z5082,Z7702,Z1313⟩,⟨Z2195,(R Z5529 u102 102),Z2195,Z2195⟩,⟨(R u57 Z3010 57),Z6114,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4302,Z7065,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1461,(R (R Z5197 u87 87) u103 103),Z1461,Z1461⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z5676 u102 102),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3353,Z6308,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,Z6539,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z4538 u103 103),Z7305,(R u4 Z976 4)⟩,⟨Z1659,Z5334,Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R (R Z5788 u106 106) u126 126),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3823,Z6786,Z304⟩,⟨Z1151,Z4694,Z7477,Z1151⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5444 u102 102) u106 106),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2904,Z5975,Z2904,Z2904⟩⟩,⟨⟨Z546,Z4186,Z6940,Z546⟩,⟨Z1340,Z5112,Z7773,Z1340⟩,⟨Z2233,(R (R Z5549 u106 106) u126 126),Z2233,Z2233⟩,⟨Z3093,Z6163,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z719 15),Z4352,Z7129,(R u15 Z719 15)⟩,⟨Z1498,(R (R Z5223 u87 87) u102 102),Z1498,Z1498⟩,⟨Z2579,(R Z5699 u102 102),Z2579,Z2579⟩,⟨Z3424,Z6342,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,Z6570,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z4573 u106 106),Z7385,(R u68 Z1013 68)⟩,⟨Z1736,(R (R Z5363 u103 103) u106 106),Z1736,Z1736⟩,⟨(R u117 Z2743 117),Z5813,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,Z6853,(R u4 Z353 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z4716 u126 126),Z7528,(R (R Z1230 u87 87) u96 96)⟩,⟨Z2031,(R Z5470 u106 106),Z2031,Z2031⟩,⟨(R u57 Z2928 57),Z6033,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4232 u87 87),Z6974,(R u68 Z587 68)⟩,⟨Z1375,(R Z5148 u106 106),Z7846,Z1375⟩,⟨Z2276,(R Z5575 u126 126),Z2276,Z2276⟩,⟨(R u64 Z3173 64),Z6210,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4389 u109 109),Z7182,(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),(R (R Z5257 u87 87) u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2613,(R Z5719 u103 103),Z2613,Z2613⟩,⟨Z3506,Z6409,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3732,Z6634,(R u68 Z174 68)⟩,⟨(R Z1070 u87 87),Z4608,Z7428,(R Z1070 u87 87)⟩,⟨Z1799,Z5385,Z1799,Z1799⟩,⟨(R u53 Z2762 53),(R (R Z5835 u109 109) u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3934 u106 106),Z6904,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5061 u87 87) u102 102),Z7634,(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z5498,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),Z6064,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4266 u102 102),Z7004,(R u78 Z681 78)⟩,⟨Z1418,(R Z5171 u109 109),Z1418,Z1418⟩,⟨(R u15 Z2416 15),(R (R Z5658 u102 102) u103 103),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3275 64),Z6258,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z885,Z4418,Z7222,Z885⟩,⟨(R u15 Z1567 15),(R (R Z5286 u87 87) u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2665 u123 123),(R Z5747 u103 103),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3570,Z6454,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3578,Z6464,(R u1 Z15 1)⟩,⟨Z899,(R Z4480 u102 102),Z7232,Z899⟩,⟨(R u15 Z1572 15),(R (R Z5291 u87 87) u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2670,(R (R Z5752 u103 103) u126 126),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z182 1),Z3739,Z6654,(R u1 Z182 1)⟩,⟨Z1087,Z4620,Z7436,Z1087⟩,⟨(R Z1817 u103 103),(R Z5391 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,Z5856,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R Z4122 u87 87),Z6909,(R u65 Z422 65)⟩,⟨Z1288,(R Z5069 u87 87),Z7664,Z1288⟩,⟨Z2151,(R Z5504 u126 126),Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z6074,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4276 u106 106),Z7016,(R u78 Z686 78)⟩,⟨Z1430,(R Z5185 u126 126),Z1430,Z1430⟩,⟨(R u15 Z2421 15),(R (R Z5663 u102 102) u106 106),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3317,Z6274,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3629,Z6512,(R u65 Z33 65)⟩,⟨Z942,(R Z4510 u102 102),Z7284,Z942⟩,⟨(R u32 Z1617 32),Z5318,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2705,(R (R Z5777 u106 106) u126 126),Z2705,Z2705⟩⟩,⟨⟨(R Z253 u14 14),Z3793,Z6728,(R Z253 u14 14)⟩,⟨Z1124,Z4676,Z7458,Z1124⟩,⟨(R u68 Z1857 68),(R Z5413 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2876 64),(R Z5872 u126 126),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z493,Z4167,Z6927,Z493⟩,⟨Z1325,(R Z5092 u106 106),Z7716,Z1325⟩,⟨Z2210,(R Z5536 u103 103),Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z6129,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4309,Z7074,(R u15 Z708 15)⟩,⟨Z1471,(R Z5203 u87 87),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5682 u102 102) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z6316,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3680,Z6546,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4546 u103 103) u126 126),Z7334,(R u4 Z986 4)⟩,⟨(R u65 Z1694 65),Z5339,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),(R (R Z5794 u109 109) u126 126),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3837,Z6796,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u32 Z1184 32),(R Z4702 u126 126),Z7492,(R u32 Z1184 32)⟩,⟨(R Z1949 u46 46),(R Z5450 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2910 u128 128),Z5990,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4198 u87 87),Z6948,(R u4 Z557 4)⟩,⟨Z1355,(R Z5129 u102 102),Z7794,Z1355⟩,⟨(R Z2241 u123 123),Z5556,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3101 u123 123) u128 128),Z6182,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4358,Z7138,(R u15 Z724 15)⟩,⟨(R u32 Z1504 32),(R Z5231 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2585,(R Z5704 u102 102),Z2585,Z2585⟩,⟨Z3467,Z6362,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,Z6590,(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R (R Z4584 u106 106) u126 126),Z7402,(R u53 Z1030 53)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5370 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2750 117),(R Z5824 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,Z6886,(R u68 Z371 68)⟩,⟨Z1235,(R Z4721 u126 126),Z7576,Z1235⟩,⟨(R Z2055 u48 48),Z5478,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2934 121),Z6042,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R Z4244 u87 87),Z6982,Z599⟩,⟨(R Z1390 u123 123),(R (R Z5155 u106 106) u126 126),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2308,Z5580,Z2308,Z2308⟩,⟨Z3257,Z6224,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z840 65),Z4402,Z7191,(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5268 u87 87) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2623,(R (R Z5726 u103 103) u109 109),Z2623,Z2623⟩,⟨Z3536,Z6418,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z6476,(R u65 Z21 65)⟩,⟨Z913,(R Z4490 u102 102),Z7239,Z913⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5303 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2690,(R Z5757 u106 106),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z207 65),Z3775,Z6678,(R u65 Z207 65)⟩,⟨Z1098,(R Z4633 u109 109),Z7441,Z1098⟩,⟨(R u4 Z1827 4),(R (R Z5395 u109 109) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2810 53),(R Z5860 u126 126),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4134,Z6914,(R u65 Z430 65)⟩,⟨Z1299,Z5073,Z7671,Z1299⟩,⟨Z2160,(R Z5508 u126 126),Z2160,Z2160⟩,⟨(R u121 Z2976 121),Z6082,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4282 u109 109),Z7024,(R u78 Z690 78)⟩,⟨(R Z1442 u96 96),Z5189,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R (R Z5668 u102 102) u106 106),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3325,Z6296,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,Z6525,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z4521 u103 103) u109 109),Z7297,(R Z964 u87 87)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5324,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2713,(R (R Z5781 u106 106) u126 126),Z2713,Z2713⟩⟩,⟨⟨(R u78 Z268 78),Z3799,Z6754,(R u78 Z268 78)⟩,⟨Z1128,Z4684,Z7465,Z1128⟩,⟨(R u68 Z1863 68),(R Z5417 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2882,Z5954,Z2882,Z2882⟩⟩,⟨⟨Z529,Z4175,Z6933,Z529⟩,⟨Z1329,(R Z5100 u126 126),Z7735,Z1329⟩,⟨Z2217,(R (R Z5540 u103 103) u126 126),Z2217,Z2217⟩,⟨(R u64 Z3065 64),Z6138,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4322 u102 102),Z7080,(R u15 Z712 15)⟩,⟨Z1475,(R Z5207 u87 87),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5686 u102 102) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,Z6324,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3686,Z6552,(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z4555 u106 106),Z7350,(R u68 Z999 68)⟩,⟨Z1712,(R (R Z5355 u102 102) u109 109),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z5804,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3854,Z6826,(R u4 Z340 4)⟩,⟨(R u32 Z1191 32),Z4706,Z7504,(R u32 Z1191 32)⟩,⟨Z1986,(R (R Z5456 u103 103) u109 109),Z1986,Z1986⟩,⟨(R u57 Z2917 57),Z6002,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4210 u87 87) u103 103),Z6960,(R u4 Z564 4)⟩,⟨Z1364,(R Z5137 u102 102),Z7803,Z1364⟩,⟨Z2246,(R Z5561 u109 109),Z2246,Z2246⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6193,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4364 u126 126),Z7173,(R u15 Z730 15)⟩,⟨(R u32 Z1511 32),(R (R (R Z5247 u87 87) u102 102) u103 103),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2602,(R (R Z5708 u103 103) u106 106),Z2602,Z2602⟩,⟨Z3489,Z6378,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,Z6604,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R Z4588 u106 106),Z7408,(R u53 Z1041 53)⟩,⟨Z1776,(R (R Z5374 u106 106) u109 109),Z1776,Z1776⟩,⟨(R u53 Z2755 53),(R Z5828 u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3883,Z6892,(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z4726,Z7588,(R u57 Z1248 57)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5484 u109 109),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2942 121),Z6052,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,(R Z4250 u87 87),Z6992,Z618⟩,⟨Z1394,Z5161,Z1394,Z1394⟩,⟨(R Z2320 u46 46),(R Z5584 u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3261 u128 128),Z6238,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z859,Z4407,Z7195,Z859⟩,⟨(R u32 Z1560 32),(R (R Z5274 u87 87) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2639,(R (R Z5731 u103 103) u109 109),Z2639,Z2639⟩,⟨Z3542,Z6428,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z6493,(R u65 Z25 65)⟩,⟨Z917,(R Z4496 u102 102),Z7254,Z917⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5308 u87 87) u126 126),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2694,(R (R Z5762 u106 106) u109 109),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3782,Z6714,(R u65 Z214 65)⟩,⟨Z1105,(R Z4638 u109 109),Z7447,Z1105⟩,⟨(R u4 Z1834 4),Z5405,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),(R Z5864 u126 126),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z450,(R Z4143 u102 102),Z6919,Z450⟩,⟨Z1308,(R Z5078 u106 106),Z7690,Z1308⟩,⟨Z2190,(R (R Z5524 u102 102) u109 109),Z2190,Z2190⟩,⟨(R u57 Z3001 57),Z6094,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4294,Z7038,(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1446 u96 96),(R Z5193 u87 87),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2489 112),(R (R Z5672 u102 102) u109 109),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3341,Z6304,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z6536,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),(R Z4533 u103 103),Z7301,(R Z969 u87 87)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5329 u103 103),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2717,(R Z5785 u106 106),Z2717,Z2717⟩⟩,⟨⟨(R u15 Z296 15),Z3806,Z6781,(R u15 Z296 15)⟩,⟨Z1146,Z4690,Z7471,Z1146⟩,⟨(R u53 Z1874 53),(R Z5429 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2897,Z5966,Z2897,Z2897⟩⟩,⟨⟨Z543,(R Z4183 u126 126),Z6937,Z543⟩,⟨Z1337,(R Z5107 u109 109),Z7756,Z1337⟩,⟨Z2224,(R Z5546 u106 106),Z2224,Z2224⟩,⟨Z3072,Z6150,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z716 15),Z4336,Z7122,(R u15 Z716 15)⟩,⟨Z1495,(R Z5219 u87 87),Z1495,Z1495⟩,⟨Z2572,(R (R Z5696 u102 102) u126 126),Z2572,Z2572⟩,⟨Z3418,Z6332,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,Z6561,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4565 u106 106),Z7375,(R u68 Z1008 68)⟩,⟨Z1729,(R Z5360 u102 102),Z1729,Z1729⟩,⟨(R u117 Z2739 117),(R Z5809 u126 126),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,Z6839,(R u4 Z347 4)⟩,⟨Z1221,(R Z4713 u126 126),Z7520,Z1221⟩,⟨Z2002,(R Z5464 u106 106),Z2002,Z2002⟩,⟨(R u57 Z2922 57),Z6018,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4222 u87 87) u109 109),Z6968,(R u68 Z580 68)⟩,⟨Z1370,(R Z5144 u103 103),Z7818,Z1370⟩,⟨(R u112 Z2273 112),(R Z5565 u109 109),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6202,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4378 u103 103),Z7179,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1531,(R (R Z5253 u87 87) u102 102),Z1531,Z1531⟩,⟨Z2609,(R (R (R Z5715 u103 103) u106 106) u126 126),Z2609,Z2609⟩,⟨Z3498,Z6402,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,Z6622,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z4600,Z7423,(R u117 Z1059 117)⟩,⟨Z1789,(R (R Z5380 u106 106) u126 126),Z1789,Z1789⟩,⟨(R u53 Z2759 53),(R Z5832 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3889,Z6899,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z4731 u126 126),Z7602,(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,Z6060,Z2946,Z2946⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4258,Z6999,(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1405 32),(R Z5168 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2413,(R (R Z5654 u102 102) u103 103),Z2413,Z2413⟩,⟨(R u64 Z3269 64),Z6250,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z877,(R Z4414 u126 126),Z7212,Z877⟩,⟨Z1564,(R Z5281 u87 87),Z1564,Z1564⟩,⟨(R Z2660 u123 123),(R Z5742 u103 103),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3566,Z6450,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,Z6500,(R u65 Z29 65)⟩,⟨Z935,(R Z4501 u102 102),Z7275,Z935⟩,⟨(R u32 Z1611 32),(R (R Z5312 u87 87) u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2700,(R (R (R Z5766 u106 106) u109 109) u126 126),Z2700,Z2700⟩⟩,⟨⟨Z244,Z3787,Z6721,Z244⟩,⟨Z1116,(R (R Z4644 u109 109) u126 126),Z7453,Z1116⟩,⟨(R u68 Z1848 68),Z5409,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2834 117),(R Z5868 u126 126),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4156,Z6923,(R Z466 u14 14)⟩,⟨Z1315,Z5084,Z7709,Z1315⟩,⟨Z2196,(R (R Z5530 u102 102) u126 126),Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6118,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4305 u126 126),Z7068,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1464,(R (R Z5198 u87 87) u106 106),Z1464,Z1464⟩,⟨(R u112 Z2498 112),(R Z5677 u102 102),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3355,Z6309,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,Z6541,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z4540 u103 103),Z7309,(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5335,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z5790 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3828,Z6787,(R (R Z328 u79 79) u87 87)⟩,⟨Z1153,Z4696,Z7480,Z1153⟩,⟨Z1937,(R Z5445 u102 102),Z1937,Z1937⟩,⟨(R Z2906 u128 128),Z5978,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4187,Z6941,(R u4 Z548 4)⟩,⟨Z1341,(R Z5113 u126 126),Z7779,Z1341⟩,⟨(R Z2236 u123 123),(R Z5550 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3094,Z6170,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z720 15),Z4353,Z7131,(R u15 Z720 15)⟩,⟨Z1499,(R (R Z5224 u87 87) u103 103),Z1499,Z1499⟩,⟨Z2581,(R (R Z5700 u102 102) u126 126),Z2581,Z2581⟩,⟨Z3462,Z6350,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3708,Z6572,(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R Z4577 u106 106),Z7386,(R u68 Z1015 68)⟩,⟨Z1741,(R Z5364 u103 103),Z1741,Z1741⟩,⟨(R u117 Z2744 117),(R Z5814 u126 126),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,Z6872,(R u68 Z361 68)⟩,⟨(R Z1231 u87 87),Z4717,Z7536,(R Z1231 u87 87)⟩,⟨Z2033,(R (R Z5471 u106 106) u126 126),Z2033,Z2033⟩,⟨(R u57 Z2929 57),Z6034,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4236 u87 87),Z6975,(R u68 Z589 68)⟩,⟨Z1379,(R (R Z5149 u106 106) u109 109),Z1379,Z1379⟩,⟨Z2278,Z5576,Z2278,Z2278⟩,⟨(R Z3183 u46 46),Z6212,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4390 u109 109),Z7185,(R u1 Z817 1)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R (R Z5260 u87 87) u103 103) u109 109),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2618,(R Z5721 u103 103),Z2618,Z2618⟩,⟨Z3527,Z6410,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z175,Z3733,Z6636,Z175⟩,⟨Z1076,Z4609,Z7431,Z1076⟩,⟨(R Z1813 u103 103),Z5386,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2763 53),(R Z5836 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3954,Z6905,(R u1 Z404 1)⟩,⟨(R u121 Z1276 121),(R (R Z5063 u87 87) u106 106),Z7640,(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5499,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z6066,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4270 u103 103),Z7006,(R u110 (R u78 Z682 78) 110)⟩,⟨Z1422,Z5178,Z1422,Z1422⟩,⟨(R u15 Z2417 15),(R (R Z5659 u102 102) u103 103),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6260,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨Z887,Z4419,Z7224,Z887⟩,⟨Z1568,(R (R Z5287 u87 87) u109 109),Z1568,Z1568⟩,⟨Z2666,(R (R Z5748 u103 103) u126 126),Z2666,Z2666⟩,⟨Z3572,Z6456,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37930 ok37930)
