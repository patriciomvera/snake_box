import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6124994653782087483412) (lf 90117)) (node (lf 30239724216359) (lf 1144040758250029158) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019871287689374) (lf 1144016568389828666) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 131407143297191) (lf 1022439171270885398) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3211625) (lf 8191210135125922136086) (lf 1812062219)) (node (lf 97318390243469) (lf 10604183630) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 963886874261880908) (lf 4899528773) (lf 4899528773)) (node (lf 1941737) (lf 1022439172210409508) (lf 1941737) (lf 1941737))) (node (node (lf 117110136316053) (lf 138550008184837) (lf 6936768495413189017636) (lf 117110136316053)) (node (lf 103916265447573) (lf 9371981911925203976236) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 1135033565236215908) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440295513) (lf 1130511271360757822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14832328845) (lf 1026926277217255488) (lf 8191345261806441168952) (lf 14832328845)) (node (lf 34638576115739) (lf 138550545317940) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810651) (lf 1022407284896333838) (lf 1810651) (lf 1810651)) (node (lf 3293461) (lf 6789194529629104635916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3293511) (lf 8117306064141126238228) (lf 1597575)) (node (lf 1384489) (lf 94568604172332) (lf 1384489) (lf 1384489)) (node (lf 4362543153) (lf 1135032462905999418) (lf 4362543153) (lf 4362543153)) (node (lf 13282196222757233557544) (lf 972862188551864346) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 94567463469188) (lf 3473779) (lf 891802890870751264) (lf 94567463469188)) (node (lf 34637904994319) (lf 1144039660281905252) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285601153092) (lf 16912416844) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056437) (lf 1022438072832983078) (lf 2056437) (lf 2056437))) (node (node (lf 118209782210711) (lf 139646903238702) (lf 8117360117232259432486) (lf 118209782210711)) (node (lf 65425170161703) (lf 1026922976333217838) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 138000521257008) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054572732) (lf 972886377807675462) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 122606218076303) (lf 16912056325) (lf 8560262136579375169606) (lf 122606218076303)) (node (lf 1548349) (lf 1135032462503346228) (lf 1548349) (lf 1548349)) (node (lf 14967070879) (lf 990869989991612430) (lf 14967070879) (lf 14967070879)) (node (lf 3359011) (lf 7969876222341210996748) (lf 3359011) (lf 3359011)))) (node (node (node (lf 122887) (lf 3424599) (lf 8117396136133673811988) (lf 122887)) (node (lf 12416524453) (lf 98966650683444) (lf 12416524453) (lf 12416524453)) (node (lf 14161584323) (lf 981890277923471424) (lf 14161584323) (lf 14161584323)) (node (lf 1941731) (lf 124807320944672) (lf 1941731) (lf 1941731))) (node (node (lf 3288604689) (lf 3473791) (lf 999895880608120864) (lf 3288604689)) (node (lf 1466419) (lf 7896044227642150830124) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 139646433427534) (lf 14295916739) (lf 14295916739)) (node (lf 8121131109) (lf 1022420481854636088) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 138550545121285) (lf 8117414165925346115632) (lf 5973155865)) (node (lf 135802505322647) (lf 138552692867118) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601361141784) (lf 76972457984012) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 211114689232960) (lf 1022439175968505948) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 1297071879269580816) (lf 116557293224020) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12953559221) (lf 963870381587398710) (lf 12953559221) (lf 12953559221)) (node (lf 811075) (lf 1022421578950361108) (lf 811075) (lf 811075)) (node (lf 3457325) (lf 8117243010447808053262) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3244383) (lf 6936714444521079078934) (lf 335889)) (node (lf 837764100167843978) (lf 105563720089664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125357547602052) (lf 8486484164185122619456) (lf 125357547602052) (lf 125357547602052)) (node (lf 2072813) (lf 792723701014855716) (lf 2072813) (lf 2072813))) (node (node (lf 12013756563) (lf 16912728197) (lf 990896377800671264) (lf 12013756563)) (node (lf 33538930286629) (lf 94566053691436) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 981902374564741206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 1044936275599843384) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698143899) (lf 981886982408585274) (lf 7305757431078695960632) (lf 14698143899)) (node (lf 94300641436780481642561560) (lf 8043618184630142189620) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122610379350227) (lf 891789698677653516) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 6051207673089068548108) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 138553095569415) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 1135033562149208118) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307497435301) (lf 747680008159674390) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522869) (lf 7969741115451901263886) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 738671705165398036) (lf 155659)) (node (lf 88859811084653856798556166) (lf 139647037456504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356228145) (lf 8043735281518988918842) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076843046387410583718) (lf 124804904779802) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624254603) (lf 3342697) (lf 8560280124589605617686) (lf 13624254603)) (node (lf 130304007577741) (lf 1026937273877037140) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 138552692867148) (lf 7047028805) (lf 7047028805)) (node (lf 958563) (lf 1022413883576811558) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 1144008872412823596) (lf 8560081973902582349860) (lf 47832447000599)) (node (lf 103915996881045) (lf 864790088797028398) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 1144052859119059044) (lf 52232775720983) (lf 52232775720983)) (node (lf 8120901689) (lf 1022439173955239998) (lf 8120901689) (lf 8120901689))) (node (node (lf 14832607381) (lf 138551350525957) (lf 8117450201319434911804) (lf 14832607381)) (node (lf 94905178124558541550600218) (lf 1144013269854961716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810645) (lf 1022413881966198798) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 8560081960708442816524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3457357) (lf 8117315071340380995604) (lf 1335443)) (node (lf 7046766631) (lf 102265185058862) (lf 7046766631) (lf 7046766631)) (node (lf 106115691421881) (lf 9371981919621785370682) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108541542568) (lf 1044919782925426714) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961448974183116652550) (lf 3375481) (lf 792724797103849504) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 864785690750468140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339946054) (lf 116556286296142) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056439) (lf 1022418282294476848) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551489900678) (lf 864790093561856052) (lf 8117414160427787976742) (lf 7896026205551489900678)) (node (lf 93696104730988573316399126) (lf 954868679756480558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 124807724097604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523604031) (lf 999907975571947590) (lf 8523604031) (lf 8523604031))) (node (node (lf 122608365592727) (lf 139646433067013) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738221977645) (lf 138550545678388) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 675621314609987604) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227941) (lf 8560262104693537964044) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3227993) (lf 8117450179329202356244) (lf 1171591)) (node (lf 15637881001) (lf 1026920781202620470) (lf 15637881001) (lf 15637881001)) (node (lf 8338874188302428700867) (lf 1144019866924728384) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 124807857881120) (lf 1958091) (lf 1958091))) (node (node (lf 3422724115) (lf 3244417) (lf 882806686598234144) (lf 3422724115)) (node (lf 12282405043) (lf 9371783753541599313964) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8486484175180238897236) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1022424879901212728) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144013270459334708) (lf 8191210149419573297200) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 119854821228590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 747674510601535500) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 5460875833932270125068) (lf 3227907) (lf 3227907))) (node (node (lf 87650737709102135901454371) (lf 1144030862645379156) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685058221) (lf 8043735279319965663286) (lf 12685058221) (lf 12685058221)) (node (lf 1859779) (lf 1022425976996937748) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 7010456380421731205134) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598057) (lf 3375461) (lf 6789194535126662774806) (lf 598057)) (node (lf 33538393350157) (lf 981890282486972480) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834058006599) (lf 8486529200181396406336) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484269) (lf 846766896543399972) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801122323) (lf 810742499986800684) (lf 990899676335603744) (lf 46732801122323)) (node (lf 93089501971846011145191444) (lf 8412670155297269645356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 138552827379798) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1022424880169648188) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111115) (lf 138550948454458) (lf 8560136028093227171896) (lf 14698111115)) (node (lf 106115288719529) (lf 864790089602433076) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610245001371) (lf 990868890479984652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 792710503452639244) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691405495) (lf 864793388137316410) (lf 106115691405495) (lf 106115691405495)) (node (lf 8707908163813707907236) (lf 1022418280549646358) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473719) (lf 8117396132835138928654) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 891794094777696276) (lf 77978150488493595035746308)) (node (lf 100616656707747) (lf 139654889267326) (lf 100616656707747) (lf 100616656707747)) (node (lf 4362592305) (lf 8043744288718243676218) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755017) (lf 828747000475746330) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476885643) (lf 3457387) (lf 7010591495007622332442) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 117658348355670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 138552827101260) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 1022420480646676518) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 105562042269742) (lf 7231970443788607258660) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 864791188308672558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 139654889193592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 1022425980218163268) (lf 1007707) (lf 1007707))) (node (node (lf 120958896783508) (lf 1144019867394883648) (lf 8191237178713918963774) (lf 120958896783508)) (node (lf 105016045559963) (lf 9371900851529957670964) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 1022420479036063758) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 7305739392490930634764) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3440975) (lf 7010555462912068419604) (lf 106501)) (node (lf 3825606697) (lf 10604183598) (lf 3825606697) (lf 3825606697)) (node (lf 869299194305118384) (lf 105558351380544) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 909387) (lf 91266109194272) (lf 909387) (lf 909387))) (node (node (lf 86871016292486) (lf 3473785) (lf 999890383049900064) (lf 86871016292486)) (node (lf 26941189365777) (lf 7084360466799689891884) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107603027) (lf 119854821228622) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 891809489886953520) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 954862086109429812) (lf 6936804530807277813808) (lf 2214797335)) (node (lf 105015777091751) (lf 138551350525998) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 639588119544446988) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 990910671921840216) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999903581552459926) (lf 16912523342) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559227) (lf 837769594302578742) (lf 12953559227) (lf 12953559227)) (node (lf 14967087321) (lf 738671709393289236) (lf 14967087321) (lf 14967087321)) (node (lf 3162407) (lf 6051198666989325418510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 139271) (lf 3359067) (lf 792716001010778134) (lf 139271)) (node (lf 3959791659) (lf 864793393640243258) (lf 3959791659) (lf 3959791659)) (node (lf 55530505183301) (lf 1135023667215499328) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056363) (lf 124809334456352) (lf 2056363) (lf 2056363))) (node (node (lf 3422773267) (lf 100066162417718) (lf 999900278654697504) (lf 3422773267)) (node (lf 12550856883) (lf 8043645201829859950636) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1026937271326900308) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 972878681226281016) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 138550680002614) (lf 8117459201921619902512) (lf 1269787)) (node (lf 31339772813353) (lf 1144039658134208558) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278171) (lf 828739303894351884) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 7969633027961332547596) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 117655797940229) (lf 11476983971) (lf 11476983971)) (node (lf 9298023808194401697964) (lf 963870383869182006) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 57731139018789) (lf 1022438071625023508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 828740400520101902) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3506533) (lf 7010591492808599076886) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1144019869072605248) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217785703672605851654) (lf 1135033562820296768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 882795693562429476) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 94566926090284) (lf 990910671452045344) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 8043744281021662281772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 1135032465053483098) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 1022435875286089788) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008776331) (lf 105562042384448) (lf 8560145035292481929272) (lf 102815008776331)) (node (lf 7084382990303170461848) (lf 8412580087702768582708) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9224362949183415074970) (lf 1044959917515800588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 990868890009731084) (lf 3211535) (lf 3211535))) (node (node (lf 125906229469349) (lf 1144039658604183652) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117047) (lf 8412580091001303466042) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214782563847118798918) (lf 882787996981035030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227961) (lf 8117423154432903200782) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1044916484389994516) (lf 1597573)) (node (lf 1035920284480454790) (lf 94568603811884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575929) (lf 981886981401952314) (lf 4362575929) (lf 4362575929)) (node (lf 13282196222757368004648) (lf 1022421579353014298) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42334217674763) (lf 3482023) (lf 8191210137324945391642) (lf 42334217674763)) (node (lf 8707709974640019669132) (lf 1144034162723766362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 125352379449420) (lf 14698504331) (lf 14698504331)) (node (lf 811091) (lf 891803992328814630) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 8926461998) (lf 7969849213937586257956) (lf 118208171548823)) (node (lf 31339772796951) (lf 864793387331960878) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 137998776426518) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 999906876060319812) (lf 2056411) (lf 2056411))) (node (node (lf 87421577519247) (lf 126450682920965) (lf 8560262132181328658494) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 981883682867068980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576312102422495310) (lf 891790798189281294) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3244321) (lf 8560117989505461846028) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3424597) (lf 7010591491709087449108) (lf 1155205)) (node (lf 11879653543) (lf 98966650322996) (lf 11879653543) (lf 11879653543)) (node (lf 106115490054320) (lf 138551350624320) (lf 106115490054320) (lf 106115490054320)) (node (lf 1007659) (lf 101161713991712) (lf 1007659) (lf 1007659))) (node (node (lf 2214731791) (lf 3359103) (lf 855780690384781344) (lf 2214731791)) (node (lf 11879686313) (lf 8412535047308448284716) (lf 11879686313) (lf 11879686313)) (node (lf 6107586627) (lf 138553766740046) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 1130524464560963632) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 7969822198936891752496) (lf 3825410069)) (node (lf 135802102669463) (lf 16912056366) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495457864) (lf 675616916563476492) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1148555359906676926) (lf 1022439175700070488) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 158331889188880) (lf 1026937272199315540) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100906021045) (lf 864791192066850870) (lf 139100906021045) (lf 139100906021045)) (node (lf 14899970264) (lf 828743701940862996) (lf 14899970264) (lf 14899970264)) (node (lf 3309863) (lf 6051207674188580175886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204805) (lf 3490139) (lf 990874387567869974) (lf 204805)) (node (lf 12550774955) (lf 1035930179480633402) (lf 12550774955) (lf 12550774955)) (node (lf 97926681079912863791333380) (lf 8486466149786613104704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693645) (lf 127550328954912) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 117658348478550) (lf 990895278289027104) (lf 14161191059)) (node (lf 12550824083) (lf 954857684640301100) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 9371981933915436531796) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041811574325428) (lf 990893081346408504) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1270064574753816586) (lf 102263641702458) (lf 8191345257408394657840) (lf 1270064574753816586)) (node (lf 66524816023605) (lf 7084369478396991160372) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 1022421578413490188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 6789068428839538032652) (lf 3178761) (lf 3178761))) (node (node (lf 29140078338083) (lf 1144031962157006934) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823350956091) (lf 8486529194683838267446) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307766132933) (lf 693636812631130134) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 1044913185855111182) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92369178378372) (lf 3424615) (lf 8117396137233185439766) (lf 92369178378372)) (node (lf 103915460059301) (lf 125354929586252) (lf 103915460059301) (lf 103915460059301)) (node (lf 126457193447558) (lf 1144052856703139904) (lf 126457193447558) (lf 126457193447558)) (node (lf 2089199) (lf 972867686110003236) (lf 2089199) (lf 2089199))) (node (node (lf 12147925139) (lf 981879285827190828) (lf 6789149506826970382372) (lf 12147925139)) (node (lf 103915996995749) (lf 9371927868729675431980) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 138553095815258) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 1044938474623098940) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094669) (lf 963875882433953856) (lf 8560172056890246201400) (lf 10403094669)) (node (lf 864792845495894168) (lf 9371810779537410097204) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 191321265094740) (lf 693632414584619022) (lf 191321265094740) (lf 191321265094740)) (node (lf 3178773) (lf 7305649320498383061004) (lf 3178773) (lf 3178773))) (node (node (lf 8412526037914533249156) (lf 138553900974085) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866527) (lf 954865381221695546) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777063) (lf 972859989528608790) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 8560181040999756775438) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 6493929535256949604372) (lf 155653)) (node (lf 30239724199971) (lf 16912523384) (lf 30239724199971) (lf 30239724199971)) (node (lf 1144019871287656606) (lf 981886979388588090) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9076870068535266394310) (lf 1044917583902171158) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3228009) (lf 7969876227838769135638) (lf 9597722763)) (node (lf 130304007577765) (lf 16912728142) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286983) (lf 1026937269984591948) (lf 5973286983) (lf 5973286983)) (node (lf 1941681) (lf 1044925280483565604) (lf 1941681) (lf 1941681))) (node (node (lf 14295670933) (lf 138550008913964) (lf 7231916400593078714404) (lf 14295670933)) (node (lf 101716973625493) (lf 138550008807468) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9371981942711529554020) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 972881979761164350) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832607387) (lf 1035933474257108997) (lf 8560280143281303289912) (lf 14832607387)) (node (lf 32439015923739) (lf 1144013269854945332) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 747675610113163278) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 7969786150348663422988) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8191093040436098662420) (lf 1204363)) (node (lf 2751782949) (lf 138550009118764) (lf 2751782949) (lf 2751782949)) (node (lf 4362543137) (lf 9371972912422530613306) (lf 4362543137) (lf 4362543137)) (node (lf 15638257893) (lf 990876587061379098) (lf 15638257893) (lf 15638257893))) (node (node (lf 1171471) (lf 3506547) (lf 990882084149297184) (lf 1171471)) (node (lf 34637770711055) (lf 138553901432934) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 139646433427532) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 1044926379995193382) (lf 2007267) (lf 2007267))) (node (node (lf 6715326495144419672198) (lf 139647037456430) (lf 8560081975002093977638) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 102262634922030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 138001058127928) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548160517701820) (lf 1022435875957178438) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122608365592731) (lf 16912523340) (lf 8560280160873489334360) (lf 122608365592731)) (node (lf 35738222026805) (lf 9371972909123995729972) (lf 35738222026805) (lf 35738222026805)) (node (lf 17114587351) (lf 1022439170734014478) (lf 17114587351) (lf 17114587351)) (node (lf 3424547) (lf 8117450174931155845132) (lf 3424547) (lf 3424547)))) (node (node (node (lf 188423) (lf 3473751) (lf 8560117993903508357140) (lf 188423)) (node (lf 15637749925) (lf 138550545989684) (lf 15637749925) (lf 15637749925)) (node (lf 13624729795) (lf 1026926274868265024) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 107758783856672) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3506559) (lf 1044931877552914464) (lf 1204243)) (node (lf 3691421747) (lf 8043618180232095678508) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 139654889193550) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 855785090914435128) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 138550545784884) (lf 8191201142220318539824) (lf 10268893333)) (node (lf 135801968320663) (lf 1144030862041055278) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 124803965255692) (lf 14564384981) (lf 14564384981)) (node (lf 25770786880) (lf 1130525567025397852) (lf 25770786880) (lf 25770786880))) (node (node (lf 1335331) (lf 138552693268564) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 138550679535670) (lf 139101174472885) (lf 139101174472885)) (node (lf 811043) (lf 882786897469407252) (lf 811043) (lf 811043)) (node (lf 3522861) (lf 8559964868217642598414) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598033) (lf 3318163) (lf 7010501420816051503126) (lf 598033)) (node (lf 1417261) (lf 105563720106048) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 981890279936835648) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941677) (lf 1022413883442593828) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 16912728071) (lf 999903577189629984) (lf 14161240211)) (node (lf 33538930286613) (lf 138550008463404) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307530437) (lf 1135026967226826838) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 1044959920468590648) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 1026922978682372154) (lf 7969840217733447778360) (lf 12550627475)) (node (lf 106115288719541) (lf 837768494790950964) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610379350219) (lf 1022425976460066828) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 6789077436038792790028) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063587) (lf 138553095938138) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705591) (lf 138550679896118) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705543946405) (lf 1022408384944848918) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359031) (lf 8117315068041846112270) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 792714901499150356) (lf 286731)) (node (lf 88859811120682653817520134) (lf 139654889193477) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356228129) (lf 954865383637680186) (lf 35738356228129) (lf 35738356228129)) (node (lf 9076870067985174806694) (lf 738675007928172570) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403045515) (lf 3359083) (lf 6494001596149522546714) (lf 10403045515)) (node (lf 103915460010125) (lf 116558836727892) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 1144030862041055308) (lf 7047159881) (lf 7047159881)) (node (lf 958547) (lf 828753597545512998) (lf 958547) (lf 958547))) (node (node (lf 47832446984211) (lf 98964972404782) (lf 6936804524210208047140) (lf 47832446984211)) (node (lf 6936804533563976614036) (lf 138550545121326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 138553901121638) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 1044939574134726718) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832607373) (lf 138551351091264) (lf 8560172059089269456956) (lf 14832607373)) (node (lf 94905178115550791936065562) (lf 8412670159695316156468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2072797) (lf 828740403405979662) (lf 2072797) (lf 2072797)) (node (lf 3277079) (lf 6936804511016068513804) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490125) (lf 8560036929110215540756) (lf 1597587)) (node (lf 3288670245) (lf 105563719991342) (lf 3288670245) (lf 3288670245)) (node (lf 106115691421873) (lf 138550948331578) (lf 106115691421873) (lf 106115691421873)) (node (lf 893027) (lf 1044959918455324698) (lf 893027) (lf 893027))) (node (node (lf 9961593089371192508422) (lf 3408249) (lf 828753594659684384) (lf 9961593089371192508422)) (node (lf 1450033) (lf 981879282806931500) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 138552692867150) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023651) (lf 846773493613166640) (lf 2023651) (lf 2023651))) (node (node (lf 7896026205551422750854) (lf 98964972601396) (lf 7305766428382346068006) (lf 7896026205551422750854)) (node (lf 105015777091763) (lf 981890277923356718) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 138001997652038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975227999) (lf 1022439174492110918) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592719) (lf 139646433067015) (lf 122608365592719) (lf 122608365592719)) (node (lf 1423172670715281460) (lf 1144013269855305780) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 140202699612319) (lf 693635713119502356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260709) (lf 8191345237617185357836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8560262109091584475156) (lf 1237127)) (node (lf 8560118009301034123428) (lf 100066162311222) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 118753900298272) (lf 1958059) (lf 1958059))) (node (node (lf 5570207763) (lf 3309953) (lf 891813885987192864) (lf 5570207763)) (node (lf 12550840499) (lf 864785691555921964) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 981901275053113428) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 882806690289319992) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 1026920779524898870) (lf 7305793455477668479024) (lf 14563877013)) (node (lf 9076653868811560468630) (lf 138553095569454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647448) (lf 1022408384273760268) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260675) (lf 639588115048153100) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 981902375571374166) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1135023666544410678) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859747) (lf 972858890016981012) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 738668406630514702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 7010555464011580047382) (lf 79791760605869320014184452)) (node (lf 59927477755949) (lf 1026926278760759360) (lf 59927477755949) (lf 59927477755949)) (node (lf 47834057990211) (lf 1026926276210622528) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523735143) (lf 1022420480512458788) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801155093) (lf 819749699241558060) (lf 1044942872669356064) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 954857687056285740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 1144031961552978006) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 891816086956720188) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 7969849224932702535736) (lf 14698373275)) (node (lf 106115288719513) (lf 864790089736650804) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 999876089734742028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 828739301008474124) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 125353252028516) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691405471) (lf 864793388271534138) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 846759199962005526) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 8560117990604973473806) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 972858889278324756) (lf 1138821)) (node (lf 127005875314855) (lf 94568603566124) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592289) (lf 1135024766324490298) (lf 4362592289) (lf 4362592289)) (node (lf 66527500754985) (lf 846761398985261082) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 3506539) (lf 7969822186842263846938) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 138552827691094) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 1144031961552699468) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 1022421580158320678) (lf 974931) (lf 974931))) (node (node (lf 10256777044238889312262) (lf 105562176487470) (lf 8117414159328276348964) (lf 10256777044238889312262)) (node (lf 9002857884217955877012) (lf 100063611633710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 137998105337868) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 972885278296047684) (lf 1007675) (lf 1007675))) (node (node (lf 120958896783500) (lf 1144019867529101376) (lf 8117459209618201296958) (lf 120958896783500)) (node (lf 105015911276715) (lf 963869284357554228) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 1022421578547707918) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7969822179145682452492) (lf 3277083) (lf 3277083)))) (node (node (node (lf 172037) (lf 3457359) (lf 7305703368091958116372) (lf 172037)) (node (lf 7046832169) (lf 16912728110) (lf 7046832169) (lf 7046832169)) (node (lf 106115624304824) (lf 954868679756578880) (lf 106115624304824) (lf 106115624304824)) (node (lf 909355) (lf 124805710135328) (lf 909355) (lf 909355))) (node (node (lf 9597698182) (lf 3187075) (lf 1044926379994693664) (lf 9597698182)) (node (lf 91880723694654925561987088) (lf 8043591158634331406380) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 138553095569486) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 972874283179769904) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 963869285364187188) (lf 7010591507102250238000) (lf 3825410071)) (node (lf 105015777091735) (lf 1144019866924613678) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 1022395190134030348) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 1022438076188426328) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 999903581552459918) (lf 16912072711) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472891) (lf 1135009372893036598) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827037) (lf 1022407285298987028) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 6789068429939049660430) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204807) (lf 3391835) (lf 828744798566613014) (lf 204807)) (node (lf 3959808043) (lf 102265185206330) (lf 3959808043) (lf 3959808043)) (node (lf 55531042054213) (lf 9371900858127027437632) (lf 55531042054213) (lf 55531042054213)) (node (lf 1663147) (lf 138003473989664) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 102265185689658) (lf 1044936275599491104) (lf 10134659219)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 1135032464650829908) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547861) (lf 1022435875017654328) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738707987) (lf 138550680018998) (lf 8560181059691454447664) (lf 50031738707987)) (node (lf 66524279136309) (lf 16912416814) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909905947) (lf 846753702403866636) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 117656804851798) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 1135024766056054838) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1022439171136667668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 891790796242812942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3539301) (lf 7231952421693516349462) (lf 1253509)) (node (lf 97318390292645) (lf 116558836432972) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 9371981922920320254016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735087) (lf 1022424878559035428) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645083369476) (lf 954857687928700972) (lf 999917870841004064) (lf 10182981059645083369476)) (node (lf 93091568025198314593222676) (lf 1135024765384966188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 9371972930014716657754) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 990895278759051324) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194820747) (lf 105562176602176) (lf 7969876246530466807864) (lf 120407194820747)) (node (lf 864792845495992488) (lf 8486367063997741006900) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9224371956382669815962) (lf 666610816820346894) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 1044912086343483404) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 1144039658738401380) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117023) (lf 8486367067296275890234) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798886) (lf 1022424877619511318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 7305793436785970806798) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 6125057704176870785044) (lf 1138823)) (node (lf 8486322021408760414342) (lf 963864888861179948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575921) (lf 1135026965347778618) (lf 4362575921) (lf 4362575921)) (node (lf 13282128667113555558440) (lf 882790196004290586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 8117459189826991996954) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 1035953269224816740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860392116362) (lf 1144039658134208588) (lf 119860392116362) (lf 119860392116362)) (node (lf 811059) (lf 1022425978204897318) (lf 811059) (lf 811059))) (node (node (lf 118209782161559) (lf 9060679726) (lf 8117459195324550135844) (lf 118209782161559)) (node (lf 34638441930791) (lf 102259682132014) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 137999044861978) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056379) (lf 1022439174357893188) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031895) (lf 126452897726540) (lf 8117459212916736180292) (lf 105014032031895)) (node (lf 9224227824150619963546) (lf 1135026964945125428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1576329145188270158) (lf 1022425976594284558) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3277089) (lf 8191201122429109239820) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3473749) (lf 7231952420594004721684) (lf 1220741)) (node (lf 12416524455) (lf 954862087652933684) (lf 12416524455) (lf 12416524455)) (node (lf 4765294659) (lf 1144019866924712000) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 124806918242336) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3383707) (lf 891809487940616224) (lf 3288473615)) (node (lf 12953460909) (lf 1135007173198659628) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 1144039658134208590) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1044931877553332272) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 1035926877187244037) (lf 8117396151526836600880) (lf 5972893717)) (node (lf 105015642841239) (lf 8053702702) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691760790363645214744) (lf 1022399588180606988) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9408965512754617893054) (lf 1044953867785887832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 158333969637400) (lf 1026937272333533268) (lf 158333969637400) (lf 158333969637400)) (node (lf 12685107373) (lf 1135012671427969078) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 1022418280415428628) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 6789077437138304417806) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335877) (lf 3539291) (lf 999881586956828694) (lf 335877)) (node (lf 11611234443) (lf 102265185566778) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 1135024766727143488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693613) (lf 127558583386144) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 119857371734106) (lf 999902477677985824) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 963864884029259820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632900) (lf 138552693162068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1130524465097834552) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 102263641718842) (lf 8560280138883256778800) (lf 10671579283)) (node (lf 94298575369917379513745432) (lf 1135007173735530548) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 104576584825608357357895706) (lf 1130507969470382092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1035947767908483077) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356211759) (lf 1026920778652483638) (lf 35738356211759) (lf 35738356211759)) (node (lf 134705812644037) (lf 82470016122902) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391797) (lf 6789140487533087719438) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3457383) (lf 7010609507207108591638) (lf 1138699)) (node (lf 95119232770189) (lf 16912728140) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 116553870327884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718439) (lf 1022435873675477028) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 1026915281966759980) (lf 7231871364596804927524) (lf 14295408787)) (node (lf 103915996995733) (lf 1026915281094344748) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 1144034160576233562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 1044959920737026108) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684845205) (lf 981890280809250880) (lf 8117459206319666413624) (lf 12684845205)) (node (lf 864792845361676440) (lf 954862082686812212) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 191321265045580) (lf 78071969611790) (lf 191321265045580) (lf 191321265045580)) (node (lf 3195157) (lf 7969732107153134878732) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 138553901228134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833759) (lf 963872580610654266) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805324288199) (lf 1022435872735952918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 8191345238716696985614) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 6789077440436839301140) (lf 286725)) (node (lf 56628540203047) (lf 16912539768) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298398) (lf 102262635085882) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9076870068535266394278) (lf 1044959918186889238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3260777) (lf 8117540252421261557782) (lf 10403029131)) (node (lf 103915728511117) (lf 963886879093735508) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 1035944469373550668) (lf 7047028807) (lf 7047028807)) (node (lf 1908913) (lf 1044959919126413348) (lf 1908913) (lf 1908913))) (node (node (lf 7822230218758660702340) (lf 138550008184839) (lf 8117360116132747804708) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 1144008871808794668) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 138553766903908) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121032793) (lf 1022435875420307518) (lf 8121032793) (lf 8121032793))) (node (node (lf 12684796045) (lf 1035933476472012864) (lf 8560289150480558047288) (lf 12684796045)) (node (lf 94905178124558541550665770) (lf 98964100202548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 1022408384407977998) (lf 16980353243) (lf 16980353243)) (node (lf 3162391) (lf 8117360102938608271372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3375437) (lf 8560027921910960783380) (lf 1335435)) (node (lf 3288670247) (lf 1144008873956327468) (lf 3288670247) (lf 3288670247)) (node (lf 4362477601) (lf 1035930176930496570) (lf 4362477601) (lf 4362477601)) (node (lf 15638257833) (lf 1022438072027676698) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863553039) (lf 3539315) (lf 999889283538255904) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 16912728184) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 139654889193548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 1044959919260631078) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 819754097288069172) (lf 8117396146029278461990) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 138550947823662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 138001326563388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 990900776317190214) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 16912056327) (lf 8560289168072744091736) (lf 105014031999119)) (node (lf 35738222026797) (lf 1135033562014990388) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967038111) (lf 1044913185855660046) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 8560172032700990390284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3178841) (lf 7010609506107596963860) (lf 319495)) (node (lf 12416589993) (lf 1144013272002838580) (lf 12416589993) (lf 12416589993)) (node (lf 14161600707) (lf 105561169969216) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 124807723647008) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3539327) (lf 846777889042399264) (lf 1543675923)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 8043744303011894837332) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 1022421581366280248) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393367) (lf 138550545801268) (lf 7969849220534656024624) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 117655797940270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 738667311346778124) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 1044959922884509788) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 138552693284948) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 1026920777310126134) (lf 12953559213) (lf 12953559213)) (node (lf 1876195) (lf 1022424877485293588) (lf 1876195) (lf 1876195)) (node (lf 3359023) (lf 6125012664882062114830) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335897) (lf 3342687) (lf 6494001593950499291158) (lf 335897)) (node (lf 33538393350181) (lf 954868684722700352) (lf 33538393350181) (lf 33538393350181)) (node (lf 125358554259588) (lf 1135026965750431808) (lf 125358554259588) (lf 125358554259588)) (node (lf 16980484325) (lf 828752498033885220) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 16912728199) (lf 891820483057057824) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1144008871808450604) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 8486529212276024311894) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 855787289937690684) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111123) (lf 102263507845178) (lf 8117414170323392626744) (lf 14698111123)) (node (lf 101717107974313) (lf 1135009372758818868) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610379350171) (lf 972854491970469900) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 7010438364923710062604) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130211) (lf 1035953265466703877) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216705583) (lf 1144014369366933558) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 792716004433461270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 8117360104038119899150) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 828743699054985236) (lf 548875)) (node (lf 88859811120685952419553286) (lf 139654889250942) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4362592313) (lf 1135023666812846138) (lf 4362592313) (lf 4362592313)) (node (lf 1908841) (lf 747682207182929946) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3391851) (lf 7010510430214329516058) (lf 11476787339)) (node (lf 130303739076749) (lf 138552693473364) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1035945568885194828) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 1022418281623388198) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 102263507337262) (lf 7231952429390097743908) (lf 10256632912558071889926)) (node (lf 9002857885867424759972) (lf 1144013269854748718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1144040757646000230) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643491687329514818043960) (lf 1044959920871243838) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103364428988556) (lf 138551350525959) (lf 8191327249606954909756) (lf 103364428988556)) (node (lf 94905178124557991190806554) (lf 954862085102796852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353237) (lf 1022418280012775438) (lf 16980353237) (lf 16980353237)) (node (lf 3293463) (lf 7010591487311040937996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3359055) (lf 6789194534027151147028) (lf 1597603)) (node (lf 3825541157) (lf 116558836432942) (lf 3825541157) (lf 3825541157)) (node (lf 106115691389105) (lf 1144016568390189114) (lf 106115691389105) (lf 106115691389105)) (node (lf 909411) (lf 90166597550112) (lf 909411) (lf 909411))) (node (node (lf 9961593105863934074886) (lf 3424633) (lf 972868784883023904) (lf 9961593105863934074886)) (node (lf 26941189365801) (lf 138550008201260) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322920488879339945998) (lf 117655797940302) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023635) (lf 882802290632196144) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 954862085975212084) (lf 8117423167627042734118) (lf 1253401)) (node (lf 101717107957927) (lf 1026926274868150318) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 138003205611608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 1044943972181237830) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771350710796430) (lf 117656804573262) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187765) (lf 1144052855897833524) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 81370504495124) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309861) (lf 5534689832924518449166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3293529) (lf 738672804677025814) (lf 1368199)) (node (lf 1400875) (lf 138550680207414) (lf 1400875) (lf 1400875)) (node (lf 46734412128323) (lf 8412670166292385923136) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859787) (lf 124809065988128) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 3342721) (lf 972878680487821344) (lf 1812127763)) (node (lf 12148170915) (lf 864785691690139692) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1135026967092609108) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 891813887933464632) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139161) (lf 1026920779659116598) (lf 8117450194722365145136) (lf 14564139161)) (node (lf 1515577) (lf 1144034160575987758) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 792710506875322380) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 6493893502061884063756) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 9371900852629469298742) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1022435872601735188) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 747675606019473422) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1106053) (lf 3424613) (lf 7969786155846221561878) (lf 1106053)) (node (lf 33538124849165) (lf 105563720450112) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687948871) (lf 1135032463308652608) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 855774095798157348) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 864785695381127212) (lf 990900775847247904) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 1135023665873322028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 1144052858179534934) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1022425979681292348) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008776339) (lf 105562042368064) (lf 8117423177522647384120) (lf 102815008776339)) (node (lf 106115288703145) (lf 7822284277342989189172) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956933029675162) (lf 1022439170599796748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 891789696731185164) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 138553767010404) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117051) (lf 7822284280641524072506) (lf 140200686117051) (lf 140200686117051)) (node (lf 65427989127207) (lf 1022420479572934678) (lf 65427989127207) (lf 65427989127207)) (node (lf 3178809) (lf 8117414147233648443406) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 990873288056242196) (lf 1204357)) (node (lf 127005875298467) (lf 810742501530304556) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738222010417) (lf 9371909862027747311674) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500738633) (lf 1022420479841370138) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3539307) (lf 8117396139432208695322) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1026940572411920474) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 119854821228620) (lf 6107521035) (lf 6107521035)) (node (lf 974899) (lf 882796793074057254) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 116557292929070) (lf 8191201135623248773156) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 138550679355438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 137998239555598) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 1022435875822960708) (lf 2072827) (lf 2072827))) (node (node (lf 990895282450497676) (lf 117656804573260) (lf 8560181067388035842110) (lf 990895282450497676)) (node (lf 105015911211163) (lf 1135024765921837108) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 882783598934523918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 8117396131735627300876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3490127) (lf 8117360107336654782484) (lf 303109)) (node (lf 7046897705) (lf 139648580960302) (lf 7046897705) (lf 7046897705)) (node (lf 106115624304816) (lf 963875879145537600) (lf 106115624304816) (lf 106115624304816)) (node (lf 811083) (lf 96763667415072) (lf 811083) (lf 811083))) (node (node (lf 10604372102) (lf 3219847) (lf 828759092217905184) (lf 10604372102)) (node (lf 11215908654132681310224) (lf 810742498980167724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839151171) (lf 1035953265466703950) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 990888681689284656) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 981883683739484212) (lf 7231952435987167510576) (lf 5972893719)) (node (lf 135802505339063) (lf 116553870311470) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 666609717308719116) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443678910) (lf 1130524467245318232) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 999903581552427150) (lf 16912539726) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665325) (lf 9371783759039157452854) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827033) (lf 747678908648046612) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 8117234003248553295886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335879) (lf 3440987) (lf 855766396733489174) (lf 335879)) (node (lf 3959775243) (lf 954865386187817018) (lf 3959775243) (lf 3959775243)) (node (lf 55531042086981) (lf 8043744292016778559552) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023323630321834) (lf 122052435230752) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403094675) (lf 105563720572992) (lf 855787287454646304) (lf 10403094675)) (node (lf 12282388627) (lf 1135012670756880428) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 9371972926716181774420) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 990893079735795768) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707979) (lf 1144014369970962486) (lf 8117540266714912718896) (lf 50031738707979)) (node (lf 66524816023607) (lf 139646433427502) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 1022420478901846028) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 666609712812425228) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 138552827486294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356244535) (lf 8412697182392592056374) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280612) (lf 1044916484390543380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260721) (lf 990869989521358862) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384581) (lf 3359079) (lf 7305739397988488773654) (lf 1384581)) (node (lf 103915728511147) (lf 117658348077132) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217821735768159698950) (lf 138551350984768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 891802892817186852) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645284720644) (lf 963864887317676076) (lf 999920069864292384) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 981879284820557868) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1135033564565127258) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 999902478013808700) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073901723) (lf 954868683044978752) (lf 8117450199120411656248) (lf 120409073901723)) (node (lf 864792845495992472) (lf 864790092555223092) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 675618016075104270) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 6493992581253686394892) (lf 3260687) (lf 3260687))) (node (node (lf 6641602578041397330052) (lf 126451891093509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309471) (lf 1135012671696404538) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563297027211302) (lf 891795196235792406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 8560172033800502018062) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 6493992585651732906004) (lf 1204359)) (node (lf 1035927981128999046) (lf 981879287370694700) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362575905) (lf 9371927876426256826426) (lf 4362575905) (lf 4362575905)) (node (lf 108807751456828358694338600) (lf 1022424877887946778) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 828752495148040224) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 125354929750116) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 138553900974156) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 972868785621631014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100615985488019) (lf 16912523310) (lf 8191345250811324891172) (lf 100615985488019)) (node (lf 65425170178103) (lf 954865381221548078) (lf 65425170178103) (lf 65425170178103)) (node (lf 118211661586583) (lf 16845135904) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703836) (lf 1044942872669610052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122606218076311) (lf 8926462028) (lf 8117540277710028996676) (lf 122606218076311)) (node (lf 9224218816401005428890) (lf 9371927873127721943092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070935) (lf 972855591482097678) (lf 14967070935) (lf 14967070935)) (node (lf 3293473) (lf 7969849200743446724620) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1351813) (lf 3490133) (lf 7305739396888977145876) (lf 1351813)) (node (lf 15637749927) (lf 981883685417205812) (lf 15637749927) (lf 15637749927)) (node (lf 13356277955) (lf 954868679756595264) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 103360737280032) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 3408255) (lf 972874282441244704) (lf 2214731789)) (node (lf 12953460905) (lf 837764093791649836) (lf 12953460905) (lf 12953460905)) (node (lf 14430150867) (lf 138553900974158) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1044959919931719728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 98964972961844) (lf 8191183127821809025072) (lf 3825475609)) (node (lf 100617327796375) (lf 16912072750) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495457816) (lf 693631315072991244) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8523817025) (lf 1044959922616074328) (lf 8523817025) (lf 8523817025))) (node (node (lf 158333969637392) (lf 1035944469373550597) (lf 158333969637392) (lf 158333969637392)) (node (lf 16980091067) (lf 9371810780636921724982) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 846758100450377748) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 7010438366023221690382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598021) (lf 3244381) (lf 1044917583901622294) (lf 598021)) (node (lf 12550758563) (lf 138550948642874) (lf 12550758563) (lf 12550758563)) (node (lf 125908377182403) (lf 9371909865326282195008) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315497005) (lf 747687704741068836) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 125354929872996) (lf 891817184522125344) (lf 12013723795)) (node (lf 1482805) (lf 94566053675052) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1144030862041350228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 999900278990553144) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579275) (lf 954865384644313146) (lf 7010609525898806263864) (lf 10671579275)) (node (lf 94300641405253634983526424) (lf 9371765743541136310324) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584816600607743361050) (lf 882782499422896140) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 138553095569413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956087) (lf 1135032462637563958) (lf 69823350956087) (lf 69823350956087)) (node (lf 134705812644005) (lf 124804636344342) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 8117306060842591354894) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3539303) (lf 7969849206241004863510) (lf 1006739467)) (node (lf 103915460059277) (lf 139648580960332) (lf 103915460059277) (lf 103915460059277)) (node (lf 126458200121478) (lf 8053702732) (lf 126458200121478) (lf 126458200121478)) (node (lf 1958121) (lf 990882084619517988) (lf 1958121) (lf 1958121))) (node (node (lf 12147957909) (lf 1035922479140667397) (lf 8117315080136474017828) (lf 12147957909)) (node (lf 99517816152213) (lf 1135032461966475308) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1144052858447970394) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050110474928310) (lf 882809987213590590) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14832328853) (lf 981890280943468608) (lf 8117540271112959230008) (lf 14832328853)) (node (lf 1531963) (lf 963869282075770932) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 124804099473422) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 8191093036038052151308) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113757855876) (lf 138553901244518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 864796144299327646) (lf 102262635069498) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805324288167) (lf 990874388038123542) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 675621310113693716) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 7969669061156398088212) (lf 155655)) (node (lf 88858040197222780681601030) (lf 139646903238776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 138550947987514) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 84669039378458) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3309929) (lf 8191345243114743496726) (lf 11476770955)) (node (lf 130304812916909) (lf 981901277603250260) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286981) (lf 116556286296140) (lf 5973286981) (lf 5973286981)) (node (lf 130857723297968) (lf 792724800526483494) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1237015) (lf 1144008872278605868) (lf 8191147092427720228900) (lf 1237015)) (node (lf 134702591025301) (lf 1144052855360962604) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 1144039658134372452) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032761) (lf 1130524465500487742) (lf 8121032761) (lf 8121032761))) (node (node (lf 14832279693) (lf 105562176946240) (lf 8191210156016643063868) (lf 14832279693)) (node (lf 94905178124558541550665754) (lf 138550545334324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 792711606386950158) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 8191147079233580695564) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3440973) (lf 7305658332095684329492) (lf 1597579)) (node (lf 3825541159) (lf 100066161770542) (lf 3825541159) (lf 3825541159)) (node (lf 96716463925156082222497824) (lf 1135033562417643578) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241449) (lf 1022439171539320858) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863536651) (lf 3252619) (lf 1044925280483049504) (lf 43433863536651)) (node (lf 91277957943850287122169870) (lf 139654889455742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 981901273039798350) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 828759095103651888) (lf 2007219) (lf 2007219))) (node (node (lf 7896026202252887867526) (lf 864790093427638324) (lf 8560118003799113007142) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 1144016568389681198) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 138001863434308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 1022438074980466758) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 16912539724) (lf 8560289170271767347292) (lf 122606218043535)) (node (lf 33539064504365) (lf 9371981916323250487348) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587295) (lf 1044959917650018318) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 8117459182130410602508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3211609) (lf 8117414150532183326740) (lf 581639)) (node (lf 15637815465) (lf 837769596852715574) (lf 15637815465) (lf 15637815465)) (node (lf 14161633475) (lf 138551350640704) (lf 14161633475) (lf 14161633475)) (node (lf 1958115) (lf 108858295500832) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3178881) (lf 855785088431357984) (lf 1812111379)) (node (lf 3959873587) (lf 1135009372221947948) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1135024768069320788) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 882806688678707256) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 8117423173124600873008) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 138552827101230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 1022407284762116108) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 1044959923018727518) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 1144030862041055239) (lf 2885984291) (lf 2885984291)) (node (lf 16980123837) (lf 138550679552054) (lf 16980123837) (lf 16980123837)) (node (lf 1892579) (lf 891794096724164628) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 6493947546356924235790) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3514795) (lf 7305658333195195957270) (lf 598041)) (node (lf 26941055082509) (lf 963875883977457728) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 9371927879724791709760) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1022418281489170468) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 94566925844524) (lf 972885277557686304) (lf 1220629)) (node (lf 33538661720085) (lf 7896161321232462676012) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 1135033564296691798) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 882808887701962812) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627467) (lf 138550948438074) (lf 8191201146618365050936) (lf 12550627467)) (node (lf 101717107974297) (lf 9371783757939645825076) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066907) (lf 1022435872064864268) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7969669056758351577100) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 1035953267547095140) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672815) (lf 1144052856032051254) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229092) (lf 828744801452490774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 6936804512115580141582) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 846758097832902676) (lf 286739)) (node (lf 88859811120685952352403462) (lf 139654889193479) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356162593) (lf 9371900854828492554298) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 792718203456716826) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3441003) (lf 7010555466210603302938) (lf 13624270987)) (node (lf 130304812884109) (lf 1026938373388664918) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 117655797940300) (lf 5302231115) (lf 5302231115)) (node (lf 1007735) (lf 846767996055027750) (lf 1007735) (lf 1007735))) (node (node (lf 10256777027746147745798) (lf 102263641554990) (lf 8117396144929766834212) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 837769590141796398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1144052859253276774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 891820485003231300) (lf 1040507) (lf 1040507))) (node (node (lf 120956615032972) (lf 138551351107648) (lf 8560262131081817030716) (lf 120956615032972)) (node (lf 105016045559979) (lf 1135023666410192948) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 846754801915494414) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7231952416195958210572) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 6936768486617095995412) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 125354929586222) (lf 7046766629) (lf 7046766629)) (node (lf 106115557171377) (lf 1144052856300486714) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007727) (lf 124805575901216) (lf 1007727) (lf 1007727))) (node (node (lf 86871016292486) (lf 3449251) (lf 990883183660941344) (lf 86871016292486)) (node (lf 35737416622125) (lf 1144008871808188460) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 138552827101262) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 1022424879364341808) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 954862082686615559) (lf 8191345251910836518950) (lf 1677910037)) (node (lf 101717107957911) (lf 105561169854510) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 138004279394403) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310257855) (lf 1044959921408114758) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 999886538786652302) (lf 119855827861582) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187757) (lf 7084387493895012302902) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144036915530088606) (lf 124804502126612) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326245) (lf 666610812324053006) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1630343) (lf 3342681) (lf 747680004065984534) (lf 1630343)) (node (lf 3154485291) (lf 1144014371514466358) (lf 3154485291) (lf 3154485291)) (node (lf 55531042021443) (lf 954868682172563520) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859755) (lf 120952923586592) (lf 1859755) (lf 1859755))) (node (node (lf 5570224147) (lf 126452897726469) (lf 990893079265738784) (lf 5570224147)) (node (lf 12148170899) (lf 7822284272944942678060) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 9371927890719907987540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 1022425979412856888) (lf 16980549845) (lf 16980549845))) (node (node (lf 972878684850667668) (lf 100064618807350) (lf 8560172052492199690288) (lf 972878684850667668)) (node (lf 35737953558581) (lf 1035953265466703918) (lf 35737953558581) (lf 35737953558581)) (node (lf 52233044189211) (lf 1022413881831981068) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326211) (lf 6789041407241773760524) (lf 3326211) (lf 3326211))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 8412679167994082541622) (lf 16980091053) (lf 16980091053)) (node (lf 59930430971941) (lf 990873288526495764) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178801) (lf 792711602964267022) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3457381) (lf 6936804516513626652694) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 138551351296064) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 9371972915721065496640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 1022421580024102948) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981044251920580612) (lf 864785695515344940) (lf 1044943972181000224) (lf 10182981044251920580612)) (node (lf 93091568007182266614972436) (lf 9371900847131911159852) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704738771093) (lf 1026940569861783642) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 972880880249536572) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820755) (lf 105562176585792) (lf 8191210153817619808312) (lf 120407194820755)) (node (lf 106115288703129) (lf 8043645206227906461748) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029609626) (lf 1044912086344032268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 972854491231813644) (lf 3162383) (lf 3162383))) (node (node (lf 125905692598437) (lf 138553767026788) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691372703) (lf 8043645209526441345082) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273252903) (lf 855766399216762902) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 7969849201842958352398) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 999880487445200916) (lf 1335429)) (node (lf 819747502366670982) (lf 864785697058848812) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738222010401) (lf 8412697184591615311930) (lf 35738222010401) (lf 35738222010401)) (node (lf 66527500738601) (lf 855768598240018458) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3285391) (lf 8560117997202043240474) (lf 1155085)) (node (lf 8707709976289488486540) (lf 138553096126554) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 138553095569484) (lf 14698504387) (lf 14698504387)) (node (lf 1007699) (lf 1022424878693253158) (lf 1007699) (lf 1007699))) (node (node (lf 100615985504407) (lf 125353251864622) (lf 7231979450987862016036) (lf 100615985504407)) (node (lf 1499191) (lf 1144014369366392878) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 137998642208788) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 1022438074846249028) (lf 2089211) (lf 2089211))) (node (node (lf 120958896734348) (lf 125353386082380) (lf 8117540274411494113342) (lf 120958896734348)) (node (lf 9224227824150620029098) (lf 9371909858729212428340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 1022424877082640398) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 8191183108030599725068) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3375445) (lf 8560081965106489327636) (lf 565253)) (node (lf 11342766245) (lf 864790095105359924) (lf 11342766245) (lf 11342766245)) (node (lf 106115624272048) (lf 1026926274868248640) (lf 106115624272048) (lf 106115624272048)) (node (lf 811051) (lf 124806381305888) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 3416479) (lf 846773490995822624) (lf 1140973581)) (node (lf 11215908654132547092496) (lf 1135006073687015468) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5839151123) (lf 125352379449422) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 1022438073504071728) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 981883683873701940) (lf 7305739412282139934768) (lf 2214797333)) (node (lf 101717107859607) (lf 117653516156974) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1022398488668962828) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443547838) (lf 999917871176597592) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1297071879269580816) (lf 963886877550231636) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12685107381) (lf 8412580088802280210486) (lf 12685107381) (lf 12685107381)) (node (lf 1810649) (lf 792714904921833492) (lf 1810649) (lf 1810649)) (node (lf 3260711) (lf 675618011578810382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 139269) (lf 3473755) (lf 972859988789952534) (lf 139269)) (node (lf 11611234467) (lf 1026922980225876026) (lf 11611234467) (lf 11611234467)) (node (lf 97926090784102505085681668) (lf 8412679173491640680512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 124809468690464) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 10604306510) (lf 972880879511109664) (lf 12013707411)) (node (lf 12550824099) (lf 9371810775139363586092) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1135033564162474068) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 1022438074040942648) (lf 16443416757) (lf 16443416757))) (node (node (lf 1270046982567772170) (lf 864793392096739386) (lf 8191327243009885143088) (lf 1270046982567772170)) (node (lf 66524279136281) (lf 139654889193518) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 855760901658624012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 138552827502678) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 1135026965079343158) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 999877188910317582) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384601) (lf 3408231) (lf 7969822184643240591382) (lf 1384601)) (node (lf 97318390292621) (lf 119857371365452) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661100425350) (lf 1144019866925072448) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958119) (lf 1022425978070679588) (lf 1958119) (lf 1958119))) (node (node (lf 10268876947) (lf 981879285692973100) (lf 1044956066809085984) (lf 10268876947)) (node (lf 101716973740181) (lf 1135026964408254508) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 9371981937213971415130) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 1022439173821022268) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539877081226) (lf 954868683179196480) (lf 8191237175415384080440) (lf 8043618172539877081226)) (node (lf 833265998702641304) (lf 1135012671293751348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 1022399588314824718) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326223) (lf 7231862344203410636812) (lf 3326223) (lf 3326223))) (node (node (lf 8412490009117514285188) (lf 126452897874022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 9371810782835944980538) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777095) (lf 1022425977131155478) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326265) (lf 8117459183229922230286) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 6789140490831622602772) (lf 1335431)) (node (lf 1035927981061849222) (lf 1026915283644481580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35737953509409) (lf 1026922977675739194) (lf 35737953509409) (lf 35737953509409)) (node (lf 13282196222757367775272) (lf 891797395259047962) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11610988683) (lf 3424627) (lf 846766893925957664) (lf 11610988683)) (node (lf 26941189316623) (lf 138553767215204) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 1144040757645852748) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 16912539694) (lf 6789194543922755797030) (lf 118209782145171)) (node (lf 31339772698647) (lf 981886979388424238) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 137999715950628) (lf 135804653068487) (lf 135804653068487)) (node (lf 1139548161054703804) (lf 1044959921273897028) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014032031887) (lf 9060679756) (lf 8560280149878373056580) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 1026919679140855860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 1022435872199081998) (lf 17114587355) (lf 17114587355)) (node (lf 3326241) (lf 8191210129628363997196) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3539285) (lf 7969822183543728963604) (lf 1613957)) (node (lf 11879653541) (lf 1026919681690992692) (lf 11879653541) (lf 11879653541)) (node (lf 13624713411) (lf 963875879145553984) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 124807186710560) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 3441023) (lf 990888681219162144) (lf 3288473613)) (node (lf 105564995944616) (lf 7822257251347178405932) (lf 105564995944616) (lf 105564995944616)) (node (lf 14698586323) (lf 16912416846) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 846777891659677752) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 98965107179572) (lf 8560118009296671146032) (lf 5972959257)) (node (lf 105015642742935) (lf 981901273039798318) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495359512) (lf 1022401787203895308) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 25770836032) (lf 999920070199853148) (lf 25770836032) (lf 25770836032))) (node (node (lf 1297071879269580816) (lf 1035944471588290644) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115557138605) (lf 954863182198439990) (lf 106115557138605) (lf 106115557138605)) (node (lf 843875) (lf 1022420479438716948) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 7305586271203111387150) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204817) (lf 3342685) (lf 6789140491931134230550) (lf 204817)) (node (lf 12550758539) (lf 1144016570537721914) (lf 12550758539) (lf 12550758539)) (node (lf 116561454579844) (lf 8412697187890150195264) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941733) (lf 1022408385884373028) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 10604306552) (lf 972881979022753824) (lf 14161207443)) (node (lf 29140480991253) (lf 1144008871808434220) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 1144052858045317204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 1022439173552586808) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550660251) (lf 963872583899070522) (lf 7231970454783723536440) (lf 12550660251)) (node (lf 94300641436780481776779288) (lf 7084387492795500675124) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 104576584825607806998102042) (lf 1022424876948422668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 675616912067182604) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 138553095921754) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956079) (lf 9371972910223507357750) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474179749) (lf 738672808904917014) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 6789149494732342476814) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1812045835) (lf 3178857) (lf 8117423158830949711894) (lf 1812045835)) (node (lf 103915728511141) (lf 125354929586254) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 16912072780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958065) (lf 1022438072698765348) (lf 1958065) (lf 1958065))) (node (node (lf 14295441557) (lf 94566926450732) (lf 6789194542823244169252) (lf 14295441557)) (node (lf 103916265447589) (lf 9371972904725949218860) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1035953266674679908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147497) (lf 1022424880303865918) (lf 8121147497) (lf 8121147497))) (node (node (lf 12684845197) (lf 1026926277083037760) (lf 8191327247407931654200) (lf 12684845197)) (node (lf 34638710399003) (lf 98964100186164) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 738668410858405902) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 6789149493632830849036) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 1144040758115811430) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689398) (lf 138550947971130) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 128108608413863) (lf 1022438071759241238) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 6051207677487115059220) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p33066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d63878671095a1cb48d788348887110c23c52ff8e221c4c60d52fd9506165c54952fb8cb6076c13752f98e221c3c67e52f7809e149a97ac5bd0b7e3402979c423217d4bc6210842521a147162d291c4a1d343a42e890a2a5df12f427e52ed809601341a552eb9f9e10847e852e98b7e19bc37682050be54b9e15d829a8ff304e490047578eae1fe2972c2bb04b20a52971c7df0f8322643e051bb84a646ea970c2750ca94b7e15582a4a5bb19dc34352db87ee4af22acc4b30b261562419c8991065159601d8039002a004c0cb818d0aca05da968c1db25a14b360ed92cca5b30b1417552d78e26094c1f08384a593499c96452bf807200f495f52d58b1213fa969c2cb076e0c4a968c65b0b7a1b241d482c3069e1754967c2eb10df21bc44c87dea4c709441d29262a59b1b242de865b055e093c1d485d504de4b2e43688af0f7d4b26161834f0645485612982c5242a0e12963c7cb0ffd4b162c484f8a39b473434e47c591761f12961c2231d494b0617282e7084d4afe12c83bb05314af633c8734a5770fbc21b52b98cee18122d6c5ad249121e643c88af10614ade44c886e81570104055475d914e1d740354a2b94560f9452852b5828a01e2959c8450f0b22cc3c2489d916e227434e52b183724a5694a8788a55f03040e052ad806e135c95780ef23b3211c3bdc8b50ef5212642488a725591d9e3b391d9056d4abe2438540a55b1e640e052ab8a1a129c4d652a9818a043a953c147024547ce8f98766a54b4a941f283d916614a965ab83d718f14a8e1f38b24a5430f845ab528397664a0c5f3529f8dca1bb45f347e7915e1f9a94ec6c9113f22bc44f869c8fb722dc3ed529b914e212294cc7950edf22cc3b7529790924a564538798a527330c2c88cec995f4a446578ce2a523164c2cb8cb2a51f01ac3ae88a7251b1e640dc528b87c22f9a90cc6eb0a1e48642f852898aee3292943c8b50ecd4a161f1928387ca2c52940c3d3086d49fe1f08b50a4fb0adc93dc7d70382218c3ce527980d6077c3d3875a93e715043afc06b0ebe212a3d4c8a70f5127c64f889f300f149de0a68078995f16546575275857a01e2939c7150b1a46c2280c4c5088a11da27cc4f90d4a1402938c15f236f0eec8db48039006202c42d526f8e2e1bc433d8734a4171c549054841915e2102936c867106949ae3308ba8a4d3202c40152678fd221ee44c887aa367169c8d952158c7a48543ff52118e260f8c9085265855e0a9a931c71307aa4842416c8bb105917d62df85f4a4c3193435b8570a4bf11b42f85223877a1c6c911525d8cc21c7a92dc24506f548ae38d91ab073a46b416b82d924551e464598790a4b306e424192578f3649563af806aa3571c6c329825d04be46aa929c7990fe3229c3f85251876248e2927c5490b711fd643187f4a49b12cc28847578eae1ef2925c2bb0869491e2c583bd248d2246448863ca49319e439952478e36198439152458afe1c84352856aa4531c6c35d82d705b248a42b952438e3615b435d839ea473057c91c52418d4e1aec27d48519176214291fc6cf0b1a1c8291ec6790e7147fe03591ff06c148ee06d812aa4271c6c1689212a4731c6c16883f5073114b626084c3005d149e29686ad0a4d48de3798732a46b08f411b85e6a467171c2e58218a4630dac219488b8eae222c31e488d8c7a0a9444688b70f8d216611c82be8ea71d4c42c522f8a9201e2916c8b710a548ae24c9229892e00ba3a8c75110a5489e049844701c600ba912c5c90b9600ba414c8991051488e2c58722a44305b40b8802ea43f12c42bb85568f9b1bec09083468eab1d543e64415882a0c8a90ec8af10f1486e12982a486eb0dd431e45f588da17d290cc87b1132210a903c72d240e0a9290bc63d10ae485644c8890a4270fd41cb5211858e0e12907c253058e0e32906c4c50df616a4090852ea417161c367871ca413214445d88248f9722643e552078f962264460520581a6041210bc04d042d480e204835aa4030d7c03591ff8fe61d7e44b875ea3fb10f423c45f9809a17e410c51fb807e02240504315807a08dc0e581f886170c2c3538314a3f3013411c8216a3ef04dc06380ed037647d63bd91f3916a1e5a8f8c4c50ad9036605e81b681af036406b86bca3df0b2c1cb51ed82461bec09250d385920d1a861d0d3216a08d486150d3846208cc86951eb8076052403c46018b8e180432a51e9839607dc0fa86d5061d479e0e581f6a1df090c31450e5a1ca43bc24090eaa1cb121424490e4a3cb110c23b51e3872a074413051e18e36096432a51df829a4776026823b00f1476e2b48654a3b322d43e8451b8a3e146c35e51d7809e01e23d3c8b50f4d475611b804d0396086a8e9c04d0472087240cc8b3103147462d385b8a39f1c5433286cd0e3d473644f88af0ff9471e1f591c682e720ac31e8753112505be0b78173005d472e45d87f8a393045c0da47518ea222f28d4d1a90ae5471e38d8259075e0e6a8dcc5bd0d92196c8dc51c5824214a28e1c2cb0625470642884b108aa1d5c41b84da8bcb17142f251bf8df61af28dec8bd0ff722dc3fd51bb858a0e128dcc1db0bad46de12c839aa36b18f445e8375916e22321b9c37500ee0dca8d9c71707e61ce245cc8bb117146c63678724a35f1d4c46151ad8ae21aec1ce51ab8ae246a626584cd005d) (ReplayFast.packedGroup 6 0xe6a92bd257036d4e3e2e18744a71b0b1c1c3538b828e04a29c4c7e10d394e1e11d821ca70b192c1cb53838dae040c27d538189f613e43698460a6ff12f427d537d85960c3a99ac3bb26694d0e2579342a6f71dec3ac537983e64dde33385eaa6eb0944162838aa6e70e941288388a6e309641cb536f85961af29b6c35905d94dae12c91eea6d309749b3c25f0a594d960f38292a6c70eb48f753618882117a9afc6f10cf61cca9aec151073d4d6e365889ea6b34adc2e9535788ce143a9aac16b07394d4e0b5922aa6a3073c0fa534f82d60ec4915534d887a11da9a5c45509b61284414883aa6931b04259853326714d1e25e84f6a68b08f410b41d383a6085a8f6c0db23d94d0e299850ea6831994366871ca67f1b042e9533d90ea22a299dc75311254ce622a921ea66f0514091533584b20e72999c3b707394cc634f86ad265f162427d532d8a1e210442a531984521d722c3c58726314cae30792038cb2480a8c2c7090e0a46128d2d1a522fd487e2bb921f11094ca60f9830ca64f22f49168884a64b0ec41cb53238f0a1d3a990c08b01614c7e2b5931d8c861c7298dc3c70e454c6636783c70e414c5e2e984db107a21c28d2c70723494b9e3248732a5cb08fc0fe52db8cca1b34954c58b0e39497e25892458926155a90fc4db243320e442a520f81b6048a3ebc75b0fae0ada903c59d098a15aa901c4550ba54806129838ca3d320c4420850ea393093c44851c586ea21da8ddc5b10e6546b609e9200a3531d143a7488589222212466c70f240d02be02480ae919716fc90c48bb8e3246a245bc03d23d122d6375925e91671c6492248af8462480a456c71b2359229e37d91c4914b1c5c96d48a38e2646ea450c043255116b638b85ac9137198c97348998cc64b922acc70f0ab1225e1f0920e910b1c4490f488387de47221c4c7130711174e2de85d281db00cc07645f18b7e17c20efc03503bd078601a81e083bb00d40ee4459806e116222bc03708ad116e01b845a813700c404d409d80620272088c0430221043e021810e8227010c089410d80860432078c03301e102a602080a8815b01040564209808a0822105c0450415081e0228206841f011410740f5806603d2106c045041903ce01980f281df00cc0774471808e11c2239c04708e511be023846e88eb011c23a45f38b7e17ca435c8b710d51e8e45d87a28ec322ec3b04875917621d23f1c8bb0fc51d2e44b874a9027225c40947b7912e1eda3d5c8970f551dae44b876a90cf225c44247d5912e1f523bac8970ee9207e44b881e8e93229c3a4481d914e220a408c8a710211ed645387b48f13229c3c4477d914e1df2405c8a710391fae40587ea8fc3202c3f047c390161f0a41ec867107920ae433882a9123226444841c9915e0722436c8af11591f7645787dc907322bc41c4865915e21b2403c80710c9217e403885e902f201c40b4889900e2222427c807109d221e40388cc9047201c411486390c6221a3ebc8630fad1ee643187b88f5b218c3d6489590c6232a3a3c8b50e8d203e45a880e900b22d4402474591661d123d8c8b30f611a76452869c9127228c34e488f91421a723d1c89b0d3918f644a863c8f43224c31e4763911e18f20e4c7a303911d863d081c880d71d8c035475b8ec201aa3acc75b00d51d3e3ac806a80231d3c008474b8e9600423a6c74d00211d263a480108e8f1d1c008531588aa196436384a5012e0a640eb85d6a62723143964853917a22dc429855e870b1c4c1c2438d8e260e321c3c713070d0e2e389838a8e5b1c3c396455b8e22156a2afc7110abd155e38885568abb1c442ae45d58b7a17522ebc5bd0bad110e0278442a54f012c95352bd8e2e4af295cc5c7257114060278500a36f1c6c8db52718e3649c291ec7172479497638a925ca4931c5c92452378e2e48da8f6c04b23d917e611c85f8a62308dc10b51b18e2a46c291fc715247d48d62e29234a40b00ec90251fd809e47f291dc04b247547c638c91f0a3df1c6c8f751e5809e47928f3c23723cd478e04891e28433013410c421b809a086a10fc04d043d11fe027847e88f3013c23c4477809e11da23ec04f08f91cde38b87368e6b1c5c39a47398e2e1ce2399c7170e651cee38b873a843b013410e41f7807a07da2b7c7190add15b638c856c873f1c6c1cf45738e3215ca2b5c7190ad515c638c85708e431c5439041d58b960752224c5c9089102ce02480b28c17171c305412580960492093c04b024d04ae025812a8253012c09440b5809202d2058c0490161028601c80a0820b00ec08241238096048a2f3c5c50bcd18262e386088c0f171c30346058b8e1812301c5c70c0507d601e81f483fb00f40fe41f9807a07e20fdc03d03f5118601f846088bf00fc22f4463807e118a232c03f08c90e5e38d839687331c6c1cc439b8e360e6a1cec71b073917a62e285e88bd717142f547258e2a1c92391c7150e451c7e38a871e8e3b1c5438e52618e324982919c04d24654c3e1d084388e8b1d1400840af815e4c36046808f0ca94c2e03580ed0ef61d6a23dc47b0b92111435e53098c9e097c12e86bd0993131c264802ea60f193c98352ad82764ab2983c64d012a4892982c34503520d2285bd305218a108485b53058846109489853038056008c24d5301888e126c01184cea35f065c0c880850141)) (q (ReplayFast.packedGroup 6 0x5132944d28919f9551e285810eaa8b02240505543818e0b94076529783724a5c29d55418bba0c52a9fc045090a17bc3ad87b9041554f609880cd25620432a9dc0c7027613548ecc0ef23b214eaa9cc0db254d54de11181c503c154d612482410bcd50ae09780c5285554ce0609256a6774cec2ae408d811a02caa98c1b923ea03baa97c037090e4952279c4f308bd54b604080a8aa5706ac05755298cd21a8ca93c3cf0e3d54962858e0490d721ac43b552381164892a90d3e51df55476327951caa3f012c0269414aa1b54347338ec105ce36eaa8ec29928260a5aa8dcdaf02763932a8cc12f2a17031408652c3aa164b0c7425517827e04dc6e655158efe03baa89c03d00720a62a88c0bd2a1f01fc04d54138b8a172ca09550daa1a36fc1708db2aa1b0b8c1728e6aa7e70dcc9f98378aa1708bc1148e5ea86f1deca1b5509810602caa83c78b021d4ab606392acaa0b22443ff838aaa07135c6e955019b82135c77f4c83990e32143078c82a567043c959853a96d32db45b8845516d153fe05e807f013647cc0dc5467a8ce1e52a7ec5c50b8e53ee1248628a9bb17142e594dca9f3472c3ec54f78ba23912a7ac131021d53ce409878a8faf03043eb54f1808e010c6fb54ef8d561adca76c5c70b9211e429554eba9d61c143838ed2a9d73b8c3848f3ca9d317142e5824303f14c5e32c8455262d539e72284d71c995396431875aa5931bb41ed92e9040a4b22a71c2b904921a1aa70c31f1bb9537e7428dd705ca3b8a1c3c8bd0ff60e1aa6ec24103f1536e71d8e2f05ca36baa6cd4d91c76108471b54d98846109475454d79e563ce42858e00a9ab08e410c54d38d461c72a68c6cd0e4905960b48165005d4e7636a939c8ebf1d7c29d54cf903e212aa66c6670bc9532e0a38517024d53260a385170a95531e21e8462a98b147429186bca98708ec10d520582864812a60c1cb03e94d1616b825d072d450e30593450c0544562f582430bc93e6e7cd911504ce450aa5fc6830cfe1952914c6bb245122ee329825d04be22eaa5ec4b30abd527622a949ca97719849dcc3b9277152e60ed9388916b16fc45a54b78d7615842b391ab073d52d616186ef0f4552ce0a28128a45315cc24c9228a9631314292522b8ace48aaa57c17507314f1e38d93c6a837095c12d941aa95b16748f85487a90e1752a55c23f057d52a605f82b301364a1c3e840d7859e035c18952d986b24b62a53c2d1072d0e0e31b8383113948de33c9236a94b1c1426d54a391161ef2a50c891111d4e26a0682c32711527e95b8856a93b174ca4dc4a1293320ac43854978b3e1ccaa4ac24303f9524e16187a2a92320cc254548f820e0c92a46c2c90d79522e1288384a6cf1aeca3a936707395226357830ca90f21ac4555485859e03e4187539d8cce4e72a41c12507f6049aa40c2a3040d51fe17281dca8fb049ca3dc0df01ba1af2a3cc46f10461ddaa3bc1470a2e0492a3ac2d704ba0e72a39c35b28e31fd43c0546f804a00b423080a10da651b60f4946b8cce179aa34c14504760cdc1bb54678f0a04322ecc5d908c1509ea138758a8cb1a0433e8654a8c710740e0484980d2019403088490a7551861818104a8bf1b542f5545d90461e3a5dac3df07ae0f6c5da5443a8861e92a2dc10d001e081aa2cc69f0d5a13eaa2bc8170f0551563d381dea8a712143ae54518dea1cdaa27c36d08615136334944b8da21c92a24c13b018a142c088477d825e0314077877d0155511e0108078a88b21ec44754438f6208223bec77d0ee5510621e845f0a864d32a1fc5df08c550f606280eea877073c0fc54398bba07e2a1bc0ed0012026aa1ac317041550ce19c832f0d7950c60ef876d8f5a1db2a17c0c701dd50b62908476a8572284a14c787284f1dec07754258416508e3d887a4a8431eb43c0541f8f62082aa0ec31f038a082aa0cc07d28311dc69438770a7c303b49f0810ea8370b3c017541981561dc4943809ca82f020c05854158d721aac1a45413847e07e2a08c6d702060c3c189940f848207daa06c2c3069e0baaa05c03f00f150262ef8464a8071c6c38a9403280f2ddc56a83a717e9500e38d8715280650165b283a5156d500e38d871528030ea41d18ac6a7ff020c05053fd896612bc66653fba39a228a9fcc0cd02194fde0a4830106f54fd604080aaa7e7052418953f19e463a7c2f78f3ca7df135407753ed8f5a1d6a310c75b10c618829f5c253054d4fa60e281dca7cf0a040fb53e59bae0b9c74251bf8e360b448df53e381da4f863bd8786a7bf19cc39653dd8c8a0e729edc22f24a94f6632c93b0a7af1dac3bf53d5858a0e8c1c353d3888a133a9e8c49109494f3e06d8124a79b0b0c19253cb84b20eec1cb53c98dea0fdc39a53c785a21af2466c67311994f1616883e9072d4f0e0ed86c90ba94f06161889ea77f18ec1c653bd876210ca34ac6950e594eee1f48363075a10ca9b8c3af26e14ee6368871ea76f1b7c44f53b58da20f0c38f53b383b60baa9d8c4550bad4ebe0f98312a75b0edc9ca53ab8ea2156a994c6d526514ea62028432a74f4c241ce538587da0ec439b87390d5e4e129d2c083005d4e8e2998510a74314cc26d539f8286048a9cec1f30bcd4e6e3769399840a4ba4933d26706454e5e2df86ed113d4e561658398a39319d48e453938dae040c27e539184be) (ReplayFast.packedGroup 6 0x4ffc0c756779daa4732b28d6512c2159d6375889eac3f0544b0f567390ca1d8ab38c5bf0dbe58ca12bc2cd04ad59be33d86f10c0959b606a8104aca31c4c42a885b113e49a431b838cac8f199c0f48292ac2315dcb235175813e064a81dd651207645d290bc5770922485a12bc2572c2159ae01e8039052159a60bb80d5032d599e22f945ea7471b849d15665805605dab31ca5d074a288a9d7c6d5275d4cee3888e112675590e2bb9642a7831b8c9e05661ab0617a2b2fc1452ad5597637b92b8ac9316fcb24565b80ee0afa90bd2172c8d59662998cecacaf19744485655848a0afaacfc0db2b3d594e21f849aaca345d426a84d922e540ee81d84d3207d4dae1da936aac9f124c2af5631ac622ea41a78be2ac630d54b1848bb917648a41ce564d954629341028a32ac9716fc3769649840a14f2b21c6c708aa590cb23c4b12c8d4c5695b88292629591e248855cac8b1e8c4345643a93e175ab20c24506f158fe0f5802eac7b117cb16563b887e117a67dccfb17560d3c5f2563997ce0f6c5ab563782960412921c14702493b6676c8ed50f4545d68be904109ae45d267dc35906aa2d72223c447099d33ae92186530add330667d8cc10b2233aab1aca4d07b628cab19c71109622272b18c35916b558be1bc8310ac5b17ac88a81f4ac570b441fa839eac53094c1639627840a589619182a50f961fa2a44c69f29114d9612b9364ac47034c09245018a0247942b856218b4258762c0961cac3f041c0d7561dac2e0594b0dc56d0ade1334b0cc499005d585e26584970ad558569f9830cac2700b422295baac23079c0ea560f8b8e26fc912560d82be582e1659334ac1303e40c856078cc6096414955058e265412b02c3a303b6522ca7c92d8ac070ea4157824f25f5580610292672bff183c97455fd8b024d4aafdc2d1073957e639187210c7e1a7c39a48b38afe167c39186431165522e16283a7291557363a5879302b1175636487ff0ffa4adc3ee85d50e0e0baaaacc1372ab14e9e38d93a6a88f00fca23557d826e5732ab1c4bd270154fe114953eaa630524ab15449826e54c2984c71b261111ee027847aa83302dca0c5339819a55f2915c4832891115e05e84568c7304c40dc43838c720e0a2b0c5612455487e258921ea34b1b1c99c5185a30a46928fbc03323ed22de11b88b6abe30b1caf855bb8cf656eaaf7c6612bdd565e2459596ab9f04e4ae755438272550aaa8c4892aa1551e09a9546abef04c4a7f54e38cc6538aafac13701dd51fe116947e8393170c0e447618b861d82aeec1472bb95636121958caba3090cae85439848650e2ab2c2412ac90cd60a18334abe70924ac55589847a56229f4c22327d15476320951ca8c30524a3048b58cda22d29f3c23f27cd228609788a08b5b1bcc2d648978e26225a452c6f511494de636a9378a623072c98851e7807a479aaf8c25107c60e12addc6f122850fde1fb94a6859f0b3cadd52d98d8a4b628ecc13b23b157be1e78722abdb1bd492455ebab06180a2adc5950ab557a6401838aabcf1d4439655e5878e4972af1c6f90c1549de1229276abc3118401380a0abbf08fc0fa55dd8a32049a29ec89d0fca0c8a29cc53900ce14f2adbc3a32b6d576e433884aabb313a427a86bcabaf066499054cfa99e14ea304c6f70c1157560d380b4aba707140ef530da61a02ca0d0c1a1264157462ef81f8a88f511c22f53ef818e04ec9f755978282565aae7c2e501e947ce8f981c0a833127ca0c55cd89b254c2ae5c4250381572621181c0ab8f18fc3258292ab8b1eb43ce55c380421182ae0c24700f156fe04980910ca956f6369959c8bef17dc23c55bb859a00baadcc02d03ed13ce21e84f2ab6f0b14aa494f905d956d637992bca6df1c6c9b755b3a66a4784ad8c16702c64892ad7c48f094156b62e485c70d6e1aac23c8524ab5702e43cc8773037e0f7c05655a98cc2482a347c6910d1e18f2ad3c3f52759534633294d0ab4b0b441f49370ab4717242e28462a1a70d8c86955a18cee180a465c46d0c1e232aa14c0c5285150f6097943cab3f051419981228a7f212c29f559d8cbe179aacdc07d016e027213dc27b0ca956660d39416ab2f1c2c2a05595904601aaac9c7050a7d5646021928e85371e540dc42918522191414d41118222563ea2e8472a9e71be4314544989ae10eca2494f308b556362ef8628ab1705341bb554b88e6552c22d55898bfe086aac3c795038156160a6854aa8cf519c0db5583887a117aac0c79102b155fe03f809caadf04dcab7557d82624ac4087550b849201e2a14c12f2852542aabdc6f50e6955e603e9577816e02aaabac65f0d0d55ce19d83410d7955c63cb81c0aadf0314a98433581a60694092432b866a0cac35e4457a50e203c22b556d897e15b2ab5c24906f5115e24f8457001a0272a29c04728a555a600a801d00f10c16009801b00f10bd618282f50d79556e0ce955aa86f4a1ca1b5471a8e203d2ab3c43f08c1559617a81f8aac7041417b83070d795586121803f2aae5024010922eaabf04dca17555d810e022432a555b8a2a4f3aaacc03303821e5c3cc877b0eba001c07755578bbe1182aaac2a30151530611b94c0aaa70284013845ea84f00cca135551887617bc238554f833e4c82aa6c6cf0e414f3e0a393ceaa97203c40d554987460f5c451544d8796))) (q (q (ReplayFast.packedGroup 6 0xaec15e84330b3a13142c081690142065c47291ea93c31c9c18b89e099e319c459e49e1af22184e2028434814f306c053861293bb0354b1b461387c60b1c38786e30d862e6c1a9861319c612bc2998b4b0ce632bc39688bf0fce210443696750646143c3868cf50faf07fc233860d0c0f19dc303461397361b0c371835316965e5c57b8663057632cc129867313ba27844f189df07c60b1c3878407062e10e464b848f19e2183438286870cee571c67a9387048201e430986112c52081409685470fae42b2678d39919ea19dcb978cf10b7a1964b399202af2f0d4c1f182c70dc6522cbb087ff0ffa33c443d87e72eba0c8cbc18cf4ab9b4d3430340a7af2e338c29984af13ba27841f182c70e1e1b8c3618b4b0ce6094c6598caf192e123c3968835117e22f40538841113e1fec28885c10b860e3408595ccaf37188c2f393112d7151162df944525d15e5e4f189df152e5e6493a9796af33151c08c80fd06de053abcbc9e313be10e41b7836d00f15e561558438af2748140d756838b7a1154b4157918b025c52bc7c6f70a515e360a5830eaf17050c09353cd86a64f32bc4c259057d58fe32f86d52c7d5da6bb4871caf0f19dc37b86230c055e16163838c90d757fc435932aa94b1b0ca52578383fe1bdc31192b8af031c4c1d3865d294217042e181bd1c795dfe3ca81baaefb198c343577b8cee5cbabbcc0252c7d5dde082807703f15dd60a88896aee71a943218570aee31f74175576f848a47aabb6c04b009206b2b5cc65f0c465ae2b63c6f72d8d5dae1e3871eaed31a942b557678d3e4af2bb2c2412b8e538abb1c2050ffa1f9c191576187c65d1ab5cd6b90c0d5d561f182c70b2a5d52bafc3c72e7506f63a5879b037706ec02f81bcaebb1b8c10292e90e0e0c8abadc145024d5cbe32f972eaeb3094cb9657578e260944b2bc48f2cad5d5625886710e5a22f4916889d2dee0e842ba8722a6571b0c99553b9847a08721dcc3b923de19149dc57538cb61e82ba8d2cb25f55d3e155834d086d5d360ed93c310de0bc2ba5c2c504a2076c1c594f905e15d2645e872cae130ef4b8447cd87de1f32b66c659092216f438786c30ce6094cb66888b0e0a21a490157478cb65d0aa25c3cd28955d1644f88550aad486626e92190aad4ec632c93b12406075c30695c70d0d5d0e16283a72916076c2ea54a588aa529490157418e1e16fc33594a0ae7f5cb4434573d8da21c82b9dc6610e455ce61c59737a39621a2b9ac2c906c60d12b99c6d1079a1c82b98c6d1079a1c7ab97c6230d0d5cb633a848f111511664068458ad47124cb51524b878a492a94ad29502255cae3a5879aae53197c2f25619ac2e58642b5416982d212642b957278cc60a5ab6bc3b12dad5c961e0972386c610cab90d34504315c7e0c88197010a05dab8ec6f507e24af2b8dc16b26695c662c295eead3f1834b4f84daae2f05acb05571582c247c2b89c0b903710f2e368866907961c7aa89c653092e1264a89802eae231bc4af5570f8cc21c728f8c5a923e14b9e2b6856f0d5a4b9ab1fd6d32c7d5c363fd96ad06e95c2e2b581830ae55c262c287210d4a1a9c0b58585073a5c1e3298570ae0b00f401d8312ae07472ca4556238286588aaf5c6772bd54e9e37b93a6911b16fc337820511195c062c99348abd7188caf585e48dff16f43ff87fd256e227c37f85d2adff196422a84912492163cb7ec88510ae5bee41484a0adf320043a98884adef165492f489d8e261fec44e56f58df24ae23a8c75124895bce0da81b12de3022c05956ef89264722ad3c15f2b4d5bb6352852e898f14a429384c708f15bae0c796e9aa1206bab73c6a30e3d5b960b591aaadc70fecabd56e18dea0fec95e489dad5a22729f1c0c5025e4f8a991d323021d5b7e1ea9604a9271b8ca4956dd859203f41b3830eadb719ec301417382e656bab66c4910aee12c42de865908aa5b343b156d988be17aab28c4b12ca15b4e01f803d0bd5599e2e296d2ac7f58fcb3356d782be0e62b6ac3f927595b4e9b782cb098e4e9cb33816703d61322b68c3f924e1469625891a4a74712bc9d156cf87ae28d2b52c6752d495b3641c84daad9706cc90296c9a7fe0632b63c1ff25714ede2df93b6993f183c64f56c58e961dfab61c6fb26115b0602784c9298a0392b5fc53109b55af60af8402ad77051492d53ad82be4eb2b5cd5830bc95ade119928ead6b193435e56b3836606c49029509031d5ac6073818ea6530f2499456af895e59d2b56c6370d360e12b55c0390076063a999c2cb266543863528570a1b343841c890d8ad531154ad7550182ea58aa782d5011e094f4622a93d0ad4f164492f56a5891e2242b51c67511211ede3db879a8f170134027860a840f081c3db878aab8b57140f056a18c1a5a7aa2ad4550f2d5a7e22585e8ad3b0544b3e569b877657f2b4cc1cb04315a5e1db95fcad2b199c2f456938b0205aca565299a53206e2b48c0c701d94f8e9f1810cad1f47d40dc568d806600dc27056758b7e59d2b45c7b90e994f4627093d101ce025c0c65689822e053a458c8b11a1e21ec45a568787aa4e32b42d49927a15a0e26d883d11254b6632e83a30d86076c22a92d910de175ab40c1610b4215b2b3fc4c50d794f462bb93d0acfb169409081b0a74312bc9d056718d8659c2b3dc3a325b157a6af49610acf3) (ReplayFast.packedGroup 6 0x55b41c18cb90e5a5ea455b82510aa6155463f8b3d19561974b6686c32e825e7a1c1d70b19e2230445e922d070632246558aed0b2a491434c9756870722f491688bf0fce20e4460887b02a60554b858cf10e7a033c1f186e3058e1b0c25897ab07065a342de86352dee26cc63f8ae32ce65e045c34ab799725ea4a4589b1136a2adcbcc9274aadb32bc39688bd245a55b46558cc727fa4912ab6d6f7110a31fa44bd6ab032606442dc93ff029606bc050804b240a0c1493a836d0871029e067872706fa0c5c85680a7080a492a053c0cf06fa42b4b85854d014e16040ec8a8d097e225c0a881930ae21264050489787c612ee163838d112e094455644b98cee5ae20ecd70b019e0f8c371837d062e12e40ec82bb08725d9425d956d0b121e342a1890506ee169407f971f0056558aab6d269118a5c2c1f186e32f5a5ebc2de85bf2f525e7a0ecc1d9097249a4462970b07c61b8cbb097af2f522a0a0ecc4b924d223143fe87e70ffe21ecb8583e30dc60b1c65c84bb0b4a2414bd697af0b7a5ea4b398cab156e0e9c0ec49058b12241225cd269118a5c2c06783e30dc60df42a680a7215a2a34ba484b8a15b16040b085a12e2a55b485653ab889613fa31dc38d0c765ec4bd4859527555ec663f8cab0d865942bd7d70b019e0df40538cccaf5b5c2c1f186e30ffa49a446297ab199a5ea465557abae16033c37182c70e260df436180a70962227abcbc6d124b95c2e06796c58b165cea3c6c5890f1909561e08b0a819f5c2c12a80ce8f1b12f42a19382896b49a446288010ea612cc2c9872d0c62157a12ac73d0f1a0e841f186e304aa12d439e9269118a0f049c6cc472f52319265ccaf72f522b8a2eac5290dee47f225dd269118a32bc25cccf10e59095639e878d0742095425ad5f107820f2456a42558e7a1e341f186e324d223141e0857d188e19c4bd2872d18b6163c48240cf8e7a5c2c3c685d507421b8c25d8b770b120d4c3628c47131a26241f182c7019e12e463240cf931a26241f182c7197222fc45e87dd0fce1fec44e82ed05d60c94191938d2422033ca1e81c502a209543bc94ad0e8a12d462d44bbae165e5c1e284ba956f2e1cbd48b9a920b150c2dc44bb8f1a17541d083e30dc60b1c4828901156e2b8c1a986c52f562bdc25cd7a9117e22f43ee87e70ff6227417682eb064a0c8c9c684bb097250f40e281552d895eae57186710b12240448283e3058e5d2439688bf117a1f743f387fb113a0bb4175832506464e3490880cf287a07140a882550ef252b43a284b515e55e5eb8583a12be21e341f186e32ec3162493488c519e21cb42c797490b725d562a18caeae9316242c785b92ada150c0b092fcae175c2c3c685d50e7a0f04628537ba6f603c2b85c78d0baa5c2c39e8c51078a2bb2b85c78d0baa0e841f182c72be249a446287fd0fce1f743718b8f06a61b141768325018a04bca1e87790f0a32acbd2810ea8870714a2181e0ad5b12f42a1978e989b1684ab6478d878e1cf42ea878d079e0f1c39e85d507c6162cad49341159e5d1c626478dab520f345b645d58e7a17543c683a10d860f8c37182c72d5a3194258889d117a5ea462356ad8baa1b0c3c686e32d594d66447870526b15ab61d083e30b025ab445e8cb9188d5ab616387fb113a4e342578151295a316a65cc6710e5a29bc2cb979118b517561e683cf0cc21e341d0858b0e3a1a949a086c30dc60b1c39e8cb92d5a57c42ea86c30dc65d545b7976118bd5ab65689755159931562cb8c549973162c9a0873d19725e4450b873d2d59175662185d516d55ab651b976114d532e639e858b26820f8c1638cb9271a57c40a897a70b42285a65cc73d0dc649a44628cb918862dac56685d583b6196c2ea4cb98ce21cb42c785970ada0584533478d878a0f041d0970b078e076636183e30dc60b1c0ec95f124225ab457b8ae30c6658cc2ca974883b31b0c26883e30dc60b1c38987fd24d21f7446281d90962227c9db85bd0c5a1cb42ca8caf170e32f465c835305d6188cbc3865f03ae59820ecd269118a1ff43f387dd0ffe1b0c1f186e3058e2e6c6598af706a60bb41758671064a0c8c11181d90e5a32bc2cb97971142325c3c697570f7216fc10457a98ce21654396570b878e5c2abd3c56d0ade1a9498e57a58ce2165c396579f99725dec65e570bae161344bcf83c52f4316842c081610ade16e44f095450296063abcfc3c52e161b0c1d083e30dc65e7c45e86e325fa1cb43388a82af3f0f8c16387fb113a57c42578af2ae171674bc8970b0b0216e42a388e111ca49d2b85d79f0782167426283170b025c2c2dc84370c861924af98686af3f5e44393837d2f4133c63398cf0ace72cf465c975d0cbe1b5465e86f72bd542b62c0979e82d301cc07e91ae814f029c85681692ce61c9c18b84d1057a0aec2c097a32f3e4ea2bd1c37700e605248d7567389a2160421c979d0b4259cabd0c31708095e7e2d0816113c216e40a58190af3b27840a685b8ae5f190c3248686ace70c5c3938612a15b029c26881692ce65cbc856579b8cee5e6ab97c5a10b0205840c880fd13c142b615e8727062e13442c093a906de42b2b39c4d108720dbcb3985a10b022782b39c43906de0db42688581215b27842b288e500f127862a585b882d3029c4f0979102d10a0e13982830ca905a63938317080a)) (q (ReplayFast.packedGroup 6 0x1b8c2588ca50aee216c684865f0d86134418b844d06a61c1c5d686d516ae5114bcd8d0e889b14dc3eb80a70d3a4a8420380a70e7e232438982c70dc612c4652857710b634245058a0f0d8659440aa815309ba33b431d8d0f2ef60aac5ab8cc304a619d42c89625243e080c22687488c77029c37186c309620b1c38985bf0a7a08145ab44dd880e029c39f88c70e260b1c37184b1194a15dc42d8d090d8628445058a0f141a140c31d812d24ea5dec68785bf2ce2224c3f2883d064a04bc26e45378d3a101c053873f118e1f5c3718ca50d86282c50787090a6e14cc950863b8f0a0b1cb28815502a6043c19287e50c7658ca42dc6c326b11f5e9c7869d8fae216c25886c30dc60b1c3898c3d14321a745378a9306aa14cc65c858f110a2154420886d276e1c34551860d26ad32e61be8c9d862e0ff491e469d8fae216c61e8a190aee153436186e30b4e48f49af83d30d3a55a4638870719711a763eb885b187a169c9af923d07a628641aa84b1193a15dc2688cb919ce32f434e8edd2b0a3cda65cc4b10d861b8c16387130b7e14f434e8cb8997b339c2c88cbc993b1b0c37182c70e261c142998b47288a339a50cc4b10d861b8c163871318720d541ea8a7b0b4e4d7c59c96491939216e330973125b6162cb8795ef0d3e492495e858f0b4e0f4c50c85772dfe22145358a1f10b649a49314a19943228e23ebc4b10d86029c37182c70e2659dc63c8aa7194a0d541ea922f0b1e16944428ced10aa14cc3f3884110da4edc191850f0e1a1f5c687522f814e59dc65284910aee31e425886c30dc60b1c389922f1a125b6c6769683160e498c40087532d4e330ab6dc0a718f20f541aa84b10d861b8c16387132d062c1c93187fd0fce4edc19197831a1d5a0e0538ca50d861b8c1638c7907aa59440a8835509620df418b9399175a0e8c44e87e5064a041c1ff81b0a7334e7430686231a1e4e645ab567789621b0c37182c70e260c5c9df858b268257bc1b996d30aee59dc9acc5bd2d06115432c9358acef029c37182c70e2631bc57f83552cee498ab69c0a718762e0c64d96df15bd29e691b83c70c7e1c8434f8732943328640678a78ad9b16942dc56b9858e1c4c9af923d154628cc1e99648ad571bc4b6d5673814e29c455096df1449587e1e28b06aadb0f8451a469d895e1b0c37182c70e261a7444f888f0fd6215443d96a7197a2cf41f0975caad30b1c3898c65166231c42589444a99b0e9c583473787fa1cdaa23c3c10b3e1604a4b89e12f3a16e434f86af2f194f8611f8438a6af1bc49af96db0b1e4d5a9dfc3cd2f2d4e3e2c5975ea71b1994b6953278c4617a20b9c48f02e54c6e3218724a5af0f8406752b387c22c32917c5bd0cb2227c413922ea4fb218c3a652378b164c6a917c455094146a616392d6a17b05840d74cb9840a2d1a61ec5a3246d2b8e06293e0956f094c1c249b3ab5230f24d2c3a305d5268621e84608c271fec9168612931b1b4ca664989817a495a4a0c6712cad2406060927c912f04d495947518da648bc27d463b8b824e3a309d3bf0abd15560e595d08aa716f432c81bc8aa31674482445988c213fa0dec7130ce6094c44840cf8d820b1c1a981db29160e9cbb887fc814f1cf4053970b14de5c2c39e80a70aa631442c4855118ca26344c480cf07c61b8c3898317188e4e342ca8493117e22f4420922d08b2169462d84b30abe05440aa81530322040c5bb837306a61b149e08e390b82170c0de4459892616542c485b9120a14c462d88350966493405184588aa71cf4053970b0aa21b8c63283e3188e19c42ca81d91871154639e970b014e033c8568a6e88b3587c2af41d9a64e1cb2084d7a90b2a1d42053c72706fa0c5c084924b080a033c08482bb08725d94b35924b03b25c2c18b80a70b1211640d1819101fe040c1bb44598b72053403c804b0092247cbba81ae814f5c2c08482bb019e33c421c97652496029c0ec83e30dc60b1c18b97af08b216940d1956d0aea06448f589a70aee271222cc2bb19e210e4bb2966b08b215d4ab6863b02a216dc25d8527035e013ca8491eb031912ee025811900f111662dc814d00f20ddca23891f134e27149bc96cd13dd042618b80cf06fa1c9c08493a9014e11642c485510b5e15943c691af01fe12ec15e83768aa316241be93a90b72053425d82bd2f4655a4081971e89770df43094459ae160f8c37197af151a2a0c53d8383af521654993410987c65c2c0ec80cf0976054405386e3058e33c41c18589032606449ff80ff020611642a88439069a154cbd48595117e1f9c1928107035e1694084455395c6522c5c3410987c65c2c25d815302aa124c0844551857a11ae18280a082131b8c1f1872d117e1f9c4608833019e5c2c39e82c7062e10e41a68377064a0c8c11080430b6a12b4254846b291624045568af3014a0a7c08484690a16495c85e446b808625045ca8b0b021211ac2348203014a46a222ccaf729162e6a1c1d70b019e33c41f181d90976054405386e3058e5ebc0aa8153070615d42a8854f2d56064444b872d01ce169446088bf10f61f9c22c8c89138a32ac5768b4129165d5cbae8b8f0b7a335c07e8cd324ea5dea22cc84110725c2c37186c30aee5eac4d089a518fe32442de85c10b8614cc287874509be11a422c4383814e5ebcb858cf107c6076425d86e3058e) (q (ReplayFast.packedGroup 6 0x3e7e03e80a89db30bfc765c27f298122c605e928e906f20dc209841d230e108c8b78407084a452492d88a98792595241bc413084645bc0a68145210210948a48245083a461c20382bf04c60a147cf95f72132060c2dc45e5889613e2265c13b018e4dea04cc4cb013240e408583bd16cd132e04c903920f6042c1d086c3077a0f3c2c58ac92682308c0ed940d0fbe4adc65c8c00813341ec81c83a10d86134418b837306aa042c3718c2f175a0eec58391b7013233f42c0816b194a52b46618ced10b6132c2f28d0908c616f422a81db1d964e222f2c5330d86134441b865f0d4a132c22f85e490b733d455348378c1a188c458870c813330bc1dd8b07074246dc1aa8099106e1c149688d090cbe32942bb865d1daa4b6241bcca50e220b0c36183550dc615dc42d8ed91daa342441b88a92712197c26d870d03ae5a8204cc711185e0eec58383a1236e0b0c5078a0b0d860d5437185750306062c0c48ca50922216c32e933b1a12197c96c85c10b8636e46a880e9013240c296cc4910e220b0c36183550dc6524c9c487d9104a20dc45481d705da4714b4f870ca38b135c25051b7896212bc67e969319d940e6b62907b175a0b0c5088a0d021630bc18b837306aa1b8cafe8cfd25f212c4652857710b6342432f91c5189a330c32f8a0d142257f467e8ca50aee12c497c8bad05861b0c26886e30d4e1abc35d82d92bd6343cb3893970fca2154b0888852d4e05442c78aa719da46dc81c83d3291d4716506810b185e2844afe8cfd194a15dc24884b125f20b0c83d86c306aa1b8c58383a90cba3afc9c493c12926075c41388550fb25844176815101ce471435385eb089612828e2c39d04be02840c6516d875252e28aed1c525d131ce1028c72a0f731e4085924717ed22b645685852dc940e60af81af0a5254242a18547020a0632818c74b0f26055a626d3cb2d7a4cd2459c5892705109e25985912489080e2be8c4c8403225c001875e8217029c08588b318f1042e05382c706fa0f541aa8201021645744598a0d175a2c1c1e8858907461b14a4587fd0fba0bb407391ae821708041aa83d5014e0b1c0f4837d0dc60c5c10181031d862c1c3c68251074a498c67687ff0ffa472c3e587e710120c940858cc307fe2d5c1578675054e109c05c94492062595481c4ec3879a48fa101d3bf19bd08061aa83d5014e0b1c0f4871306fa1b8c18b826320f60dcc1ff8ec322ba19a45d68b570b120e8c36288a32b6e094c8b687ff0ffa1f743f382eb064a0c8ca1e820304021dfc3c187ab10be077c2bc857b0cb25a8c661515d814e07a44598cdea0f70d541ea80a7058e07a4389837d0dc60c5c16e83cb0792337c5068a1125b21e342de86c119da0ffc5ab96011a1e4c6c3068625263e46a48ae87fd06f20514436889f20f61416282870ca63f106c20e868521714c6e33b81030dae0f2498d977d2c820f2408186d70b1215240cb84fb09f2027ca37852ca6370c2c18793110d5e4ae20f9c3c902064de40f993af08ba506a96cc669175a4e6468452cf89222242950cad703b62de2917c58d29a1480e15c9764a363088ca214cf58b025a0265ec6e72f4932e636393d8993b0facb6b4aa98d8e480a53cc65b278529de33093b4943b073cab248ad8b0a0ef40b5839d0d4e4c6c4564a198b4a2412459c1e9014e1984905973118a62e441ea858b2bde4d044598aee9193183430786031a1d07ce33383c902064de40f98299275e117404f82ce918f196c9e181db259d19a62c683cf0cd246c2459d60519a9224e09b9426910f29ec54f8aa310d628ca3ebc25115511cde163976323511bfe2cf857f0dfe1c74bb4869f0c92525a37fc59f0c7e190ca4b86ad0ad51a760a683788b57169c924453788720aec8d7444d87e616ac91e41e98d3a07a433c85370d86134437182c70e2630f48d9844d0b3e511c9af8a93095e5ae41a98707161651145d2444d83d21a7433c91b30a6e113454b469d889a14dc0f48c3d0dfe167c1be84d10d3a327237fc6c30dc6338c63284af06aa0f5454b82c70e26169c9af8b4b2c9233d234ec59f0b0247440b089e10296051cb7541e98a6e029c0f4844d19fa134434e83c50dfe5e8455346ffaf222a9a0f4c0a70a6e113467e8a11141a13441be86ff0cbe1a7439b83d1154e1604b4096210d4a132c0f496d88e6f029c29b86ff0cbe113467e8a11141a134455386d50b025a04b1084cd09965de237fc0a70a6e342437f869d074246a45ab46ff814e329432c845518f20f541aa86c30dc60b1c38987ff0ffa1bfc95b87e7095e480c995832319da1834b638d0e8d3b14dc053844d19fa42b45534537889a14dc96d93bf0b1657bc34e83c714f222ccafc85a707a62a5451e80cf14391a762c595ef277e14dc96d837d062e1a7439b8a7714d22a5451e92d914391cde2cf87370d3e1ab498f469d8b1618ee2d3970f0d3e492229bd38f014e1984b98858b268257bc38e96d30d4a14dcb4080a72ce6291229bcb9d18ce33cc96c8af889bb162c0b085a12f4d113622686790fae1a7420384b10d86134405386e3058e1c4c8d9873f110e1e7c53d85770376137442d8a9f06a61c1c32f8a430daa28cca2297111545137637186c3096230f433c91b314f615dc163871309ba5ae42c7888510aa227c72785b11c9513762998a92889b1f5c0538713058e) (ReplayFast.packedGroup 6 0x1b4436b86a718a2229c5e580a7181a2a14666933b15192a1636886d701a2165465548a78dae1b4454686d10dae511c62880d10d4e1f346638597195521b654385931509144613880bf04dd123660380a7178d0c660538be081a303448db8cd30da21b5c3528319091a511c61c8c51177647dc63291a52e0214c44538c5a891b12348db83190da21b5ca06448d863246dc66986d1091a511c61c90d718c912368db80a706321b44246873d17e9123618c80d1236e1b7466985bd0da205d4b058cf1091a1cb4460873d0e1e30e45988ad52292311a246c3dd07ce2cc218cd0d324a603448db8cd30da21a9c18c8b15014e2c9499d90da8633434c92980d1236e1b7466985bd0da21afc3528673184e14cc2578319014e0f945e1872d0cb21154b8088c1117e2f5c0de88390b42123426d85750ad50c669298c27095e46dc299867321a6034436e870f19a616f436886bf0d4e1a7c67183e70e5a230445f92ed108221b444f851126860c64233870d0c1a44a4ad08a5899c72ecc5e1933b2e022f5a613d0d301a246dc66986d10d4e435461383e7193a2eca613c6d119a646dc92990d321aa19cc06886dd0d4e309c6488c1303b24cec6714c278da2334c8db925321a61b74339872d11824bb406886a72322309a976c87b256e57fc9958bc2984f3274613519181a2169492986d10d4e464464e8bfea32319dc8db86dd0ce61cb446092b701a21c3c66985bd0daa1b4436b86bf0d3e115455493b10c1a180ca63919107d62b1c6039149849e250286ac6730dba16f405383e517861cb432c88c1037a123c5e350d381a246dc36e86d105ba1a9c34f87cd07de0d8c9dd973521aa10dc0ff82ab04aa434c9bd8c12a1a70b7436891b701a2494c35393bb21aa1a7c1f790d3020e095433992ed0dba4e8c42088bf0e5a0f944b39148a4a71b4436b8b4101a246dc36e86d10dae1a7c92983ef06c64eecb9a843703fe0aac606937b87ca5142929c0d1236e1b4436b86a71796029c64e8c0ca3ef4dec06850d587de5c8a068c0d10da2435452e50db96722d2c86bc885234a215c38292b7155143568db873d28361b743878cd30da21afc5378a33277619cc52683e70e5a23045418a7b256e16f432c93b1091e4724511504594f64cac55148cd82d65c1c99940d1a36e1b44068945a8713094c34a40d18da203445194307827a0704929835a81a30f048db941b07ca4ebc12986dd0ce61cb445e87fb070a0e2406888bf108223043e5840706fa1c9c66986d10d4e1a7c9ec93d7055623349f581ff060e0d8c1a4810727461c3c82290c521b61c24549851521ad411604085bd037602e43ca876f0f224fd40ac96a30cb6288a183c40705ba4ea4202830721aa47dc82253d787824d649eb8434a75f1b44a22948f1466094c53d91b70dba19cc39688c1256e506c66986d10d7e1a7c9d8932b19722aa45118aa304ca183433b93af0c09523e1f28a32a8b71cf4537545184a62332a22d445288f1cf48db54458da229baa21c36326b1506e36886d71519503639e8c50a2531a9c64e4feda2823fb414f9128a7b31b5435286a30d421a7c33182bb2cd610e417a836d06de571c03c86870f1618a29ebc36308092c4e58983e316454ec633182bb077e4ec29e8c4e1238a136a9e5c45502e54f0e12996a2a4270fb495e51b78da22a94368869f236e16ac68851b78da22d4c8db83e707ca2a945f195a7185546de3688aa50da24f4467c93cb18562d4c33991b70dae336c6698cbf09621c3c2de859509264f5c448865b16060964b0583b5242605449e18be2a7af1654460872d0dd2569c5f153d18da24f2c6158a03140a5a5a9e5c6d1154a1b445a98673236e1c3c36b8cdb19a616f435f86a527962f8c37482c71942196467a8cf909621244a5053cb8da21a949e886d10dae336c6698ca108aa2d4c35f86a509624f2c2bb84910b26154c674883b2d7e229a270c4b108aa15dc27053d199ea33e234ac70f0ce2123c44887ff11821a541c253cb892215dc32c84552df946de36891b71606093c5a953c38abe1ba4af351b78da246dc5a9535588aa5a1465c51b78da246dc67c86d719b64d542bb8ca0a6ab1b449aa8be30dd2094c615936b07a61b5c66d91b719f212c40848cbea6ab1b441298c2b26d60fd455251b78da246dc61583b70da246dc61586a7049a4d528dbc6d1236d4ebe0ff88cca6770eb499d53998dd204229cbc6e917c54e2625893d0a6f71a9467a5359878210e28a4c3630d4e1a7c1f78437229249d29abc3ef2e4910c61d6869f06c60fa4b9a9721047210c299dc3eb295d4c7e1f992bca6370eb41cc52d98d4e1a941db816b073a194c2b952d18cf2525a3e6c3630f9945be2c995e70ab1334e36a86d11a0a1b5c66992d11a122a7cb6a85a7184245bc99d52d18daa1b4468286d719a64b6498d92d107d60fbc98f533b83d22f7298fcbdd03d2308298dc6d50da22a7a96cc6d50da2341436b8cd30d4e4b44b928bdd03d2308464e8a9ea5a31cf463651b784a62d4a30fd4e50c3d461e442949f197130a615d9726984b4f5ca1e4bf381fe13e252cca59184e461c5f98c290b4e492434f92a897e746dc5f9873d184946de6139237230f1984613516f87f651428a4c11706d60d1a84cc4bf19e9179e36985e6a103150c25e88a6a07308e4818c1d1042d1e263c487b528b5))))) (q (q (q (ReplayFast.packedGroup 6 0x537c2118b78ac9f01d415f56498d561ae41c88859068958be2e28c79160e2eb461783a5294a39aab0fcb07185e0e9463c55b3ab620e72940d62f2b6658ccb0f94f70b8a342453c886923960ec46179281291558ce35586b9085658b41a2562fac5e56ca731c22d0462398ab16c5c70b9658b2b17c6ab0d72171c2e5962f07820fbc522561fac3e56cab17c345086e58b615e8218ab6710e4a0a83352a3e56cca86803b028649d2b10c3a7185d56ce35183350d720c345d64335807a547c35586470c9a1ae42e286410b965884a0a823f03ee0aec9198345066a0484ad984009d83108c7605621ab5e090c8a1561b877e10e2b02c23101820adaafcc03d047e01e2319c5c70b92145c23f43358b8e172ca6a94152a3e1aac35c85c50d46504ca0d93e7061e034cb1183350c664c1a30fc5ef0c3d579e72f85d11d2d578ead8839ea88b547c35586b905720a149199445068956be32386410d0d327e64f8ca2aad32c143078b00aacb28043078a08aa4733643078cdca9ef17142e38d091a1e183c68854158b8e172ca6a9414a98f069420054b9a9ee38baa22c6ab0c9e1ae4320829529720ae41a48401288a04740d29306a973193c3208295057248caa42c6b9110e193c2e286410b961a8c1e0830d290a4114912809f052d52be32096e6a94b34240ed8b06a93f00d4116925682cb172c2e48164a92f030418352a98c821a8c95454938c8e193435c86412b65498611e923282cb05949305451ab463c7aa23c17b01f6061498354458d561ae42e385cb04320d143198400a83717142e5827f281b08fc0fb53d9858a1b2412881db25f64b8c17553bb81b6548a889c2e305ca444a9d8c2c3064546fe2e291bea75f343c3078d08a7532eac5d1860f174d4e7e322864b0d0d4dee09b81b6a6b7097c0b8962aa37f12f436991bea6af428c85f82671ee14d0e0af962aa6771694b79531d8e7a280a4bbc3f505a204840af839f04be258e05981ac92bb0c041b8495992b625a42da931d266625644bb896092b34c742a1895d12c62562999c69f0d4a4bb24b1c595187a25aa4acc95912d214c48d292db12c54cae2db970ea63b01bc2a595a912d11e2e33d86f10f154c6e33b95e282df585c0b7961aa62f532c28b802b08ed03c6078800f03c149961279264a5db012c027852e92ef15fc98e920692eb25d44bb8078a5b30c7c10552c781a64e7a20ac675058e0f5437782050bea21dc43e87fb0eaa1fac8d484152435292e52583e71461494e165931a8eaf55243ab9602854b19bc15244b58dce12d2319c34503360d22309c59f2c390e362c984b3096a184c1c688bd0c661cb28fbc4b32c9d17d637585f48ae71c64b5a8572a38b1b943964215842a578a8dbc6ed0e6d4646a459173a37a32f28a4c4b126b51a3e34797a8a287171c2e28628a2534adc53c50db8b7a1c4c1289752a1ab16f432c848f0f41434e22e86d320f7197cb1642a587c246a410292c70549418e1248376a08b090c0fb42d785ae09741cf4e6f84ce418a671c30d04764fca669c24f055e2232613c45d09fd2ebe0ed8e6e8beb19b42fa455b8926156a465c085005d232633983df0e59229e38c967e910f034401e803b0621216e0af9332905b41ec5de46d181a201d401e803b00e658ba0e1c66d11950346068869f038646dc66992d12492163c42d90d7105a1b4453d485b984e20b6068869f0b55174e2e98bd28daf2fd40f48bba8ba707a4609445388a618542e941c381a21a7c2d5941a81a31b5c0e180d10da2337a3e6c67722851f1638997588387034436881c3154d1a5e0e6826083871a9467a81c301a2334c36886bf19fa12c46528659155212442bb8871262e20ac41e91c509c112ae61781e917cd071e2c092068387334c06886d1236e329432c8cc30dae337c2de86a50386071cb548827104a219441c84ab16ae093cb9644ab8d2e52920e3c57710b633f20e1c0d10da246dc6698ca51986123c36b8cdf08aa196434f860d0c1e343c95c8677141a284458386630d0e0aac11c807903865aa42518575012e0f2407e8196838704b436880d116ae19d4247869f236e334c306860f1a1e4ae40ff87cd08ce1b5c66f8a0b141e185c30a82dd0d4e209c41288650f8a20b465c84ab014a1d6c55387ad03ba070c0e38217054a045c1b383d3068d1f363078d0f0cee232236aca730b4e4d7a068d1b70e7a1f343528cf501a10c6618c8a5888630f941f38bae81a310c445380d10b1e334c368888711c223945378a7b1506196422a86d5155221c44158ce300f20af447288e100f20db49ac4ce38a8e16e42ba95ae8dab1b4466988a7236e03442c787cd14f6115433b88e511c21b5436b869f0c1a1c1c3828603298e338c52680a725b22972671d65d06c6084c8b9854700f1221e06886d125f910c621888a7236e1b543688887149910c6453870f236e334c2de86d1150629bc338843114ba29ec8228659091e21943b1825314651f360688ce30b2a1f343688a8299c71f34613c6d1152d2a1660d80a717ad1f368db80d1184e165454280a70da21cf46718bc701a2165436886a70f9a311a671d1b70e7a03446138593150a029c3688c5b26ae2f4a613d1b7150a029c3688bd7288e4d5c6324be18e7a3192542ca8501a246dc368873d18ca16546234a8581a21b448948c1b0b2a301a453d447236e) (ReplayFast.packedGroup 6 0xe4474884171c6521f614a85c7124608144ff95b08eab033c3aa85c7052a4acc19a94d88eab171c2e58295043e3a243aa85c70b960a5410f833508423a323aac295105a033e19a80cf0eaa0ec421c4755819e0a542e3887d124608144ff87550856378a43ec5c70b960a5410f83351d1a3a4c4b5842b1412281c6f140cf819e171c2e58295043e0cd44ec8e8d10fa30b44b5c7071d7a3a9243ec2950b8e172c10f833513b23a344b58c2d0e0e0d4c752948516cd1d562e385c51a06193c35c85cb26c64dc45d38b0103f62eba067c0cf0c82171c3518755040a21f45e6842b0e3e343a5e6cebd1e1921f619a84390b8e1d542e282051a06033c43e8b01288a0f045d3487d8b8e54a46874755819e171c2e58295043e0cd43518ea51d1a1d541a98ebd228601c412195e50b8e172c14a821f066a033c75282c710fa0e8455b87ff10f64ba4a428ba690fb397c19a864f0d72171432086a305260c34a2847558b8e033c19a8d0d0cde4ba443b887d0ff61d548d4921b07425e52067c5c70b960a5410f83350c8e1904351860d0d0e033c7468e930e0e10ac38f8d10819f1a8c19a860d0c82191c34382bb193e0a5c14a86b90b8a171c491820518ee340c4ff81e9019e2f349d4927502020c424f8c3e113b329641028b26866b0a544ec814d1d3e09141bb8e7b29fa27c419a8e9f085a3c3435c864f072e1a8c320871f05760a5c1898e851df62c1c1368d7102f238ac1bf8c2e895712ac66f4e9fa9fa56ba4f8d4fd0c8e190434389f11d3d3b06376866f07c258a24f8c2451cf627640a683350d7217142e386a32e0a49d4ab289f09d3f09144ec814d052a0dda73dc3351b6753f4a234c779a1a2f941028b5493b31a8ca7e83350c8e193c35c85c50c82172c2e494470d0e497415e842d05760e5c0fb8c7708c627641898db31e3e4f9479e4db38b8a171c64f8bcd2752588474f4c778d7253f419a94470c82191c34382bb057a1a8c14a86b70b8a172c9c984fd029250441bb49d9852a2d0c8f5804f13b10cd62e285c908c20cd2500c5a5258d25767248e330bde396a484c48909163c5219ac335052a2424500814912b92426a7e86470c8224225a1c5c70b96530a500c2950c820dccb9885c7052a172ca7e86410c8e1a1c122821b066a506c50085c50b9236cc5a193af1a0e343463b95e70bde375e23c8f109b6753f432086470d0e0a545008db3029a59026d9c6b70d4613f45e64c778ba239ec26b8db2866b2d0c50094fd052a191c35b85c50c82171c35186870e3e0cd4b20814909fa2f349d78c771a0e1154722841d1d3d2f362e285c72a4633525a1d4fd052a053432386412c821a1a500c2950c820dccb9894fd0b8e0a542e586410c8e1a1c122821b1d4a3c7c35b86a3124647ac6eb8a0109fa3cf426b8bcd16852806a7e86410c8e1a1c122814d1d81248e4aa8a01040a248a9f2cefb0d721a8c18993e51bae135c5c854c7a9ce36baa5cc29510595296a5c8e5aa92705b40b89224905b20b463b52b3977a2cca74fcef11dd2135c6df4de38c9e1ae4ad94cd9a5662d9a639c1a307392f3666c820517992ef66398bbc93b30a542e3804b12aa280449194ef040a276474f8de30a163a6a910cbf707c22ef2490c2950c9e1ae42e585c912422c5c4918b3307aa2c9c910839ea88b29e4b9b948aa81b191c320868729fa536275ec2472285327e2e285c72ad22bfa19ac5c50b8e327c64d42978b8a172ca064295a5520cd4a7e8297066a53dc14a8c7906c6511c75e8efa852b0cd4a229447052a0cd4a229447052e53dc18094dd1d0a17146378b7903b62b5c4c9803b2925511e3238641085e1a1a14ac335288a0c040c28294a88b0a5c19a94f70b8a5114a6e8e8528a2511c63c5451a94a2eb2a23c64f0c820aec1495445852e0cd41b18c789d7b53749f28bac852f3af45088297080e0cd4a7b86470b8a19042e58687048a4f9c760836702922eb445995209d7b53f419a4909848a1a1a459c2852ca90a5e48485cb0b8a0cd4203829506ca22cc0fb82ff0c82193c14b8367142257e2459c335080e242414a836529ee17142e38ebd11664fdc3148d711d0a3bec1368b0691670cd42038909052a0d9c1b288b30d561adc2e285c90d463b042db85b508b24bb44f053938b8a172423048b3880e242414a93930d6e22ccad153938d6e101c484829527260cd41b3836529ee450c6eb8f3d1e3e135c4e48ec1941a01e275ec40712120a54327864107920a6214ac33529ee0c5c327864129ba53f475e8299052a091492d93f7029a05146eb8f3d1c0a50a426884d728a13af61e8962e9213101c19a94f71212098cb2a8ebd055e2d5a75ec5c50b8e53ec75e4909880e0cd43278641121200f4039890705320a541da925a92133b0419a94f70c9e1ae4a238909073e0ccca7e9444a88f511cb058a112b61511e1dd951ca88b35c470295f71c553b0619a94f729fa396a484c909120e56c219ac33529b23b02940cdd31dbe0b947404ec1a50231e219ad281066a31e47608e3b083238fa760c41d1d810cd6a2383bb288e0cd49408a0d2889511ea0a9281066a547c35586b90d46511c1e88887062205ec07c8185260e2164a638344ac5708e49195447a502505419a951f29ee193c1db96492c56511c15f54df9dbe108c72b5447ac9e091ca6f9205016a511aa6fce5b1dc6)) (q (ReplayFast.packedGroup 6 0x22c764813901ce34a42dd85c50b8e1e643f8800f1ce62c04757823101960b741b0870721de3c7a065c08b1d92039c5808eaf046204e401985c70b9253a478f80c9a8a6375a007c7990fe21e5c3d3877b027200cc11682e52b9e03b41b0835b000e003c06580c90dc61b0c3ae81dd03c21e8c32d886908a50dc606095ca8117022c74f430580fa026a045c3b3060a1dec2e285cb0116357c01c808527ce05fc7398ee905ce391409b80ed01860314912804b1be5022e4598305250e022c6cb807d0136098c12282971ce609b45868ee8811722cc3e883b3060a1dec0248371011639cc7228137286e03b4131826d01863ba4912842f2c9d1f463e888b3817a39123e8c3b3060a4a1c35586470fa2026c03e8d9703423c6c39980cf0e52553c77f47d185ba537473986851e3e08bc490803303b61f44096814d1e2a242438286208fa30b74a6e8e7305ce3ba4217925a8767391470e87d11abe0c1494381372a2222cc13183b31dd23abc1228b0d885e0afa3e8ce1d018e2484182877b1c8a04dc07682dd29ba39cc58687d1045608bc587ceaf0d0a3c7a586c5c70b9253f478f84851bad24860228b0f16863a5a459c0c7060a1dec07682dd05ce537473947d19c3a031c182877b1c8a04dc07682dd29ba39cc1738ee90fa23abc21788b28fa300cc72281370f0f03042129256876717142e5826304ce503c73943718092091418292870b8a172c01e94dd03ee4f9c16e82631abe50dca87812f1c3a4eec6f94305860a08ec9194305860a37cc3c380c50d561ae435885c70d460dc478a94ef08f6551c7884371860a37cc3c388a1177a16d478d4305860a3bfc1d983711d5d18ce05b8f9e87670ecc0608e4487673a5c1128e97008a00cc2e285c70c6631dc3ac4371885a2f32182c145060a3a5c32786b907a61f441d9829d1b2e3abc4908b0d019e0f9c1f28371085e0e5c3948a47034e3c6a1b8c24507a659541b8936b08612c3635586470e69248620396408fa33a5c4908eaf044a191c1e987d10d561cd420880cf0e523c6caea8d9701760ad2490c3d30d56191c4908735019d24861e98e970f66193c35c85c70b921ca478d8bcd085e39141cb8137161a1a14a1689211e3d2f361228145060a0de2490cf110bde08341f18a58860b3a5c3558647179a0ccc77f8921060a18ce09b8e44860b0ccc77f83170f6600cc2e285cb161a0c1478f8633174e33640e28e73007a537412081f705fe4dac7748cfb1b2e02ec05b8c9e99f7012c2e385c9277638741bf8a590bde3c44290847e99b35204aea8d96860b0ccc77f814500960c5c3d9824919b239cc0e294811b2e069c18280b099b3092401e8078993f357c9f38eae961b018411182251ce63abca0d8b0c98ef18cca7d8f1e979b0c5c3c395191be52ef628185c70b92143423f8f10974f01141148758961f01140218e97066e37ca586c7971dd2518c7224a07940e0d82319c909090a18cc7884b018d721a8ca0d830f282528d6062930a940f3af43838f1e93ff01f42e385c92aee27c62538dd693b3012c983492382ba4892490cf1b0e761ca406743c387ba2c3a1d9c5c70b960a8c10f8e96866b02e40608d88852b191c320962d24c21a1a067c5cb0786171458681fb177a033c14a85c7043e0cd472f83b306fa0f845808cd8866b172c1e185c5161a07ec5de80cf066a0c6c7338a070b8e0a544918a35177a033c1e9864f0d7227c4102839f13fe524a1d9c3b30b8e172c14a821f0786171458681fb12422ef40678e5f076233645d381db15910ece2e385cb052a087c58683c307662ef406783d30c9e1ae41cb875513b23a42586c9210576033c1e18921177a0a5419a8c770b8e172c10f8bcd29d2193c3208b0c98ef248432386410c1a0aec3434ba7a4fe308a51ac0cf177a28d4ab68a5e961b0f141494a359242033c1e9864f0d724c92503cb01161924864908bbd019e0f4c32786b907c20f6c5388bf71326264451a43c3977a033c1e983350c9e1ae444383c3140e0f841ed8a7117ee264c51ad493073d281e1e18921819e0f4c4908a3487870f0c50380cf07a60cd421b4a0785760a5a1e1c3350d721a8c1e0830c87730f5452f43b38772033c5de83b307860f54a5c43b98d461904bb543b3aa52033c1e983b9174e1a8c320871f076652e21e1c6a30c821c7ca948bbd019e0a542e285c70b96308c5648a07063610345fb83c303f62d9c0ed821f1cbd281ea948bbd019e190450393b517ee0f6c5934a079592171461183350b9607ec5038b66974f2ef406783db174d2f36771831b1d49033e0678bbd852a4aa45f340cfa552033a10dc5c70b9608e410d4391872238ea5d7c03b0b96172404580d5005d2e9e55785c516a20cd42e581fb175e2c32580cb5103b62aba4b5c0b9015221f63b795868eab30bca668bac819f033c5ab4391a9c238ca067c5c7052a172c10f80cf07220ffc74983351d8a4acc1aa8c768723193c35c875507220e74a0d887d12d608142e385c51a061ae4327839d066a0edc99a8ba716022ebe1a78a0783b6399a4b5c87d0d72193c1c8839d0b8e172c14a821f066a3a341db8cfa90fb033c14a864f0d720e443aa839d2836171c2e5821f0b8a31bc5de8e5f076e4cd49504391819e171c2e58295043e0e444c98991177a524c2018e928723171c2e58295043e0cd443e8e8d1d26) (q (ReplayFast.packedGroup 6 0xcd40c58e3f05ce03b4a109536866b056401c8d29002236bc045844b0d6e17143518e5109fe13644dd942924ee0e420eec01100be022c7268daf09ae0314077877929de07743c295471c9107161738b8b0d0a52920d0c0390b961724484415982b202fc008808b0b8e06840e281dd0b6e16d46ee8e371c92394472b86852c56143424f895d1919071635586b70b6a343429741a18d561adca768159002207747268ddd017e004402f8063011617142e38e371c921a14b15843b0a1625742398c8d19ca206422a88450a7505660088d4280a3098c15f401180c6022c05e80b9066a27a469986852c5635c46a58d0d1ac610ec2f780111a76014469f80cd02b211cca2e94f482b334346b1850d0a1635b42da8d6680a3022c6868d63087611fc0d08d371ada1434ac788a0802302f44f483350d0a35c405c8d332c56352c6868d630bde014402493bb0021014604585c50b8e00f40ac89e6802327a405e8335017234ccb158d4b0d0a35c46868d630bde0124045864f0d7217142e38d3f002200ec0a180511aaa0e7452c837f1ab2069403c823f153605662e88d4680a327a405e8335017234ccb158d4b0d0a35c46868d630bde022c2e285c72836351c2e88051034a2a6a028c6ab0c8e193c35c85c50b8e35641cf8a591536069c39d83ab169d004605e89e91a7e0cd405c8d332c56352c3428d711a1a358c2f7804901161aac323864f0d7217142e3818d2836351c2e8801113ce2ebc9128d59073e296454d81a7023a1cec4028bd8802327a405e8335017234ccb158d4b1a8e071404586851ae2174469b80c71a1a358c2f7843b00a2018c01b85c50b8e01ec008874b1536208c3c981a72aa211cc0ac85911ad927a62e583350b8e535405c950913d2367c6868d9b01160cd43428da70b9617149f38d810ba2171c6c285ef19fe1a143828da693d302e4a848d0d1b36022c19a86851b4e172c2e293e71b02174401c85c7196a35dc6948d850bde27a493b94151b1a0c7c5ec4cb5811602e4a848d0d1b3610ec19a86851b4e172c2e293e71b02174401c80630d56171c025814724ee01e46c682391b0a17bc65a8d4f0b6a49244108da3019e165c2394d4f838a018c03087b90f5a218c105953706a61872694c04d043649dca0a415b810648940ad80b09a1b171c2e48478975f06940584207840e043219acbaf2a120cd267dc0c728913366242925493e7122c385823513e5327e124940a98ef08d476b48b3809622ca5e6c6c92e99036620f80d8977b107c92b4baf818202f46a74b0f8a161d7a586c047008a3a6a229c4531e4d2b8e09e8ed293ff088491992c293e34a64a9649d99e7a54947974897819a225a045d3930115248e12491ea900f0a7ca54480587c6033a3e8c12f15c51dde0ad89228a131adc351932e88a73ccc2858dfe882f3d04793850d1bfd0eae1f280ce8197535c06585070a1237da065cf230a1a37ea064c04b01b60322045ce4508a63c6c1d58e1d082e365c0458dc5017205ec0bc8ee91abe032c03e89ff0b331dc404d43ab875616d458686b70c9a05442b884171b2e3c5c35586470c82171c2e486a31e36153c72287330e3a033c4f880b927ea1ddc40392910b31114e2da83aa882f2c3435b864d0092022c6e28baf0ae238741d58f170d56191c32086a30b6a1ccc38e8f1b019e153c3948eff082e37cc0d28a96882f0eac7228049011637145d78e1d0b6a3c6c01d80cd177a53d499c878501821e5475781bb24ee1f421d5c08b1b8a00ec2e585c91e2a391409f8bcd1c3a27640c28ee9075637cc0668b0f193e043c06080b90f0a3abc6cb87950092020c0dd802f080e105c07b80f924b63b221d5cbcd011637144ec8185295e3ba47228e1d161a1adc32685711e2a04fc35184f71e2e00ec02580d3240a489416e80831686365c05c81b90f2e201422981a91dfe10741bf83aa88a7391405c8bcd1c3a3c5409f81b90f2a1dbc9fa8f1b2b5a129c22949d9979a39140458dc50076357c05e8c9f1be6034c4ec808b1b8a2f3458686a30d6e13dc7228d5f017a327c6f992050c9a19042b8944b1e2e31dc2dc4c9f979a38747228f15161e4ce263bc1a716852f3678a8e45027e022c6e2847f02f605e46cb8ee91abe02e4065807d01364a1c3cb9462968729ec5468577152d2c3e281850b08a52c360458dc502fa06240c38e1d1dd239146af80cb2a224a1c3cb841d0375281e05e933892431aac35b804b009e14aa484c0492749232e20f95329167034c91247d188463b223c0c64129a511fe0248bae88a73c440eec5c70b9211fa065c26304da09a473982971d5d03262e585c90072232a045c08b01ce1ae435180c906222c047578ec9084239140658e1d018e022c76480c905ba039c35c86a3062204e4076877b0f2e2c049578eae8193032c70e80c701163b2409c80c901da1dec3cb8e4503ba3abc1d9c41f255d0776722808b1d92108c04580cb1c3a031c7648139019203b43c087f503ba281a0fdc07f017e026a064c0cb1c3a022c76481dd0272039c01985c50b8e172c2e482e505c639cc7748b0129d207ec1458eaf1e3e098c6af80bf2a1e03243b440cb9c8a022c764813901ce032c06080bd01723abc6af8d97160200e40bf804903424eeca868f1b1be62ef457140cb81163b2421180ca83bb08d41188b0e8197022c76481390382) (ReplayFast.packedGroup 6 0x11be05c89f0801b1dd440f80ab001a11ba443c13905ca0d6a17ac43b0902116a10ac6bd05ea50e42ee94fb0cee08520e9c23b03a521e6276876b8296152a2f8c5f10da321e42544565827a572227ec2a1053e44b2228cfe51fc60a747f8438999aa076c364865b05ba098c4e382c504a20e9c1c48a79100a5d34463821910d221cc09c823118a6472c3e1838b0a2209c4063942f284e1dfc3b5957f08a2119427e83c719bd13f6888949523150e2666f860d074e335466e95230cc219dc34382ab0e0e4f6210cc6c9074e094440288c708125112087c2c306a61e8203ac19b2b3d01ce01a93da80db04d4087403fa3e6544201ecfd121560a7c85a403ba9aa0d2201cc01300964ad200cc013235d005e33c91b2802b3f3c15190a88027004c068803b007a4b4c1c4891d12ce005c4a8803923521ffc43d806d141a004c00c89ed002a1bc44fd95ff140500561c4806d141a00544c5931f24920e2400a898b00260f042b24039871200fc01d801301a20e84b8286bb002e280c4a592d5138500562038389002e01b450680150025005e1c4806d141a5b844704015940619e406886d112961abc35d84fd1385004e1c48943071201b45068075002601cc1bd8389002a005c01e803f123a262c01c89ed0cbe34fc2f485eb043227ec306869f0d4e4b244848349068a30f4a4140398712280c009898b06b2249c48e807500e60dec01c89670e26552412987ff134626c432c96a480730e2448e898b0072240c33192be8e6f0b14aa494f9134900e601e8263055e076cb2790fe8027004c1d88039110e5c7433c91b311a100e61c4891d0072004c1d0838914060e240368a0d0dc60d4c1c4896707c21cdc4fd86f1263e238201cc3891285004e03a8073110e5c741bb8679007600e400a80132366352c219818d07da05da443c38900da2832152c25305490d2e168834a8f431b249d94725840a17d223fc6610cf21a1a1c4c58b19ca11fc039803d00ea4efcaf7837b2c9e0e2448889171232242c47383590cb60ea40ed910b21fe0ef4208974312190e262c58ce52bde593c03a8073277e0dec23f803b071225fc4f5893911f60d641578cff205a44ec26c95a913710e261c493bf00da251c37f89350b165c3cad4869f125a172449543898b163394036807300ea0e244c886ff12f65c3cad4869f12ea17244b643898b163394af7964f00ea01cc9df837b0712162caf7806d120e1bfc47b970f2b521a7c47988f10b9315dcb7f4389807a0abc1d481db0eae4b3488090ff077a1c1c4b2406d80da101c39e838908fe17242c593bf2bde593c48c893d13d623fc15781db1ac51726036873d13390efe32d888687134c74036c06d11da0e2439289d4871323b44d889a300da2ebc4f68659124e262c48e8039007a165c1df8903113622646af83a10712259a1dfc8ed1362268c493891d0ce6262c387824f2cae230465e83e707ca23844a8925112cd01b647689c300da23b44d1848f136101b6476892713462474339898b0e1e00e401e806d0cb21724481889b1132357c1d083bf12ce48544a145c991da268c03684550cb2249c48e867313161c3c127876310ca46e44a185c91a8e252c501406d91da268c48e806d1206093c32e87a080db23b401e898b007201b23d0c03f11da27b432f803d0bd2183469f89fb14061b74493891d0ce61c3c3d083750ea621dc2f892e908ce25444b889df1a52275445a89b09a5323b490688e092e323b449389a3123a19cc4c5870f242e221447081510b260fbcb3e89d4924f16f42df89ed1a7e27ea476cd2912da11fc694897f075623b432d8911049e16f4330870f00e601d4ad4897512e21154247972d10d220948dc892701a21c742ba84a09ac700f401f910300723dd424f858b2209357e1f3895107ca56944b34d5981a2470a036c3c5113500660368015002600645d7963e9aab0ec49e24d3f8cbe34fa6a5c03b007216040cb4d47807600f406883ad238534fe01e803f264d34ee1618b8a9a6f12c40844d33876210d2694c58b19c933fe01c803d007e44347c782672269339601d8039078e065a2e4c2c90b9132d62c48196975f00f401f86d30cbe17aa5c5c5bd253909a6134910689fb00ec01f84ff237613f25a7d09d05ce431254dc69f0d5a13fa4f4d0e921ed279e1ac903a929725440f489669213252c23f895091af01f405b85991f3d221e2de888b0f7a4bea422c4790a5d201653c83a72ea11e4e37d80d10592229a39dc45523711c962c4803b007e150c27c45c986c6221a23fc6cd27190eae2c595ee872323642cb88d686ff51fc19ad4212a850ace14f82b285ab04c4a3341dda40a139427786bc838b0b5407241a18462525a0adc6592939017e008805f1bb905665d4873d16ed03e635586470e66033c045844b1e0a1ca4a818f3880bf00440ac805f0b96171407c93e70116112c34294a5030a190435181870e4a171cb158d0d12ba340207cc15900be00440c28e37017635f40d080f902b653a4ad7415b8c82193c14993fe80bf056401c80110116112c35b86a300be05fc0c08daf1ca213fc26c81c51c6e02ec6be804902b507160088e3f1b5e0564045844b0d7217142e586a327ce38bc18981c480bf07740ac80390022017c045844b0d6e1ae42e285cb01ca06846d78d7d018a02ec71b93e70d0a34a471794a51c66)))) (q (q (ReplayFast.packedGroup 6 0x2382742c0d105fa1af2278c5e309e2119273dc281014139ce739913b0456443a739c22d0462441272fce5f1ce608cc11291269ce7397c88f8229227d397e11382350462448a722c3332eb538aea2b82f49c3b04f4a4f4dffa72200ba66ac2d119a937ee37b852a8bd70d4c10285ea900b0b141d388052e9e231a005c29f0015238628988e0801b129c0064df7884610948164c25984a026a6ebc4a71bad11a623484a89be712cc99684269bc7012403c4dd7816e00320e6c1cd03e903c609c82e501e137162ef95b92aad1e1e02187869b4704fc94b4d9f8bbe287435e84bd13c9366e024814d1131365e0e585f90bbe479cab382829b1b151c4fd4d8987a607626c2c1db25f64b2c65c4d81a37a57c257fc5df29292bf6026823d00f1073e16d963d08be073a57dc13d11952bbe36391c12c212b9e128978484db12cc2588ae684d31b1c3658ba284cb3e6c134826504da3e1a134c2691ef921be3d0886f23712ba613685d1143d0e265c88aef0712303a569c037006a00c47bb45eb8dd20c8a0e7c1cf0bd50b6e015802d05b518862e884890c412b162488552943f287c569938f15f92ae64b88854943f287c57f873d15f5287e6c28afb143e2b14af68ab903d236045744a1f943e0fe491e4bbd84622ef26c2c5a7143d3606ad48afc9afb1af49c984f69aef524442b4219858a08621ccc1510b1635c20b6c2d902da0e626b8c7210e461a9c9ee4d67848609241884d63890e116a6afc2c51715352e31197289a8f0bfc0fa49f9853a103ca5449f584ce54424f2c44108c5276e22f84610da613ea4dec031017e4952318c6310c5a5d124ccc43116220f8c58c478985920c32103c033026e03043a7400b844a1e243b980a90012002c1034983816e4a64319494b87ca4f7a49dc23f061919ae33591c491fb18fc39948cf846e5a62456d55d0141084e10986252de9209e36094870e191e7e2fe91d48e731c4496746cd806200d47bc8f7b0a163d82345c3f90cd319e42d387388b1b00dc2c691888ccb0f74084458585864e6a252c1bf11121e7a1e7c2c512950f364fc84a513b616141e6975f13050f361e6893b0cca0f3a1e6c9f9094a276c2c283cd2e790f3e4fc84a513b616141e694d113ca233c4568a59006a00dc01982c507460ba43ef92b723725c6447e43cd919e12944ed89f9115a29642c28035006e00cc1d083cd079e24ec47e82c50cca0ba43ef92b7237219a2332c35913e912962528665137a15dc4cc4665894a15d44fc954d13f219941e6893a8ccb12942ba89f90cca1b243344665874227e401a80330cca0bc416283bd14b11996252857513f21f7c95b86650cd34d044f2466593f200dc8dc83cf11f9129625289988b1b00c401b80331f46061482444a58b1a2964334893b058a27e4018803709221b34252882710ca20e43ee868b1a8e27943328d4b0d96482c4de4d4b93f200d4019968d05e226f41d092729a8f00d401b86c90bad1a2e018803709221b3425288270fba21942c68a590cd224ec16289f9006a00cc34584b10bae0bc44de89e5074248ba366c9f90cae196432e89e511fa1b34a93466993f20f346a3458d933227e42c68669137a0ef401880351272473c4f2458d93f20ef4018803711fa352c49d858d137a12c4365968d107620a44cc84910cba12922c6c9f9006200dc2c6927329a2195c4cc89e509221294a4c91b89a9727e41de8d4793f226640188035239e3b0c4f28939137934fe17892e304e134a618f93e28eef1bac236866d0b22124c25991e90951004e00987769167004c4594cff8026378a0b2c01302c9184e009861282df004c0b74cfb80264d4a456c013115914de009853683e7004c0f9475180261d4225dc013097522ee00988ba99cb004cb0c4cdd80264e9a66ac0132d85314e00996c0979b004cb334bb180265a6a5d7c0132c392c4e009960e961f004cafe42cf80260b3a506c01324ed280e009934e93f7004cae049f1802652da4f6c01326d127ae009936693bf004c914456180261582264c013099127560099308938f004c91349c3802646aa4dcc01324e914b6009852c9363004c91249a5802647724d1c01323bd267600991d6805f004c0174991826a2c3a4c5cb1307ce0f945d8497f8126126a4bdc6b72756022a03cc01300f125d6aa981ef08c925c6388914881b304f406c403f817a00fa159c0bb05650b5606682d492db02f431c438d8dce0e324b3c6592d512596373916e92a31c449e1494b8cb62f32039c04700e520161288804928f0e9c9ec4943883e58124a0c42f2c650ee61ee83b8927b1b0c9d044e18d8e138249cc65926a924d61f091b692130e9c484492d8cb2590a076c12f01d924ae06896dc924f03449be491d81a24dba186c0d106190c4e0688312861f034418746d981a21b6248cc0d12871245e35086a30d4a1a7c277953092230aec1d79606921b1bb4b00490b8e1e2502463c6c9118d2426364974a920f190ca8949038e225a8a47fc65f2bd523ee36293c081af034406b48f786123b2a465c231119503b606280ec91e717fc23d48f181a25502006c12f018a1434006950691db004c32795e291cf44a4460443187be10c2470c33b0d790c460688310800b04f48d6835f000a507c3f648d1827e06e244dc62525b92266009950a903f143499c4073890a01ca3bac0b919f5) (ReplayFast.packedGroup 6 0x22728d6c3eb24a5441e1f291071145451e4a591bd228d46ae21092f2801702ec00550139d3621f480951a185765df2851c287057d27c64f88570a02b433c80a82e5214535f635186b90d6e35f2820c43d2aad26764d0904113393e8e35c8297062502460488fa2945328a45374a27944e28c28cdc62700f10e4ea3a839304be0394017516fa2de290a1dcc3b9133229c28cac2c9061d462e241848b2329380606591011c0146262448481234145e616e8b4f1cf739ec14080252bbd453633f914c9ea3020403f8f50a2df288c1d38a5c8b3301f42cc515384b230a283bc13520ed453e11a9452a0ef05048294fe1827a04c483b46a985420a747f043478d521ad41a3514d8d060aec456514b826206da8a4c13f026242128a3c3e5240145069ff81aca27b0344a4640ab817202aa899c13320ad44c632a955d0d2d44b63428438895712ac688436986d60da403c512997fe32840538bc2a23f523c52e4fc99f922a92876c5bd0e260b14b2291b89ae3057c6b8508da0b243b428590f0913b0b141d1889c9abf1c4c6af4a2d820a0062514ca5d0746290a310c22f0c41289e5168a2703d228a27fcd11f27a93f2652e80a714993f165ab928b185d250e4a180c124f53df67be829d05423f127becfc9053e42325aac3eb036105de5aa848909023fe206dc1771f72036c7be5127890a12248cd51238cee18943014f859f0a42fc05f8f709f0b030405e8f84950b33e45428cfca243022c24484811e5d447e3fe87dd2cf544466888c2f02162f9a886c6c50d862e3a871c0cd264520de41b90e2956f12c490c4a13956e0e141288a1285730ae403c510ba5e244f421190c0a2130f641ef8a288ccb1ba43325107a37a252a3b8c2c50dca0f944a591bd156d1a56338865d04a2522c34a92690d224c4a319d59b0ee218ca882cfe52cf1181630288449d2326649108e90a09f3edc14f904ea20720642395101819a53d20d0c41f034143fe271936095df15dc5774887845a221a159c2250565411e111941c984f13046134f7b84623dea74dc1371d3537161218dc4a047088cae94d478482351a476c6b911d93fde32c9388979b0edc5e64201826a0802629c02918a5132e01984ca8be319b42f84cd387b6334a7aed02304ce3d727fac785114139be7378f649fe7011c0208ff699c344ec17291049983090c0ea4cb1a6c2560c2974be58d3e5bb2006c48500192d567fa84851fe5262e4c58b55185a0f845f24b5593162d52656ccc1196216542c98cac996332c42cb8ce0a08307bc6345021abf6100a1a0c1b3068206ba170d04720820b8481047f980661fe2877c2412b1543ae87b90eb093e3dca47ec7210e461a7c47e50c5a2b643147c24eff980e0e8c5c344199dfe1062874c6f507f942de2c4818e9e1b03b48344ec59d8a3c3220cc419216d1df6253877ca18b45048828ae9229938762408e1c9ef30bf4121943a851b3de414645e1839a178432a50abac26133a854c441099d40b68548d2920153de67bc902d05c24072762c0c11d893b0e9df95ef1d86041220cc41d083242d2398c7310ca9427e2119256a13b1e5c0dd506f884a41266288c390aee319227ec24326a1114627e84512092451a833c413084644ca17cc2f926a1002e099800aa0c3066c9e7505f810a02823e8c50d0fa137fe9a2816d1bfd412615191208daf1b5c62849b18d721adc4d8503b81a65e2a7bcc28d05ce0b8c87f4351aa1a2da2005c31f001504360dc87970ef61e543c280c5021a03b4abe83511ef13b260218ec8a05f01bc2a542cd859a0c42812c0770a95407e0a38e92850f0a1c970500f848e378a27ec4fd08a13f3614e82a11f993d2e09e91fe8533190432782989e3712fcb0b8458851309dc1448654949f3c6c7a546018e2e59bcb5591e50c01291e128950487730ee452383d9149d309e3698c2698d31b4ca354c5787460e9c56a428da20244c4172902e84f70a3413d477798d2315c621877718bd401e2539418a00b00cc09b9256969f2d3c804900d05c2403a7f8d37b23ea557a7f2c18f050a06427f1c2e51d113f3e52c8c13180e1ddc60d4177804a05da764c0471d913d2e7a58ffd026640327e1c221043a397a7e0cfb909353efe019803500623d5a7dcc0272cc925ee351897a9f4709840bbc02902ed26c607289b0931b53044c683149eef010c7bb4f1b826e3c6a7cfc131252a06da7cdc14d2ad53e1e7c3914f0902454a7c3c489090a452a7bed5bf005d3dee116823522113de68bc822f22193dde023804520cd3dd63d381e08473013411c80789ec33d8482f82e720dd2d3e5a782e305ca427a7b4cf69208608bc80f4f69845a08d48124f6185c60b948304f4d80823f027a5c139026e04bc8294f41829a08ec1bc4f3d89fe570c03c4f0d9e1a3f3c05b8f689e3f04c44c14f1b827a04c48024f17847e09141884f159f723f0c0398fbe9e2303d4039877e9e1b02f405c8f4c9dff106c85b487d826e21f2774c13928e20d82769c023024d3b2e0a28eca859f01341674ecb866e049a764c0411f7d3b1605d80bf1e953b0e01180a08b331664abc4eaf826e5a3c07a499180862642167c2cf005e072c189487d827604bc82b40ab90fa02aa74dc131027e401a66cc04719b13a5e06080bf1ed53a4e06d81269d2326645994e89827251cc07a434186825772470c1dd01a2)) (q (ReplayFast.packedGroup 6 0x1aac39986b70d721a8c2b988b31c9a395c72d8705195903e632086a300be1c7c2db85b306a21a14ad686470a121aac39980cf01f216040c68013052e2c045d08b68852f33fc28480cf048a0a5c03c951d125610041dc886c81f31904351805f0e3e16dc1a88509030226c202fc5b70b660d443428d0d1e1224bc07c858b00bd03e6a0d927b0a12022c22585c5080e10ac21780f929d627fc66888b32949017e1a8941b0d0a191c2db85b32b5a343435587330b02060c02f94eb195a373202fc92f1e1249ec28486470d561ccc067808b006e0914b1580392586017c3a787851c022e8461f43518c8e1aac2d98733019e16dc35b864f0d72190435183510d0e503474f91432b5a090c265871f15d20a4c21c830d0ae60e7461f8e671ded132e0c483518b6616dc04580370c8e1ae42e286410a1249ec343940d1d3e450c9308d0d2b5a08846b382431e122c346c88d430eba1e64265843906a1132e2db8d0d1e1249ec0c181c10995364632386ab0e66033c35b86b90d4606042b9818b08722da214bc08b0d561adc35c86b10b8e1a8c7d182972d760dcc7338e6b0a5211ec18b8ef11b7e3bb49158dec9743022c2e2873d1942341422a8cda89971ae418894db099526c635c85c50b964f9c1898cff13624ffc7338d9093631ae42e285cb27ce0c4c04f89b12d762e826c8c08b1c7e3bc46df8e151b22370626b87749b27022c2258f051c82370470c87751b252e86a868ba09167022c01b801124ad0256326864f1166575404a4e2f848a10bc9fb40cb819626525d0c08b0b8a2e3c5c08455174126462698990936f26dc0454de9a2423a346f48e3b1c6638ba735c08b1cd6174477d4e8d9d4a08d41148e8c9d4b3b8c1138ea49c6f10746578ef69c4f108c76b4dbb826e04f46dd4e09923e27f4152895296d31ae4188808b0b8a2da461f92809ba732bca6f4ae98d7201dc121830d1d5124beb158b0c899714247268daf1c1249dc49784ca85330a6404585c515d1350e0088e37017e350a6e6cdd31c4d26de26984d91b99265604585c5132a26dc22a89cc9ba7022c79c92ad1ba53c26791808a9d530354358810502fa35f2733d40728025012500ca01207521b6045844b1e123c144364e639d52398c1158e6695c744c45718e4ca08b17142e594e90792411293dd5172a3549de045844b298d477e045844b0b8a171c4ae94a51a01476e121830c95d338bc71f8d4315d2396a749d2831d264a8a898c141027e38ea700ce571c02389a754ce631d51273e1458d4684f709ec8984987850252aa4c2c981130e183c4c245ef8bde273a8eac071228538ce7198ddd00be022c01b94f10eb61ee44ae90469bd337a471d81331bb937a6098813d1bd1467676486cd24a93f267e48aa68d2f477c60642cd8d2e0b3413051718c8a074410f5057827a415a8b4c52d09f5458e38c91da8e631c6c1ca8730a0af04cc0a09056a27f5d9cb875139a2661c248b451338e0e1c148b150e1a1c21c72894c7050e1245c2818c23d20613c8e24084871e45412e8948ca49fc341dc7f09133219940fe37d83489bff40fc384904a82e337fc0b8802ea25f44fc3829138a07f40fc382904297732ee44164c7398e60e5a3e9d63118ea2ddc1a98bba8567089414f82b304121ed43e95119857a12ea7fdcffb2301412e383904a843f087c10b50f99f3a45141339118a10f129c9fa421f9136087a7fdcffb22b2421c005912e93d34d5c4f48a1ea1632d5c8ea8b24a15f00cc0188f5897731b743748bb8a0c712f4295505b845608c411290f89d370524831487d9d3621f2147c27d051e195282cc69f0d4a14a2100c0430401404e240848323393ff67ea90af20b2433c00590be9faf416c86090d12162002c7eb487d90fa404c09a8ffca4eb099c0ef526784820dda83bc13f20ed3fae116822f1fd547ce5b58b790b2a2dba332c4b10cc9287650e839c878747cc1e14b1596822c540f48b24a4bf12fc27d525383b6196c13851c18dda19bc8e05245858e0c8a55ccab924bd1c3637088b5267a1c32402c805288948ce4e19500a45f488463c4c558e7a321a61fcc3f18a9214e2598852987f16542c98c3e98ab3154620522988264302913d63918f147262df866f0e712f46674835317a514f63738bd087b716fc1618205069e0f6c29e51c1840a0f6c161834f2c491a4e63a8ce9175232fc5a98d0b17c658c48e04691849e124c38886910d261a648da97a88d23124c38892450212215c34891c8a44b1cf465f522196620f9c5dd426f855e093c1374bd18dd22f42402c3d31009227637383d9113a32f21c3c3871979227644e88bca43316f49e552178b2a1a5290ac6e70b2607622e9cce90ba6331a906c7950ac947fe1648310a3eb47746524e93a50a3f124ccc1b51d2606ca218c14528f90f0e21883c313312f4636e8bd0a3e70f644cc51e9abfe29628f2cb5b014e2ea28efccdb014e2f2a86ac73d17c51b5e36b8c74927b115486a883d1279477661c873d1941475e38982c50d964fea8eacb15014e2d4a246c48d197d4716155977c967f105459f51c392a2223a8e0c2c30be946f6163939aa3771b4cb9451b789661b842c8846d248a37cc42b887b0e0a22d22fac6ef040a0f6c93385f4913b12bc44e45f188da17c28b5c7050e0e45aa6bec6ab1af946be016897e90a7124c429489d8d96) (q (ReplayFast.packedGroup 6 0xa1e00782868bc3003c2f048a7801e51f2436c00f11c121260078d968f27003c6cf4787801e22b2141c00f0505085600782148f03003ca1941dd801e0772399c00f0f251c7e00788a68d7b003c62946b9801e56fa057c00f015d1ade00795d88d63003c98646ab801e2472195c00f06551a8e00795308ccb003ca5f4655801e5312327c00f28f51936007952a8c8f003c9e340d7801e035a28dc00f0a35190600791e08c63003c32a462f801e1af2310c21300f1187e1b6836f00f116161a985848bdf336c65f866517c510ee21d84728bd72a8c5498a83236e2a9229fc8670a7d172e0a289a4875b0eb449345c798ea2eec0858bf482e34d140b84417882e29922e2caa728b62a922ddca930b262a5a2cccbe119f115ce894916b233115ae8999139231d142648882bb075e096450e843886330c6468742cf859e095a265c3632329114e688965919bd105e536853314cd087e8fc821e880327c467543b9933a560a1a8c6c921d9032616180c8865b40e48b84299816e166214bc42520cd0a5604496528523121c8c4421b875e454a0e9c32d03a5043609b810c839f1b1c7fb41658b163b0a07cc291218903c635381ce800b011400240cf81a22f32065c1310f0d03261f385ea812b18bc3184093844a27e2045c02d21a5017e0498fc0807716446f94013845a03c2008d1030e9d003e00780110b6a025401d86470d561ccc067864d0d6e4bb402f856b0f02022c009849f019232bc6b640c9801e00448ea86410c8e013c32685b50d0e025402f86b70d564bb4817897b0e66033c2b58781009a006c2e285c70b9602849f381852342477c71b8984812b013c02486b70d564bb48ea804b1c0a369c79792ab1e8d00ee35b86ab25da4754027804d0096017c2e38f451d423c9c20b85ee80234754027804b00be022c35885c50d4624846be8011132a276401d84552e1e27ba01dc01d0036171458989c10c1e26ea009c5c50b8e267c4cd860f132d0046027804b23aa1ac402f8d7d124226544ec804d0b8e267c4cd80950a664fc2007c05f0f02191c32085c70b96004c00780111cb61a1c6868a0d29aa257471d87071a150046007864700261aac2da8733019e193435b805f0ad619043438d0d141a24bc00885430a9226e4afc8dd3187e032a008c00f0026032468691210c82191c343892f141a1aac2da8733019e193435b805f0ad600444dc83508023004404580370d561ae42e385cb025a051c01d821b1d1a2e8492b400f8192191c00986ab0b6a1ccc067864d0d6e017c2b58ebd29fa450ca068077048634340078e572eaa1aac2da864d0d6e017c2b5808b0a9641242979359240a36bca6d84d9171d003e93080131d7a343458691430486503432394fd01921aac2da8733019e193435b805f0ad6003c2a18caf019700440458f2b1d02387476f400f8022498458691430486088403b8ebd281a53f432686b700be15ac32386ab0e664be404580370b76152c20090490a5e0f049028dbb24ae07042408e771d9e003c6e440c98c8e004c02f808b006e19042e385cb1ca200446868f27008e12040648f450d0e2834a6a8ed71d423a3409e87070c3d0326045805f1a1a3c9c24080471ca200dc75e94fd1d6e2bec76b40958b8a171c64140138d62017c6be8d0d02ca004c8e8809516860a5a04ac05f002647440b28d0d012a1ac402f8d7d23a22d0a04ac05f02ca3c240458f331ba2135c04a8cff0322065cb8f80c90186114c8ec409580be3ccc0458dd109ae3c9c0238e51002249ec01b86470c820a643438f4528361c143108e7e8027017c0b285b91a1a1ac46be86ab0c8e1adc35c86410196004c2d7852b02862804902807905ba08841b280f9012a1004186823f0d0d02560bd8185012903e6784805f011600dc7288f271e663b5c7138011008e1c247a540138196033c02f81651a1a1ac46be86470b8a19042e58013052e0ee40c984010d0e5dbc9f38ae31742412414a92c301f2477a200c68529fa44b420c90488773017c2dc8d0d0d6235f43238641030a0ee43438e2f28362b8c04a94151742086c96180f91bd10ee60c2805f0b723434784808b006e1aac35c868529fa4984822940d1a862b8c7319305161a22cc5008e4d1c9226446ee42979e12017c04580370b8a171c7288f271e660044023813f251e088431491eb18ee3d12065c0cf00be05942dc8d0d0d561adc14b85af0a0614ac06581910192065a065c0cb136e49ec358805f1afa191c32082990d0e506c5d09049052a36cc4a0842b258653ac52580f91c81032e358805f1afa022c7288f331ba22e840654297819e017c0b285b91a1a1ac46be86470c82004c0c88297136e0a643439105077206a44768d93174241246d9894129d6262a1dcc1ad08560d465d09048853349ec784868529fa4984822940d1cc62c344598e4d1b5e38eca6d87091dd10a5e358805f1afa022c7288f331ba238940088ba109ae3fc2065c4d710920a5a02fc05f009e012c35586b70b1216cc976902f01950a5e04584d7090e0044aac40f99e1224bc459405f81f2017c1a886850c8e1aac2d987330b6e5dbc68695ad15c653ac784892f0b0232b472b8ef71e8e3b7c20e8235116503e60c4805f86a21a142d985b70b8a172c93d8d0d2b5a3c24497805f01f2101c15e82bb03ee27fc14b818111660a6214bd27b0c8e) (ReplayFast.packedGroup 6 0x2cae1f5815f2ed92ca623689fc8a5f013c02584c52d262814297896903d21bec4a94b178092012c85e49d98a862762571c04f009a4c6a292d45926fe13e429286d3134127760c989dd032d1f5e1638ec115c64e6a1c2c2c723521f5c1c24b138b165c3a586c48b2d6d26c64d8830c96171b2cb574a298b3e4b9a4a2c9450746263a266c59f16164b42101ca290b020e842d08cf502c2080c0c884cd2c6e16e2585d0e924792ad6478862e94832d945bb8b0b16b62e545c3841517491c765208ba9161a2d8c389926b09ba162c91b8b99268257bc5ba8b9f156a16f432d82510e3a16942d38b93170a2eac24983d90ce246d465e471d975249ac26e8b9924162e3438e857716fd1c765d4858b0b7214c4af78ab526822e7c32d926b0e3a1afc26e8b9924162e345bf8b11896212449a54b0da4d6488c5d44b098a922fca2eac52720b212f42ea934696031b141d4936c95d315d4b87464f8c9e14649c54ae38c1a471256dc3d326b92796369802f08ba41ea17ec5df05fa238435b89e495630c24a6046a381a6049caee86a294ef38ac077491d8cfe247253ac303298129b61d48a2290db011498c433b829654e49e791ed067621b2533d47927e927dea2e91008b3756ac2cd49f1863e04c49fc49bf808e00dc240928e8d47144c351494f987e319c2c88c5c92635774498494d805a574249fd2c701a6588c19c832f122e24c6289862e924b1e1c32f95e08a53046c37d85450a5123f616c81632669157e5ae8b9101322eaa1c0cb772b52162c5b6838125b61bfc2d388fd26be5b845b88b6f16120e844928b7316b216f4363871109622d7c37691a9058e47321c0c4dd16f21c3c5b6858b16de12c4330970f0e464d04af78b750d7e2dac8f9892516e22ac436e867109262d7c2de865b21b609443a988912942157c46083810e5924961de83b716ed246e2c18a02922b135429d47c9881e0a844b543f187e61f241f683f108565b144ae47c988561f2421682bd07e223ac196807901fe14da475c5491371237659d91f71689193e32792a691a70cb42dc47c987e60fb4469842d08560fcc1f883d30f92253c4a991cf129a0aec492974711d51f263c588dd0f92247c48d81e9247e245246ec9f713fa07a491f89be8f93094c102866f13e21f2490e88e511be473caff88dc924b29dc3309273126224940f4893e93e310cc21c83d325bd276602592f693830ea4b0192e30f4126c60c4831082eb05d49194967a412259a34ac3a707ca1a52320c62325725304ace439ba0420e6a00bcc8f002e324c648873d271e30d200bc01714e90f2e37892d0802f005c1e5412b8256037432043cb991e1a2c5fd85a7186a5b849af8bc1166e32341aa893507462df41d28adb079632421e1ce91176a0f0a14bc2971362103420890b493630a5c863842121711ace15c83bb2c0e090c03c46a18cea0efa195c32b06e513ee35086b309f5267e4e08b2887870f0c4f88e90802b3f3400a48a98a8e26e2265c3c109951a4635383448bd711b401d44b987b226c2218c6710d210f7633694a0865b0cb4218899f07ba0cb461e85810b12162c2ba85b3247a17ac25c8ccc8bd716042c4858b0aea17ac4ec83f90ba6292c53385331f9e07a45e3859121e6108c20e842522fe4634454915694cf2f8c65f8d0b185610545a945eb8bd62a5a525cbd719f207a460d499f87ba0cb42d9899f0d5e492250ec0d12c2926ee6258cc9198a2f246538b3f1811267e1e0861f26b2267c1874641a58e52cc18745ef8cc619021eec32d07ba10c62d9935e87bb30f42c085890b1615d421885b3249248f436d83db152e0f7425cccc71956335c8db8cda87b70f4c1b989d907f21a4c58a963125fe174c88693fd09722f2c5c783db19ad12e62998fcf1da243340f4841d23ae2d6a218c6790b12162c8d985b3270a25721eeca4d09621c445378a93148628cc55186ef0d960f6a196c58b07ba2a9c2c5858107ba33f4652849117ce162466f92f90aea17bc0688d11095610c40af960d10b60edc165882d160e09341968b570cba330c66986751a1e12e466e8d09127a33b22f7c58b07ba2f9c2c48cdf1a2212ac218809887bb28742c4858b07ba314439e8cda87bb28742c583dd21aa2eea1eeca4b143a16242c5857509620f744dd873d0bdd0f761ee9220949728742c0858b0b3128762c4858b143a2a342c5858908621a5a50ec58b143a29342c58a1d149624ac53d8a33132f1ba43398996949728742c0858b152d28762c0858b0b1215d42188a85091a12c474981090dba4e5a4ffc2bb27ad27e630f83ad26b2267e07e89b888630ec438d815f07d6267c64e839b0866169435386af011a10c40d649f1962e0f5459349ef8cea486210dc21b030214224ecc68b0dad270658c8b1103d22cba4ddcbbb2732311a4dbc3a70d2926c61f28b2a933f057c5aa83b107d6471c8d696ca933b0edc493499b8dc64f324cbc3e703b10256258809503b1265632c865d143d26466c0866a92f71cf460c495d94ba2a9454681e9149917c637585f092830aecb0d4621898a1beca58852908f2046c310492f8b7e094c8ae492b8b2a2a0a007c00f22c51cc600787309243003ca32428f801e0a3a218c00f0861247600790a291db003cab948e1801e3a12459c00f22990a260078288915b003c89e427b801e09ea06dc00f01b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e444ab88572c2220ec27085cd04d22554b488783109e1154258857709b6122c213959292af2e4432c857708aa1244b7d4955896215dc22a84e10276136a4a9c251058a115439d8d8510de21a420497028abb12c412882c512120e2c3ff8801256e1d4c8dc84d90ab9084610881d49293312437f8c408b6316c419649458c1a55d249bc1030b1203442cf8f1a926724cc58e95a9164924ce4998b27164a24dc58f92db0b162c84b87869f0b922c6a49bc933164e1bfc5924933964a162c4998b230e7a2c62499d75f16491b562d288d287af0df4b6783d68c8f44241eb4299894e0a62198c3310f1117d6b34819287af28ac538434985a2191c1a481cb06f10e9637d88ac854b0a944998c32854b24dc33c8b350daa32142fa8bf907ae0a9456c83a5177e1f5c1aa8c86874b19e44a242a58bea2fe449b8679166a1b5464282af074a0a945df8945adc629ca2fac9370daa321459a88a5177e17d456c82af049e47045bd94bb191117d649b88a5177e17d45bd936b07f229ca2fac937187a320459a86d5190a0b0c1a785f518f524de62a8c8a8dab1b54645893318aa30ca499d38f191124a6a6096608b5b333466585ad1246333c39e83c71895248e666973b0b1633322d6c5ad150d247e2d388d28b5b19e4b7185ad2366169c91e935f07f226ea48ec3f524e1246e1f781212675044e09892b10225244e0a3804a921f0e9c88348eb88ba00ba00dc01b11d5234e00d88d2920f006c48d48f9803627920bac01b02e91ace00d86b28c3f006c30f48a9803622a2310c01b0c410cb600d832c91eb006c4fc4171803605c2477c01b22d10e4e00d839291d3006c8cd440180361002472c01b2edd0da600d836881b7006c06d42b980360ae246fc01b1b19236e00d8c9e9133006c44c48d98036248a309c01b0c2505be00d816e91ab006c67d41f3803607ca3a8c01b0ea122ee00d88ba90a7006c483478b803633922c3c01b19a9033e00d80ce8ac3006c5d8455b80362eba2acc01b161d14be00d8a0c8a5b006c50144c9803627ea25ac01b13d9126e00d89ea88c7006c4ef4413803615821edc01b28150f3e00d84c88723006c4ea43798036271a03cc01b138501c600d89b880df006c296404f803647aa017c01b005d012e00d80788093415c83b90cc804311b4895401f8cf218c200ec57f21c1006e025801f123e33c400e804b136a007c00d8b3f197a23044198021134e123c25483cf11ca2b8c59580488097161c00d401d8036161c00e89d68043007400f8413003e00842cb89af003a0de2010c58f003a272c58b88d8803b013c025801d0a4e007c03789d90042271450289e30dba26d44d386710b2a07641e9933b11c901be027804b003a149c4ec80210a5e2712026c49b0cc900762d2801c8093254c4b480a71409007600d858711c9006e00f80710b160134024806f003a006c9df95ef020a0dee050818e86f3007c2c78b1707210136ad4837880930de4024804d0aea054400f93bf2bde4d041bd892911de26044ab83a70b7a196c4b982c50ce2291c247896e809301342ba83db0091104e2c9859513590f6e0a8801f0b1e0f6c0b0815f0b4a104c4eb896907b2278c2ac89b488270f6c2d2815f02c2163c026857502a2007c9df95ef2682104c23183df121d118e23189af12c224dc8c888f888c712d4231895b0ab3214c65e4463a7aa4dcc47444139396257c4d6893311ea27342498671058a0e8c2de865b148d0f3e59489b486f701bc00e83bd277e57bc91f8a2c809b007c1bd8463009a16841e7404d88c60dec2d98151003e104c46d815f0b4a26bc4b089cb07b245cc026441388c6007c1e7846306f616d42d98151003e068c0af85a5082622f491685590ab626b2209c01f009e012c3c5895b12be42342098cbc8f17007c027804b07b2465c83f91930e7a142c4e9446386f6054400f88d502c2057c2d2897312fa255c4bc8671122625921edc01f079f1cf446f437b8092162c1bcc01f00e31c9c5a2404d92fa4f549b9893711f251344f14049803e1c9c2dc8b45004356a4231932a803f01344aa837b0f161c5c037801b004201c433c89492dc21a2c2d585a7162e0de424d801f00920aac48e8283291225a44a28e08809319e44a4801f0b561abc03889552dc201bc1bc868b187a0dec3c5977d0c1a18a499489fd12a6247c4c792c91481007e00d80211292169c58b849b247a16ac36d86af00e22554b70806f06f21a2c61e867906f61e2c38b801f04c218c432f81f7009216242db89b107b5012633c801b004225242d38b1709361c5c345801f04c218c432f807112aa0afc2d586ad0d3e5b8403783790092012c0d78c3d06f61e2c8e889e10a62256479e80e702f6040c20c8e67070223bc4c283cf0eed264e2c08a2892ab19e48d9894986f62392231c06f0b6a2cba1bdc58b0dfe4b6c3c58717003600840388679271e1984b9d849b0c6218a448e939e809b01bc00e802100e22d544e48a110b164efc9a08587129204142318993009a28241bd854b13cd01362c5806f009a012c038970f14120dec353903f12a92d56ad48a1096231964588458780de00741e3858b277e161caf78a2c967f0f9459f490f87b2243a489c3e512252d16502898f0e7a2842287c5910966143a59fc9691656239259dc8c1166f093c8e44b2fa666152a4aac09912a9) (ReplayFast.packedGroup 6 0x37c19f8ee5066e3afc1a1833d062e34942e185bd05ea18bc45688f1240a39a46de82e503c21e9c3f7840d110d0bd61a1833d1a4a1a9419782f506b723cc775432f95fa38f408b80bd0172354ca0b8d8e85eb03d47778483008e037c19b8ebf05d634942e185bd03ba3b9c42487891cd2481401a8dbd0eb20b947ba41dd81ea3bbc2418047062e0bac2e085bf0b7a00dca97806b0fe6208c40b847308b614cc26b835d1b7a0b7490240df866e3afc19e8d25092a08b411880df1cd23aac0e585f9042a077445b82838286132210ac11b099107761418853088d03d60a380f503ba085474783371d7e0d6c24a421583ba03d46928227044608a417a8ebf1cd23be437d85130a2e0cbc10a42f5844e561475f41dd83ba03d426d41dd862e170c2df82f51d1e082c3dd882303ba170428185150242145c77a8eeb08ea129c6c794172642063217ac2f51c79113e28b8eeb008e0bac19084852b290bd619f8ee503ba0cdc8ca8ebf01ea36f40a3831708160e6417a8ee709b64dec3ca879910321fc44438e690642113a26dc1470a950bd617a81dd1b7a128626c85b71de50e6606082391d550bd619b8ebf067e3b9420581dd232a0d0c19e80f51b7a051c18b8d250b7a136c74482e51cd20e6431788f10bc6532477c8ee71dd60bd440688190642152a1ccc14706b7144c2a540f583ba36f418b8d250b8616fc2688e3d01ea13ac271878111da3afc8ca8ee5092a102c74482e51cd20e64105835b1d1e113e2aa8ef887331ec4bbf40f59c7a13440ee8dbd028e0c5c2e185bf0b7a3b9c07a833707323a3c18e820b0f661dec40795f505ea030ca3b8eea81eb3b9c22780f51c7a13440ee8dbd062e170c2df85bd1d7e1254250869f0d4e1b4c26d8e8f068a082c3d9877b101e557c17a8e131dd6145c83044db862e0cfc18a8ee51cd2102c7f144a19dce113c0ee85b709fd12566928227046a08b47478ef91cd20cf41a18ab4889f051c18e851301be490c2608e3d09a207746de803305d617042de844f08b6203c40b87832abe57d4709800703321d6405c8d8e889f120423b8eea873338f426881dd1b7a051c18b85c30b8216fc2de8333066e3b94747831d04161ecc3da877b101e1dccaaf95f508b6384c0048063033255546c740f589a207746de831705d6170c2e085bf0b7a0b748ca83371d1e03d43bc877f0f62204c105806908b50d6e18b8d250b8616fc27584e30f023afc11a820b1d1e0cf41a1862e867350bc70943218b8216fc28185171dd6121423941dd8642077471e4321828e0c76110804a83bb0c7475f831705d634942e185c10b7e16f4190920509a213bc27284ed11da3b9c772840b03ba3a3c10587b30f62203c3ca845b00c606da0eec33d06860772190c31d1d7e0c5c17585c30b7e0b7419087b104163a3c19f8ee508160d6c3f8879903750c8618e878905ba3afc0a3831705d61fb41ad841f1d5608fc025431d828e349449f832f067204840ee83038206152a175cd250b8616fc0328e3d026e04fc09e81311b7a3bbc75f8deb06060c5c197833706720774747942505d50c0e71e81311bd604dc6de80d3027a3afc09f8eef00ce04b469285c10b7e16f481d86a32996140c26884ed1dd6552c77342f1894e299a175c5c30b7a0b7418181e11cd10b7e16e835c84330f4c65e420d8aee259cb7b41c9a51e04fc098924c82e34fb40f0416d82da05c20adcba326822eb20aacc23268230ba0a9ca4503b62892074c09d02a60b7c607409d813a055442786c901d215dc25884550392136c298849104b20eec0ad88850b1e58440a8933505a2234a0adc15b10ad07261dd82590aee124441d815b8cc64c520aac09d0756054c61740e981d202720a9c09d01d20554412815b02a617442e785cd092203ac2bb84a082ab0554427809d01d21b242bb8b11109e056c16286c90b7a1c4425887a303921c0468841c9875602720cac74b2a2905562e680ea82a7027407485cd0922196407584550aee526c65c40eb8432337a074c3ab194902760ad884f0d9217342de8711032a0e242588399135626a456f8c010cb6076c16283a704a215740aa92fb0a2209c411980e9092a0274075876905e224243da87df0fb2054c95b91cb0f46175ca45844f0e921d84190829d041905561d382c503b612c436487bf0fba357c1758703194503a612883a7058a076c32d84b10d921d743a787690f621854074882b04e21efc3de88650fba357c8e582eb0716522c3818155063a1fe43ab820d0bae07242278744841b17b4106482b892a027230ac251074e0b140ed865b0d92242469f81550139157630a8ca2892b0e9c03f84950ab90e662e681950712213c248865908aa15dc1cc84e1a9361cea1ccc195159217341c485770e2219645578ae504a627ba0cac399032a4e3c5838399032a0ec49c7884f19be073e0ed85770e7624b44388151105620f40e74399a48e32920cac19505bf491c66f4195832a491c63c419582b6213c0ca8b07077a0e642de9611125a2bbc42a883909c20b7c4b887011609065642781db0e7624b449c887110e6054404b883d0f861384b0180e716ae0ef42c5819482b7056c66f815b0b9a086692383ab0711056e0ad884f194a19841d5938f24462b7c60082191875056e42785770d9212440ad484f8b9a2e0c5c884910aee09a40ad8b831712)) (q (ReplayFast.packedGroup 6 0x2be71e8013258e02bc77795390b6e0642057c013258e36f40008ee705d6121c26b81dd101e205c42387830a76557c281923b1c25000671e80011dde004c69280af254e193c01584eb08bd02be0578eab01820004777814700260bac69285c30b7a02c46de80d3207613b4aee85130d46481475f82dd11c208c40dc95c51cd102c60588eeb015e3aac06080011dde051c00982eb03721e5440c87b1039613442da8ef50252049c103c02b08bd04a60a385c10b7e140c190847308ea3be403484a70252363c747823d1bc5072e17581b90f2e1dec3ca8819028e004c2e085bf2892557c0618e13024e556c0cc85031dea363c2538474816302bc75580c100023bbc00994cb2b06030c06984d1289236f2000c0af1d56004c1758e3d018202c40e58001258e36f402581451d7e08c420f82071dd6560c26883432ab239a424590411df1081e060804709062ef2008c5c10b7e120c00841cb806636f40a1804a8003000477c848b015e3aac11980b11c7a088c775843d097611da000ce3d015e3aac0098d25040e000474781d11dd6083c111823104563afc7348145039624643cf8793114d083e69285bf006600d41e6820f1b7a39a42fe802d05fa5742111c0470182004c17585c10b7e49543a7879b103211cc281850720763bd46de81a91dca103c9bd420f806a555c73441d1887a17dc2ec81d0800308940004207815e3aac71e80c100260bac692806909063bac21e85f70bb2074474781290f620a6a0e8d5890bfe074422186308253170c2df8206816302bc7558e3d01820bac2e185bf00ee088405881291df2092457e8ebf1d1e107c0df87950f62081e104829d053e3b940d28d8e8253088406082eb09160004747823b1d7e107c06ec4a50429000606082eb0b8616fc0008d8f034a3b9414e840f041202a63db81be800301142e185bf053e08243d887b50e9e1dcc00080a88163088403b8e3d015e3aac00985c30b82483c0918129258e384c01180c301ba36f410780331d7e236c4d28ef91d1e122c02280b1040e363c0408744841f36f401182210b7e16f41078ef904862bf47348e8f05ca46c414f80b11b1d083e6de80230a06384c69285c10b7e122c10a887f110220643bd87a708e64fbc1978eeb1de639a427886bc815f38f419f8ebf002602bc81d8dbd041e3bbc489901f044208fc70982231cd1083e19f8ebf002602bc81d8dbd041e3bcc26a8338868708b419794212b9d0ce61758709269a3bac24183390a81083e298832c815f0cfc75f820f015e3bba107c1471226132411c8221047e3be4747820f1cd10cfe1228038815f0cdc6de850300260ce419f848b1df2132408c80ae867f14c4175891505e902be6de82eb1a4a01a42418eeb087a17dc2ec90411cd20cbc3d387972e2602bc6c74339909a218c10a86851df10cde28182eb02862394264804b04723afc77c8221047e3a3c734820f1dde0cd6385848b0a7e0852199c2152bb6565a17ac32d1de5091e2e185c1024e030c3a2829a84470cd4197420f806a16fc2de8321089e353c41040f5a40a13446d14013848e05141078ee7002608841ed4013848e004c120803880270c5c2e185bf00263a3c10587b30f4e091c0a280f51dde16f4734902304c6088c2458ef909920924755846b04ce354a111c3170b8616fc0098e8f041616f412387bb1112083c773814501ea3bbc46d8ef90e0a1872107c24706663b940a280131d1e03d477783170b8617042df85bd090e0cdc6de80d305ea088c11482251cd23be4755946109a2116c40a87b9041e0a8c8078d8e866f03d47778487048e0ccc77280131d1e0c5c17585c30b7e135c0ee8815102e1ee43c1820f0546363caeb8338848f004c74780f51dde0c5c2e185bf1d7e089c10587b3101e091c6de83371dce0cf624381dc866f3afc0098e8f044e0c5c2e185bf04161ecc3d382471b7a0cbc734919501ea3bbc3dd8889042a3be4ae8802d2aad0cbe2e185bd05ca0782123c0f51dde3afc18b85c30b7e004c747822704161eec44482151df21ec43ca8d2502860bd47738315240a13a427a88ed1dca38f4175840b255e3aac12383da862b1e2417e82430bbe53ca17ac3170b8616fc0098e8f04161ecc40787b1008a03d477782eb0b8216f401b84870e9e116c2698ef3030e38f406fc0bd1aa5004e07a8eef066e3afc06f84d10b7a170419e83431a4a004c35b8ee7090e116c40a8863042a3be4042c14315f9004e06f833f1dca0cdc75f8343067a03d477783171b7a465400987ef1102021477382151df215541ae8e68842b16fc2de870b046a122c30e408581ea037c22592c4802736f42688ebf1dde34942e085bd0ef61e9c40780131cd2072c18a86d30c5e01bc0428d631dcd02166de8eef09ce3bcc9f78e13010a065a06fc33f1dca0cdc75f80f51dde0c5c17585bf0b7a037c77c870b046a122c30e88890fee0cbc1af41dd8b8216f426b845a81bf0cfc77283371d7e0d0c19e83171a4a170c2de80df042a3aac20481dd0c5e22b447892051cd236f444382e51eea1fba0eec343067a349435282f506b6085475580df066e3afc71e80c103ba4d8477342f5842a3aac06f833f1dca0cdc75f80f51dde0c5c17585c10b7e140c28e8eeb008e120c239882110321fd445782dd240a36f41038e3c842b085417a435d910e0cbe2058e3c85eb) (ReplayFast.packedGroup 6 0x3b9c0008deb0b6a3bd428694411dd501a603484d100ae04a46de406980ae36f40008deb00d2208c3c788a100163b9cac18eeb000202bc6f5406980163b9cac18eeb08be009c0348ef9090a00046f585c10b7e11cc057c50d041d01a60058ee70142098c02b8dbd000237acab08e6900d21eac3bf80ed05ca3afc0a6889880d3015c6de85c30b7a408ca3f8e8f13463afa02bc00b1dce170c2de806909da044c02b8d53030e117c2328e690056554cb1b8263273a077ca11817080af002c773806909da052c02b80af1d56132405840af80ae002c773806909da02bc058cef9090a02c2057c11300d2052c2e185bd009605c412187b31cd21e9c93a4057822601a402b80011bd6010c17581990f6202bc75580bf0eb6218c10081711df1083e2da8ef48403044c0eec5bf0b7a186a057c069029600046f585bf0a5e012c11c823f015d06660898057000237ac02182eb0e9e02f471e411380d2052c18e406980163b9c0008deb1dde016c0348d5302263bcc2798eeb090600dc4118e3d0f1e44040cc406980d2016c0058ee7000237acac181791dd638f4709848313ee00da089c57500d2025c0898e6903ba01a42ba8097022639a4100800b1dce00046f58d250b8616fc75f820f04463be4a1f85df005a110421e8f792eee2464775862f062a120c01b879f10423a3c3dc92d88447016c1758334841f01a402b800b1dce00046f580430b86170401580c301aa50fc7098ef900fe49f410a420180163b9c69281dd1d7e08d411882271df23aac4248e8e83bb518406a81928227044c115822d1d56239475f411380b60bac0898ef909160cd475f81dd1096564a0eec0011bd6010c17589bd11ca3aaa089c8d91d7e38f402d805700163b9c0008deb00860bac69280bd0022044c7758317063e0744747406980b6002c77380011bd60bac69285c30b7e16f426881dd1aa638f405e805d1b46044c0dc8eeb00d2122c18b87950f2e10f477c81d10f621e9caab8e8f1cd2411c0f08ebf05ba3a6a0eec4d100b600046f581791c26077471e405b8a06016a0eed33900c6225a02ec483299e00da02dc00b1dce00041078dea80af002c77380011bd600cc01a803100b6017402b8dbd1cd2354c0c38eef03ba13441008503041f142c9a68eea83bb002c77380331b7a00d473480311aa6061c77785bf079a00046f5958312ea4d84a048eeb009e37ec77c850b1d7e1c2c4e84187829613b44ba804a82fb140c2a54129800250ac6f540df80163b9c0008deb104600dc058d5831dd500de2e085bf0a1611ca005c00b1dde16f42e080b1090e116c2698ef3067a36f40008deb02fa384c71e832d062e061c06f953c801738f40008deb001636f406280b10b8216f42db8ef309b255f4031845a801700dc0058ef9091238f40948ebf000237ac02182eb0b7e16f42978eab046603040e5c06b037f222430d41299c7a16f40058ef90912052c01b80011bd616fc11a81bf1d56012c11c823f1d1e39a438390470c3a22243dd400b829600dc00584c91d5604a475f8e3d037f00046f5804305d6232a0ccc17d1c2504a60a58898801701a40318e3d0016363c6cd8ebf02e21ec4906400b8296132475580011bd6236457e8ebf00163a3a058c815101a203c40b87b90f2e1e0c71e80b100d2018c24384891dde3be409481711b7904a63c2812882e300046f585c30b7e052c46c8afd1d7e4b647474129800237aca8c80ed26f60c5c16e834f2be63afa058ce3d101a1e140008deb01623bbc0b88dbd02960664060839902523aac7478e130a5e27c475f4199800237ac02182eb102e00dc035822101623bbc0b88dbd0296012a0b8ce3d01623bbc407879702e238f440b8783102a1eb40008deb00c2030405e8eab1aa614bc0768ebf05ba0cbc73d8e6882e3000431c8dea816338f440b8783000237ac0588dbd018a135cafa4129817a05e46a940b1806e20340948e1310222174058817d02f23bcc6a9849f0af504a60008deb0086170c2e080cd0e8a01ec04080b31b1d02c64068037000237ac02185c30b82134c779817d1c2603343a2807f030e354a057ce8f1d7e411c734401380fe03343a24001815e004c0b88e13033606747728ef5000236f481d81bf0a0602c47754001815e05c470981991b1e000477381291dde121c71e82eb03ba203c3cb971282e3000477381291dde121c71e81711b7a135c0ee94572abd05c60008ee702523bbc24380af002617042df85bd2076140c0b88d8f034a3b940df8eeb0876206c407845b09a60bd20dfc013207638f40df80c1066e3aaa0dfc01320761474291850300023b9c0948eef090e38f41758d250b8616f407a82dd01a2238432a8e6905ee3afc205822d2b8a06fa0b8c0132076140c0e58ef500023b9c0948eef090e38f401b82eb1a4a170c2e085bd008202e407a82dd01a20bc477585230a3a195447082f71cd23afc11681708397000477381291dde02bc71e8013034e363c6e08a011b7904a60a38013025240ec6de81270186000477381cb262e3baa0e5c2eb0b7a128453b4129828e02bc71e80011dce16fc28185150a32145c77a8eeb090210ec40587730162384c0948d8f034a3b9470985bf1bc64af489185b71de647c42a7872919ed04a605c90868163000477384810b7e10ec4058861015e38f417581990336363c77284a70b35))) (q (q (ReplayFast.packedGroup 6 0x351c1998db880d302ec0208d170b8616f46d88035045601a40ef8263014257843c380270bce17dc6d68dc7027e4962034cdb1006a1e9c034843d1b8e120c6d6813f0eb101a63d38db1006a14c4a2c92411a2e1184ab186d30bce01a46e384830eb204b447440698c4611ea032c4d100ab002cb1d845f02fe4d8401380a1050a0eac1e28185031636dc6d68dcf0ae241ba005c1851b85001e000800709a2002cb1d845f2b0605fc9b080270142098c142828b07560f140c5857100aa019426a90491c96109475940658066170c2de8f311d6a39f47928e4f0276120c060822b008e49e202ac00b02fe134422f802701420a141d583c503164d84b1d857100ca031c01980691c9e04dc02a80b31b4101a6298800b02fe134422f802701420a141d583c503164d84b1d857100ca0f2414582632b06170c2df85bd00d2391c71a8e2d06fe08ac0b881df1cb21ebc24281be80d3002c268845f004e02841d5936102fe58ec0c58571078a41241428065018e00cc09b8055084a02cc6c3406589a2383c703906f1c4501562e185c100a9002e041800b02fe386a005ce430066170c2e080c70016365402ac04101025cacb89400b8b8616f472193ff04c60a141458ead1ce20dc41159454800f00040058503000e020c02a817f1c36018c9ff8d9480c7031c01985c30b8202c202ac5c30b7e16f4131828505163ab4738822b0686077c76387a50f561ec43bf943d01de37c406181451d96049c029d4351d29001e000800b0a06025c31a862b02fe014c09d80690aea001cb1d845f26c20a9401385710946028441283ab07920f141dd91cb00da4122003d509027605fc2e185bd000e02841318285051601941a18055001203bc3bf87ab03be08ac70780811b0d015602a80330b86170406f8195018603140638e071af237647078e450f92385a003c531027601a42ba80e709f6009c012807b0112021c23086d308c204ec0bf80330b86170403180ed0252273c9a680df000e065402380411b31001e09d8033000e031c7038d791c5202e44f940df8066170c2e080551c22031c0ca406383ae066202ac045008601046ba8d8b0b96360a029c00102fe002c28180330b861704031857500a602849ff95e1004e0094011807b08be049436980650686037c08984e32682015416e820101e606540968137025e04e46ed8369024d03ce02180411aea34546c581470f02049a02ac0330b8617042de80f30ef21dfc3a287ab00aa0782100d5e10142009c22f86d3004a008c03d91fb010e4ffc09283d10e360666490959c80a70004031857502fe025c31a862b07560f241e283bb00a658ec9b082a50ae2128c8248825239601b66068b8f2a922d02029c001078a0f24145828504c615d40bf80532ace31a40368e7909c616d42b6829480db0d0c03687ab0efe05c4aaf8e211f3638420b8ce4b1f3638e2029c00107560a2c142817f02e210f422e80530332347468d8d1f1a5e348469580c1018e08bc023848511250666000828f0cee4bd2029c3c5079209f4145805282e30f141e4827d051611846348053924234b468f8f9b0686348a005c0010016018c02980830066170c2e08e4302fe386c063955f0ef21e0c3c2885f220237c40b88f192b323654058c041016105c62a78578816302040ca4083826e390a029c57502fe02c40138025004601ec041845f08c2014c09281290686037c0b881138066170c2e08d9d0226392a0b8c083004e117c230807b02520d0c06f86d301ce00cc2e185c109c606640b881950ea254d409c4199804e197c23040df8da6031c06f959c824b1b4c0bf80330b8617046a3813902e2065406280c71bb2346c7038e211af2051c05c84e30b6a150c1238125030f23b40d94171808e01046ce94411b3104e609b81391c7104a601985c30b82382c6bf8e2d018e044e0208137032903b6aab80659c1635fc3ba8e2c80a702c4013846108be020c03d817f0066170c2e08263050a0a2c63480531c1635fc063804100ca0652029c06d0f561dfc3d280330b8617041a180df018e03bc029874481bf38847088549113102c60bf80330142098c1e483c5050a0a2c03280b11c0e382c7078e21068601b40608e110f4e05344d288991c1a38a41dc8ba7090a387a032c2630b8617042df85bd025a01940338137027238b471c81df11321e941dc881908e6391a058c0c704c600cc07787790efe1dec3c287ab0f2e01b47308e2d1cf203048808ddf028e012c11080b107723a0c66c8e7481633e6c1d98e6480db170c2de834303be408c1158e871d4e268c75940638b8616f40c5817f1c9e388c09b80628017000409d800b00d3170c2de817f0316388c7278063818e557c3bf87ab00c60284131828505163ad473e822b03bd018e01985c30b8201ec041819500823682005c0010016390c0bf8e1b018e54ec0319448801716fc005845f2b06119401380a10756335cbc38cc6801715d429880e7001600042ba84fb0b7e16f4ad4805b0cee01a4ab1845d1a0101a62df8ce680b70a3c4924057897a1492005c43f270212fc14a400180163bbc0008deb00b6015c6de80c500da1e143ca878f05d650ac71e84d10372018c06f400b80ae36f471e80691aa602f40058eeb000237ac17585b503723bd43ca850d1fe9002e00594411dcd02be2e085bf090a11c2034c0690016) (ReplayFast.packedGroup 6 0x37202dc34d1cbe00c4022805b061248140bd84f509d213b40548e35017e0122054c0450286034c01885c30b7e02f409e80b1011202bc6968eb3083e030c781831b0152082a061c1a511da4b1a058c13d0b8616fc75d841f03821e543d8820b04120c5c18d829f02463c2c0d28da4815f04f4022834d0062030c044807f1d66367420f829f12d5016e0a1834d0496012a024ce591c960504044402b8b8616fc7598e791b3a107c13382b2800b002c2e185bd11ca00140a5804b0472088411f802b1cb235bc78e8ee11d463a0c05e803109da05ec714807f0aca02bc3cb8e030f4e481416e81e08057002c002814b009608fc11c88e5005600c4024805b1c8e38e47218e311c5a13b40bd94c91c0e376c03f80ae80b700ac002814b009608fc110823911ca16fc05e805b1d8e3c3c7388e950162139427780df1be2411c3d8879512d9037e09e8d270b8616fc06994cb062e23b41058efd0f62102cac340b1829608e474a804b047e39c4018817b1c3601fc05794c91be102be02285c30b8216fc82380cd2d15016e27690ff2c7605ec2db857100b602bcac18e1e815f13b42da85b70296152c27685bf0a06281c04094c9240a3c9479486090782108c2a78c608103560c6fa405bab063b32024c00b005600140a5804b0472239415580491d8e348c71c84ed21fe02f40bd85b51c223b7440f8de7240a034417d862f0a32152a024c485044214c431685c30d121a642df86370b7a00dc7218e3109da43fcb1d817b1c0e062472785710b6a3954383854f0c3a16b443f84df10321ec441d80af041608243e584a706360a9a01bc031044202f409e805a805700140a5804b047e088411c88e50b8216fc6a88d5d1a9235142768d41027a560c6b08485016200d402285bf0b7a208440c8d4f0e9d0016472802b006e00146a88d651aba35840a082150e16122c433884b0a821344ac14005810201240c48004818f122c2df85bd0c3a207444487990fee031c0a083350666140c268903b240a0c5c16f40c79c7202f4468400589161c142dc81430b7e280418b80c71d9a391c11a8423017a08e40028e98818f16fc290823900964d341108ec71c863a5421180bd000902060248f131e4210f4279942d0b71012601880811bb6392c71c804900860854044887f016e004c6bd96f11c0d03167638df100860222040c0bd00aa06e404087950f32004c40e8df9042a379a061ce111c4202262458038810301540dc8799103a05ec70882151c4100de01588e51ade3c7479d8ee11e5a05040408e59006e050c70181b900bb1e54009817b1c51004e02180310b86170400940379e76396421e805d0282170c2df82391d4605ec71481b90f2a1e143d889f10416380c18b903b285a2414ac1402b91ca00ac6b78f3b1dc200c40a0805d006e020605e8e5880bb08b41138e8311ee3a8a01bc483008e170c2df875b002201b43dc85031c06050c81d8239062e082c751402b91ca170c2e085bf090a00ac02e8d511aca08d410a887f10321ec423980370a0634e40a1903b04720c5c1058d4880bb01542428047006202f402e8039010208a41178e8b11ee3992040c047090a00e42e1801100da140c6f38143207608e418b953f1d15017605e803100ba015609e813f1da100ae0158d410062015472581411c71015602a805d81123b4202ac485008e38e401cc23529ca0852015cd41016e392c24285c10b7e38e46bd821510fe206423980370a06141c6ed9623034e3952005cdc31a6a00c402a958308be371c01580811b72002c6ea80391b6e14bc19f8dcb1b5a36a443e80bd00da08a4117805c807300c405f8dad0466011c2e180391b9604fc03680111b52140c0a28ecb024e36d418b953e807312142e085bf029a00e443f8819016305f4239403984660772005cdc3010236e4ac18dc70b8616f4a048db10d0a36dc005822b03be1eb44108038810302046db95831b8e00c46d680bd027a1a146ea8089846a016e02385bf0b7a121402d4081ab06371c02380310b7e16f405f82311b5a04f40408db12812375424281ca8103107c09e8231017e170c2de826703be1e9cab8406d8086142c00840698f2e159202ecdb11db236d202dc06b11121c1c30e40398492226401c814d1b52372c241803680ab34d42c484d100aa36dc34280691baa371c0238485006236b405e805b1b7214bc19f8dcb1b5221f4285805c80b704f411a909e80ab162401880bf00aa375402d806d00d2371a036c233090a011c2df85bd0c362224035812d009609046dc813d1b5901a621e934d00cb150cab1405b9baa08cc6d882670b8616f46d881df0f5e22246ea85bf00b6371c242861a80b756f44d04055801636b468b85c30b7a016c6d8822b03be109402a405b9b8a177c33182792ace19f431840558f4e4272005c26304ce37146d840078002001c03280550016061402d818b1b9d016e0c28d170aea01a431f864300b501a60c28d17010602048fd80690cca36da034c185010236b4af086d32a1235cc0bf8dab00d2372c2718751246a54d46da8db9053e04f42374069830a54246b9806d00d102060bf8dab1a2e54246b980810082170c2e085bd04c60a141458db71b6201a411580351b96077c27584e30f4a1d1406180cd1b52051c2a185b52486061c09340838c9609f43c3406d830a0a2c6e28dd528de)) (q (ReplayFast.packedGroup 6 0xac73c80c304ce024c781405582f658ec05e80551bb238840698143240a16d40c484c905ba034418482fb0ade01a47074055827a01546fc8143240a13241848eb31cf2107c035c267007d0156b1d813d029616dc2da84c90ade01546f294ff04ce50246ef4055817a034c90282dd01a20c2417d80551cc201a605885132151015605e85c30b7a07843d38068808f378474e80d3028613b40bd9637099238341848e87015e53fa001c039008e000c02a80bd00d605ec70680a90ac901b611682311cba3a1c184827f15fd01ae01c800300aa04cc029868500b601b405e81b90f2e1e9c0bd85c30b7a01ac707406d817a012202dc22d0462398202ac047000638c40298e2d045a01543428e3480ab014c71685c30b7a099c0ef87a500260172001cd41008e352411e8107000635940a584ed1bc658ec0bd85b70b6a11942b781af1ad24d045a14003808e35240298d45045a00d400186851a99000e6898133018201b40018d61062e0742029c3090aa9000e2e085bf00a63584241806d0a16000c0884053887a17fc23c40478266011c3d8879500a601541d98d4080ab011c3dc805500b60172035d2751c1501760bd8e0680b700c402185c30b8201fc066874c80ab011c3d88795083e04cc95740538d0a011c3d887951a9a38d405e85648073357401c86851d59011e11380528073390c46c8ec70072011c6f840538b8616fc96c40398286016c46c8ec700a61e5c943803880a704f41d9403993ea39c401bc2430095001600080070016001401b8d5d1d5a02fc01c8f131c86014c0bd83011c3601546f881310091015669380d3240a245c27287810a8640ea029cf1d1d5a390c76380551be2014c02dc17b1c35014e069813d046602fc01885c30b7e03643ca87970f321ec4943945313ea543c7878e7104c6532c18494c100a501567568e431d8e011e09e841f017e05ec70d80132b0d00e67218f1d091608cc6ae85bf0b7a04fc01c8ec702f60c0470d861b1e3a08cc05f803110fe22044448013250e01ac6f889f5008a4814738898d1d2900e609f848b1aba02fc018834d042a00e40628881008a01040a192871d2a365402595d7046e386c4fa8e70806f00040038005006e35bc6a680471a9a35bc1198d41027e0304382805c808f08cc000800700161a6c2e1862b0d121a642df86370b7a3594276817b2c7616dc2da8d3d0ade35046b48d6b018210942a781bb0b5a1e5c3cc879b09be1e9c40e87d5107620fc30c82b70f821f84383827105da078201bc001000e0014005803700b6034c02380551d4e3b44276818902f658dcb1d85b51daa38441e48309078215bc71c8edd1cca153c21280dc80ab05ec180920509ea13a42768e4b1a5a3cec7598e210f0240ec044806700aa06ec203837280ab140c69685c10b7e1e543cb8819250e11cca8889f51e42098c02a8e78811308cc05e8d2d006206e4a7f879904c6099ca298e791e42015612082f90ca9011e0a1805502f60c0490284f509d2011c6978ebb1cb238a43c080bf027e06e43cb928713ea499c74140478602481427484f50916011c6908e350f0202f481d850301e9011e2458301240a13a427a84d10b7e16f41198047027e34743c0903b0a061c1430e95db0a71011e11980bf0916481427484f509a200c40448d1d0f0240ec281875f008e01147238e3103a61952044c233017e122c90284d1006251a40dc87992536514c436853b1d32140c9a640559d4e3b8471c80bf00a9017624585bf0b7a187440e928c80ab14c402a8233091616fc2de8705084a129430e405b80b600c402e817b01be02fc0448e031bb637642458233027e53fc947826304ce01146ef8a751bc1022605f8031008604d40448e07161a38a2044c135008602fc01885c30b8201fc00980cd0f2a1d1c46880891cb1037e71a8e0f1bca02f446880a980261e52044c48b04661d6202ec0311d4e3b846f390771c7202fc119848b2b21016e02d817b00ba3a9c6f38e391c2204c40098795017e06e202ec4ed0602081cb1b405b9d6637e472580bf026205ec710804980260a6a01bc001000e0014005803700b614c402e80311c6a02fc6ed804300910176000805b00ba02f40a0803101be02240548043083e379206fc0311d76031cac18f2c80bb02f402d814109a20ccc75d8e03083e01740e0405b80b605ec07684ed01bd03b605e8eb31bf2388420f80130f2a452a06fc17b017a16fc2de85650f32207406f8e29046a1c1c30c40df8f2a037c0098e0281bf04f405e80310f2a1e64009914f0101016e1a6803102f6381c8618e591c6a392c6ed8013017e13b402181330e9e1214ac18e46806f00dc02d817b0312381c71a8e4f1c9613b4b1d85b5240a15bc72a83c906120f042a78e2d084203761338ad080b7016c0a1817b1c0e396471a8215017e2204943950f04ce38b411b804a818f011c2418afa806f016c0bd8037018e107c09e80bd03821e5c3cc9287103a037c10a8e2913ea00fc06e8e8281bf38844fa803f1cf203761318ab0818f0d347598ebb0e1608d40634037817a050c06984ed240a0b74068830905f6117c7bd90ff087a012c0588ebb006e3ac2058c13d0b8616f420f81a103820c5c3cb95dd0f4e18bc0f08d1e80b7016c7438ea3017e38c409e841f02f638340548e9d09da4814184803f015f099c72e40a9827a) (q (ReplayFast.packedGroup 6 0x1c6c1d281dd0096078c0e841dd8e360e94165839d23de0cc40ea81d182ce0f3a0dfc119080647ba0b6c2cb02320174639897711a5001616580050092012a08cc049059606fc165804901a205b408c85870806072e002804a82db097c12e939502c600bc0b6804901a2161c16583cf0ca6017438d88d30a364e7c14b88db089105b6024804b0232513c0be40bf817e0ad2092c2cb032a5e2208cc05d01a2161c36a40498596034403b81250ca6097c12e858707220f3c37b81d1023205b41ca83eb143a5e249cf958d0396052402484490166147c0d7416d82320b2c06883910dee097c12e83cf0b0e0964329816d03be0c3421994ab03b9077e08c86f70ca601dc068836f27e659540eed39f2b1a112428f96f283a30b2c068812507221bdc12f825d079e161c12c865300ee01740e8939503960dbc9f99655273e56340b1802f0892147c46941d1824a03442c3840306de03f41d6412580ee0b2c068871b23de0e740ee81d1024a077c0c486fb0662249c1a488cf02f21994b93977b23cd077e988840306de0c32092c2cb01a225dc09283eb2c29074642d81dd03a247ba0eec2cb073a47bc03a8143124d074616581d111ea100a0e9c25f005d072e07e892680bb0b2c02e830f06260534120804a80bb052c02582cb029606fc02e939f0492476a02ec14b00ba30f418141a1884a436202ec1d303420b2c1ce871b23de01740e5814b0806074418141d3859600120e8c189207d072e11d8237061906fe0ca804a834f02840c941a1a75a0fd41fc83eb05961c6c2db885b02be31340ccc1930c8a192c3c34195848a24ea0c5c6fd0c5d06261b283670095010e02180331469061e3138a1c82fb05f4ad48a6e80af15f42a1859d2c2e004402b8621258d05f653792db14c2299453584550756285c32e817d14e21bfc53493bf0aee12442708a3682fb29845328a6b0b7a0eac50b93bf146e1cec432870f0756285c32e86612446298c5288671091e09443b1417182e21c243828f9882e33e4c3838fa88283166467e413da1261c1484b413b87ae297a09ccf7d211d04de889910f05ce4592099d03520520a7c7da412982be064a092c3f52621048eaa68019029259b2089c30b06260b2434e4013802615dc088c697095504360a58070803f1c5c00f40f581d2326a079c0431e9903be84280cb22a903b68d19089233e43dc8ad84870195037e14f8f1e81bb03fc02540d985725df2063c411245103161f18990818711b436887248163437c82a850b21b902be2d38a330b4e168c452859f0b6602bc2de85bf153e2a8c32f862304265dec30080c5057d02be2c785a70b46229452e8a9314de02bc33a86f5257a0f4c33c8a7b09221c442cf87170b6602c433180c30d0a0ae406286310c02017c5518fe508da03f407f84a914862a3441882c51615031612d827504ee17d2061c58f0b4e1bd42d18a7b114a19e495e83d3015e29bc54980b10b6a29742d9977d0c1a030c551862304262a7c0258aa50cb24d243e28a8d10d203fc2f2933e8163288c15780b0818712442f840b194ba094c33a84910e22598c511865d2e1a1f1c417921b03fe12a4233846d0c162a8a057c5a7150502a623b860a813b21943ee8a790e0e1e82049c73d15d502268279050810b167c5a140839d263f12040c4d1013901b62bb8b1080930e3c0244047883e011a034c64501050186393864680bb066c19d405b8cf2468202ac4bd0a51014e030810c80930e541c94047827a250a022c5e103f900fe68480e919f900e65c08bff220e2ce201bc3191a1500ae34f86908027292c49140118a861752005cc3f1891001e23095bd08bd00161b693e10619000e00380010016001401c80030026050c264801111b23a9a008c01311b2354471c814307b6090c7328011007d004e00988d91c71004e015801311b21a147534013802600dc00888d9007f05ec7084013802600de46c8d5080270304098817b0026098c0248e111c160c0457f401382f6004c46c8e108027004c3b29510805723646f340118b8616f41158267286227d2001c039000600446ed8143099238d40a185c30b7a08c46a0805d006e38b413381df0eda07ea008c13d002234e406981430992353420f803f00562bf46a4403f8f621e54957402b8462170c2df820b04120c5c18d829f0246355c0d28d30802304f42e185bf0b7a00c405e802b008e014c0a184c9007e3a1c11380111d6210f40bd8e0f037253fc3ca87970f32098c3d887a72536371422f820b1cc2134418b81e120760d4c2818538807f04f420f92af0f2a1e5c3d892870f4e01140bd8e0d007e27d41318dc51cb90116118814301a6170c2df85bd0416082418b831b053e048c02a81df008a555c184894c80ab098c133804506122bfa022ce6d034a35fa008c0450b8616fc24180110eb6140c3dc94352075014e0158de10d0a379402981891bf9014e20f82271a3214c4018813d0b8616fc2ba92af018e1e546fa87b1087a17dc10582090bb20c6c14f8def1aea11dc32685d50101011e04280470d0a3792023c0531bbe011c2e185bd04ce077c3d487692a2205ec6ec4047845a016c1418dde805700ac110822d044e01b40298ddf122639e2015c13d0056011c03484ed00a901a60428df88057015427a84e909da37e40a184c902f6388403f802b04860f6a015ceb31a5a) (ReplayFast.packedGroup 6 0x24c9c781a68127020458986cf003a4b6c049938f17da2fc45f4820d17d5024e075809301024e3c9df801d25b626cc6218c3101f22daa075c09301024e3c566409381022c4c367801d25b6024c9c78a1f159e08345654093a77e024c040938f01d30e040be409384a219c400e84930b2a020458986cf0e224b6c1d3809307a60f941f180e901d616f40ed90db02da222c3a9926d271e313c3de8885095a18cc13840eb81022c4c367858b25b6035459683c7024600640c9923102c903a696d86570cb6197491b8c3681270e9c33885952916079c934865b118a1cb436e938f18d5020658986cf0b164efc00e92db2e760e84040873d0e3a083c1ec80e904161cf40498ca912a62b82049c3d90b2a08344db809281d3326450f9217196d02069df858b2e760e843308b130d9e1afc00e87110a9a4b6c38a80e901ea03ac09281550102056c65d84910cba12c41288359058a57a40a882111a0619dc5a887872d6256da108c5bf0dbe0f72107cbfd183e30141068c0a84172b7463e865b03cf19c40f341a781d231ba0c3c3d907be24ca00ed247030e00740d38a9912f64b6c0d3801d0756061c9df8a95041e1c741058af4841f069c00e81870e7a2a620c3d38f030d054e0a98c94830f069c0be41538e3a2bd46778953183100760d392db0afe5ccc00e83ab02a61984ad4970f2e76083cb0b97690c92061cb8483c70b72047c0be873d0429047e24c86530d4e07542a3804b0426110c5f2811f042200ba107c1a7003a56a42ce857f2e760f1cb848153041e05f410ac21514b5088e24f8f6e841f0f1c107421595022a4444e8a8a841f1cf40be4123878e5ccc091843282a74e3c0be857f2e661cf438e401da71e15fcb9981a725b60eacb8495a9071229f400e8b7917ee2b5c63789490e761c4c128865b0b7a21a4b968b32803b15fc1078215074252b453e973325b60eacb8495a9071209a438a8661003a19245508a2508aa054c65c8871107a08941118c2d12a61c72112cc1512a62e5a111c4af0a66137c0738787031d085639097730e45083e2bf973b02a229f41d5857f2e665c2496d95a907124e3c1d0820f042a2de45fb8ad7058a1cec1289738842b29f41d5857f2e665c2496d95a907120e84107821515922d9c39d88730f86580c4994215a5b60e2451289531489083e96d8aa0834f13740d3820f183a4e3c63392db19e64efc5ce83ab15f21d5c5a641a7834e083e2c583bd1ae1069e9df81a7041e4e3c1c0420f834e1374107938f17dd083e9c781a709ba4b6c62f83ab15a2318c25c9746834f4efc0d392db0e7a13741d58af50e3a33bc105c7571691069e26e897a81c352b42ce80e1034d082612882c529160e2c1e9969c840f32b439e92928403092434e41fd99b6314439e8cde83f72a5c4958aa683ef1bac2f541f1900652f20f3c25109261c3ca45970d24d222f434741e387d248c20f0c73303a9077eb70891e81c31aec16980e10f150776369802f08ba445402541d58b3a1604bc894ad03ba16042ce855b240e192432986430b3a585c26281df0a8e012c0f081d50d5e226c42241e18c92194c0ea972f15fa33020eac8df047208fc30286af03a9077e2ce9617098a5e3c23c852683bb54e446941d182064b120dfc19103264814b7441a78df61c7a0d0c0e7160106660ae9174832b124c23685911aee52f20c6c17b28b1034e06989312075061ea4a92e50d0d05b612882c50b7a1c3c095c09d0ec5049650f80e915f103e62de84550922196412884b10e261cec0ed835110d2461c395888a8103020468340ef893a494a071cf7d21160a8c7e340d581c62f3c06a8c3d17bd038e52480e30b4e2f7c06acbdd271e03545db40e381c62edc0778bd5149203545ef85ab26be234c5e2869f0db62f6429885eb15d22f72077ca490b0233d4352970f17b9038e9c78bdc81ab1cf45ed405d873e05fc1cb404983e2012a021c12f00850016165805d000a012447a80e301aa19fc3418195024a0e74077830f0312234c00785ae81df03f402540d581aa10640718049000a01740c488d3065a16bc20988cc81c723d40718125273e0964ad380d500ba106446c80ed865a0062071d5a700ba0b2c63988d281ab038c06a95a700ba0cb2071c0d50e3658340af819910b5035647a817c809301241f6861f08650126b6a80490dea1bc435682cb000a017407180ed01aa03bc469872f08fa47bc9a2865304be04949cf802f020611242328dc5030d03be37a80ee81db012437a805d01da03be9b5872f11a503b602482cb061e0c4c07186f10d5a0014b2a80ed0e5e11f48f793450ca6097c9cf958d0892058c01740ed80921bd402e88d281c70b2c33c871b2c160e743228125273e1e1c0be841911b20632024c71b01a20b2c31780e3096a0fdc24d86790092040c2c4801881c71c6c06882cb0c5e03b433c80e307f21cd2076c4132491038e38d80d1059618bc9b08005023205b432286630cbe1a0c34091ef073a0fdc1e980e3099e00b422280ef01da10640be40ef83ee2872076c0050256417c068925d00ba08841208b4315a603e4076912701de105c20d81a081df03bc878416d800a034438d82cb0c5e046433c9249257a4c04398801f0bde097c0d341198b664922002cc3d0009012616580d10bde0de40f38ce304ad0016002816d037e0b2c08c839d0092))))) (q (q (q (ReplayFast.packedGroup 6 0x7562d296ac81c303840ea407588fe11e42c485b90b5e01d429b447f88ea16240c8819708f2068c2dc905f003611ee0259203087111e62c4924b003111d62c4854901fe16e40c880190346492a239c3b7000911c626885a1083d11be04285ae88d7239415d801880eb12f40c8945909f2558c21e80750a55118e33a87e7117e1cb40a941238e36057c09181ae82df16840b741418cde1bb4b13401d803a0502088c01d0221081e00e820680270074009445b803a47d2229c01d25f900de00e8036889f00749444447803a24aa057c01d015d00fe00e803e8073007401c4203803a080a222c01d14d9110e00e87d288830074246443b803a292a20fc01d12b9106e00e85ba882f00742294413803a412a208c01d0b8d103e00e8a84881b007458a440b803a42c2204c01d0ba5100600e869287ef007495243dd803a2f421edc01d245d0f5e00e922687a300748ee43cf803a1b5a1e6c01d22dd020e00e8082878f007425543bd803a447a1dcc01d1ccd0ed600e910c8767007477f43ad803a41221d5c01d16850e9e00e8c5682b300740ac43a5803a1d521cfc01d19e1095600e8254873b0074b1a4399803a4be21cbc01d195d0e5600e929e872700746364391803a283a1c7c01d1a110e2e00e8a0a8713007456a437f803a30e21bcc01d17750dc600e8bb286df00745e9436d803a2d2a1b2c01d16610d7e00e8a9286bb00745a3435b803a301a1a8c01d15050d3e00e8a32869300745264343803a341219fc01d16050cf600e8ca08677007465f4339803a33a219bc01d15490cd600e8c2a866700746094331803a33e2197c01d152d0c8600e8c1a863f007466f431d803a2a3218dc01d16810c6600e8c74862b00746384313803a2f9a186c01d14b90c2600e8aa2860700746854301803a2f8a17ec01d16a50bee00e8d1085f300745fa42f7803a311a17ac01d16790bc600e8b5685db007467342eb803a33b2173c01d18b50b8600e8c2e85bf007468742d9803a31e2169c01d19850b2e00e8ca4856f007458342b3803a32ca153c01d19f90a9600e8c64853700741e8428b803a2eb2142c01d14850a0e00e8b9484fb00745cd4279803a31fa13bc01d14f509d600e8c9684e300745e1426d803a2e02134c01d17fd097600e8aac84b7007457b4257803a2bca125c01d1445092600e8ac6848f007454f4245803a308211bc01d19b508d600e8c5084630074576422f803a3032116c01d0db101e603c82d708020e7c24b849905b200ba115c23b2b1502de03e80b70ece026a114ca2707e6267a0f4c01d0e3a089411381e916b5089e00e8b64844b00745c74223803a2d9400e91e4826f04dc1704085803a30f45528a93044a088c0be8a8307da4e14937859f010a2a8c8db8a96844b00745468c3d152629ec552895d14ba1bd43898a8314664924968867504a6021454b893d236e0892111c01d114a30f45528a8d152629ec52683551506088c2c7859f010a2a5c8db90d7044b2a8cbbd8a9e8447007429986c3114a293433c935f154628cc435870d128a2a7a10ac3b5000908461f68d3283f7007461e8aa7003a30f410681fb0b3a2d0c00e8a97154a2a3454184b10dba04241e98d33086e0da44ae41fb803a16e4469858106d22a5c5538aa5151a29ec0fd843719e21b746c4420d83fa150c45482110b3a1604106421183fa22a42a38543042200742da85b70cfa1a0402588991686090c896820f078a3d0c8ac90f5230244743c3804704ce3eaa108c01d0a62101c2da85b700960884552801d168607ec4718a83152e2a3453d915921ea469c24986c301822adc90f84892009083e00e81fa841b00740ea92072c2e0384b9786d90c42151c474420b803a3f220fec01d0b89079e00e964c83a7007455d41c382d6264a0b0c1611325069e00e961e82cb00740fe415b803a44420aac01d2449054e00e8aa68277197459b41398d9245b2063c0c7106d04967f58fda8247051c45340f98446439a030c061027503d616b81d3073d03ae33b804b0c4a0362071c8d52e3605ac2b184628127038c09c40818ffe552200ec01d0dfe0eac9df858b25b656a4b628c3d227e0e841e980930b5a03ac0408a1f15e22bd455985bd095e1b848eb8aaa810303ac049858b003a44fc1e992db277e1bfc9c7808116de318cba38c5e810303ac00e86ff2b52024c2d6858b227e0f4c04096c50742198491192db277e0eac54a8a3d2e8e054a075c01d0dfe56a404985ad0b165c3c34f92490b1e19849118c3d25b64efc1d5938f18322fbc60b8b6118062b0c60883590dc2196c0ed84af0a66209c0e1860d14b211fc42c92b88127162cb87869f003a020433092232b524b6c0498a5514ae17245294093812600742c5970f0d3e49242c7913f07a60204b6283a10cc2488c61e95a925b64efc9c783fd062e05f40758a3f1476172451c40eba9160b143fe88010ea603ac07a8757013a28c207ad48b239620243fe88410fba1ffc3e582c5153a28bc5448a8f14fe59ec5808675055e49949d192c1014a54f2075c0eb151e47dc53f40eb858a1d5c04e88dc812702049df83ab142a007496d83ab0b165c3c34f913f07a60204b6283a12b5219849118a21187a287c924858f01262b0455f93491579024e1628a1304da1ff46af86e1143502062c5863b003b491c1d58b130d9e4efc00e92db0102) (ReplayFast.packedGroup 6 0x5bc07f807480af015c02c81fc80af0d441a7867500e20ec402b82bb057a02141f492310095015e048805700b20d441a7807111ea0a141d88559041e054c19b86dd273e5dec21a93c506120f4c1a48463019101c602c815300e201649eb807100b20c341a7833704160a1403c86dd06d24c3c883407180b20d3c1868351057601c405488a9013902a602c834f061a0aec03880c30b72163c19b8153049602a414240c38b020cdc0a9824b050a083c054c6dd121d01c605480fd00e102a615d84cb018502760a9824b050a0ef48c8835e80af015c18680a905760af41d880590096078c04e40a981224e7c02c8057061a0ec42ac8d550872027423d821b029a05242dc807503f616ba04ec0c3069d015e02c8091013a468433b833702a6091c1a783090dba183c02b409d86fa016413b833702a6091c105824b01520a14065809c81530cdc1be80a88197054c2c48581063a0cbc22390d6813b0f0416481690395024604e88f500b202444ff809d81221a1402c8153066e1b7414280cb04160c341a78079220e0e8421c836b02dd01e602c809d02a5015e13b865906a2123c2de805902a61c3c129807902560c742298057041d032e14280910d0a01640a983370c1a56941d7960706920d3c12183e70b0a0c2433b977b0bde14240fc80e3235d02461a7805902a61a1406186730122510c14240c382a619cc04240afa356433c212913a8123024404240a9877a5d1a048c34f049601640a983370dba02441d8830d121e027610784530aa207ea048c36908710216125834f049e0cdc02c81530e1e0d2410583e7010a23d41428353058602441d08559065e0274123977b061216fc0a080c906a209acb7787e8813b0b0c1a986c500b2054c1f3824f0dba1c3c2de81db0cb609dc39c81cf0fbe1fa444782ef08fe266a048c05902a6093c19b870f06a60b0c04883090b7e03243f483512cae09da048c059066e054c387977b048e09dc2de865b10de02743df80ef0ec502161a7805902a60d241f3820b0496093c19b86dd05560af447a828506a60b0c0a09625061207fc042842d0692016410583b10ab20244469912d2cba16ba048c32f00b2054c106801b08360c744cb8276810b0ec4219958b065a11aa03cc5bd2e7e2aa202dc16b00f10166057832f187a0d7c19b805b061a032c10888a502fa492408c834906aa0d442c78059063a021429980a904ee0eac9a481f722fa091c18480912ca902a602d830d042216d4924405980b60c3402c80af065e08441a88493069e19d4924858f114a0d2408c8c3d06be030c18496ab224656ec311804b005a11845844059815e0cbc02d830d04220d44249834f0cea49242c78337114a0d24065817d023230f4233934d161211f40548285058612a407588310496111402c809d048d016e1be805a815f070c02dc27706a202bc02d8246815f123c33c830d0e260cdc32f80af2e3a0d2400a834f07c20b1c1f886752ef61a1c184860d0b0a24bc9cd82850cba0d344a0824a80b7016c057c015099a0ff419786f5015e492202dc30d069e094c38986750cb2123c2de83370d825c741a486e3058e528402d832f096630f41af412b837a23044a5405b80b60f042ac805b0256092c2e685bd061a09440f3815304160784485972506be230410c41e7ae3a24dc20f412b8782198c15d971726ca184c4ff405b8cb2123c09583c50576016c2b0843906d2082a02dc48f01965c7402d830d06920d3c30687130cea24bc1e5830882570a1419b824b0256054c065971d061a0d2496b834e8257092c14285bd066e1c3c33885810a5a0f3418682c504a204aa0b7c071078a11ea049c2510125058e2d281b082af15a421f897e826b1bec65840d782c65822066c5890206152465a9383013e040c26084c3059e01ba065c211242502d60168006816316840b789e1004a02cc441409387c645cc90840918b46199cbbd86232d5618049a682730bd1017e011935b024d016636986408043188c23c401f887616b200ac669002a1bd495e4015ab6a49bc95e81e701ae4af491e85b32b6a49bc010847d0e4e101c21b843529664e1c7bb801f016a02141a784d101260f042da9459030a3a6c0278ec50442090402c805f002a06ec3cd879d112a1d040488f1505460a84832409183761e543c8879b019a4ce416a919d07c214d47a8815680bf3b1402f80911fde3e7487c80b7228902468c5889701621b3492b405fa0d63ef47b28e6f016d0166033805900be024409f813520a9024686f907d0196451202fc015026204fc354906c803f56d421a92bd03ce1ab434f923d0b3e16cc7dc817b00be0f14048801f0cbe116423740d782fa0d3c186834906be0c2420a8350804349bc33c957b23a6035cada830d06920d7c1a7847d07c2008206bc211257902a633d93c90422070c38b83b70d56584c054931101ae356408190aa8423070c0f383f90dea0fb422686f108e60f4c2218309069e0d2419b8285065e1b1416187110966592a0f3c68b073a079c37a923d0b6205f41d8846b04210e7637a81e7080e11cc1b941e7889a1bd437886f3090e1a2c23e81e723a60a5a0f3c39d00430c240f3802106a1121e34593bd02f9120e9dc91d32e5d113634586f306bd09d6249848f04ea0b2c1bf844d04ed11fe259942a88f319dc32f86d32e52179c988965d2b99)) (q (ReplayFast.packedGroup 6 0xa6c1318a4f031e054423e9025043a0024028965308ca07840f385cd1d8a00f430681b90f2e4a1c3d3807520463dfc1828fde80eb01d4887400984c6075c13f977d007a183403a8ffb015e3fa48bd800920f101d61d681f91ff224cc1b892c914b1014652793770c525df405c8051024a01d205cd0d120a63dac7e890cb201a43946eb4075a15e3b24028817711623d3a028c0b903721e5c94380511eb23d8c7c88f97001a3e62029c0570b4e1a2c61e80150b561bc40ef847d0d5e0fcc1fd81610cf21c5ca84820f0422098c3318215033605fc527830f0886085c14a8483153607a406489870d0a45e409b805300ea3f9c8b0915f017226fa03ac3ad03d201d41d1801f045d014e7b480531ec1032620c83ad019208a210bc1e104f618c40f38419206203a45a7828d20b6240210ac34103224c0c1474211a0be02840118340841f5e7434e8a9b29c62492106c44306e60ee48b2401f89a215dc00f41e783c2079cbbe829b032d05860b080568417103417e403d9ed63f4401e88d683f708b431741e1803607141438289032d071614d8018837f4034a1590528017253c005408f811e02ca0b1c4c30389048e10a80570246163c2b081e10776247493883eb02be054c0de81a90356110c1b9801d08b605040b181650aee45947f490cf20f24254052841d2a7a265c4164163a4e20fac09183bb02be24740a981910b6a06a41b98fe10cc651d410f825918e60b040f081410ac200741e984430b4a06ac0cc81bd073223f413181fb01fe077420c803d01d61acc4168bb907020b9c7e197a90966240445f8b8b225e0d0a091c1e10776058c02b891d02be054c0cc88d3189a02cc0df86a70d5e241409141fd8a920ae20b1c9112b4a0014877816283c35b4402b411b8df612f42a280ff023613e40f0938083f7096438d86650572594c0864059800a0164901958a83f30cc419e8577046d06c60d8805683cf5df482f41e399c240d20e9c1d30492029c19f41e1887a418a037c8ef00de03ec47584f68317133c0c541db8742156410141cf803634ca0dec1bd02fa0d920dec1950d160bc20cac73d05f905f600d83eb1a6505a610b845082c7569446940cd8792033206bc3b701ad055e33681948273006c95d406d8d8e01b208bc01b086d04362c48b0880d31944034410187c21f5a04ac577012903b62ca8430816316f409c40058866001421c40a3a4a2054a022c39f0e59006e00d82bd02fa011204ec66b03790116025800508660aec918814901d900e636e86e70671006e0ab80b1008a001400a83b1078210bc1d082bb020200e4051810d039e076c0f0859500360aec08b86e7220e0bf418d809d0aee05a4083816283c3096c1cb869506d9076e002810d002a0a9c0028015003602c41d0842f076201140ab8101021a073c16280a305f60bac20b831f089e1b842c88ab91e7e16dc79b41cf800a00540e782e0821b040402287190b0222cc2dc810d031d073e0518005057a0cd419985970d0a012c8c2814703620c32051c35b000a005415582d305ea19cc1f288a30ffe1f2c9f580a30366015a01cc279002e073c37385970071073e00a82ca820316d408041c38b42015a0cec6cb046d058e08b842710aa21049d1831b04621a54117411786ba0ccc34a82568203015c2178685000a04042b982bd009619fc3418045002a0ec40b181170105058e0028573035a1ac41a38082820316cc15e804b0cfe1a0c0ab8045000a00541d8842f00360aec02b8101035a4ffc05986b1004e0d1c22f841313163c046ad849f1e0d040600a8117131604020abc04500ae001488c81628163011400283b10782006c0f480b12cfa0a12058c3b10782006c0f48005002a095414582250506089c136867307ca485413e85810162015a080c40b078e04443398471038501160bd82bd03060114489800500ae057405985b5036902d63ce88950e8501162dc842f057a012c0a7819d00ad006e15d82bd0202006c2c486850d0619fc02585b9039e05ec1e083b1161213ec0ab86b90cca011405a8260839f0af400d804b0cfe1a0c15d858901fe42dc27d8786836f088c145417d800a14bc21941018b1204020b4c0052de5040615d82bd01ba0062002c42d085605f415e80050036012c2c4810102d100160be842b000a0fc40db805707de102a0dbc1b71152015c0e5c3ef0da906f636e8302836f06dc0be842b000a06f433983f107a6101485681c38812103c0889215082506f60be842b000a0fc41e381b787de015a0bec3f100ae0fbc1f581cb006e06dc205842b07a642b40e1803f081e04442208413037a16540be41cb80ae0fac1f883ef08560f4c1ca81c3078e06f422041c3857a10ac23a804a837b0f1c08890ad08760e0c20941b780ae0fac1f883ef081610ac1e9802102220f1c22090ad0876104c2bb84b10b2a04240bec9970dba0c02055d05f13b9002605c81b70f2a1e14253850d01560024a7a416f8b6a02cc0d9405180fa014404d4169a4820c3a0aad793031d054e2db832c82830bdc0aa82d2823312c44168bb905ee0f6c08440ef871e0adc0ed828a81c70b9c17580cb8e7a0ce2064cfed02660b8c7f49125053e44ea061c587294d02a616f831305e23b04170409187ee24cc17083df05f1021617c807985c21cf419a407584da09a41d1837e80e31be43014059878a) (q (ReplayFast.packedGroup 6 0x772125c03b03c2091e4bb8056807f13440df803f0496034c10a847303be07940e384550cb212442de86c3096225443e2883b104a4f42122c03b03c2246c02b42298272015a01dc50309a2091c09781e70dc206fc069824b234a08540e381f70076077423386770c4601c203ac053010501460288244802708a4066812300520f2406980750025007e00f8110845300a4066822781a607b600e857702c9033606681030792012c15c81ed2b8e538c1854177844e066c1144009801205da005c009001505860048160825f002409740fb801203ea064c009019102b600480ac814f0024053401580120052006c009001901660048058831700240c54091801202420dbc009036d038e00480e28153002405440ef801203ba08cc00902310216004808480f3002403c40618012018200ec009003904460048110840f00241034165801205920a0c0090281004e004801284ab00242d74037801200da125c009089d00fe004803e849300242af42478012105a0adc00902b5090e0048410847b002420742378012102a116c009177108a600483da844f00241eb40838012020a112c009078d088e0048cac843f00241e141a78012069a10ec0090749086e004882c8133002404c410b8012042a10cc0090731085e0048390842b00241c7421180120e2a107c0090df9083600484048403002420141fd80120ffa0f8c009063d07a6004831283cf002417d41e580120bc20f0c00905d5077e00482e083bb002416f41cf80120b620e3c00905a5070e00482b6837f002415341b980120a2a0cfc1230171066e094805683331b4c0c1418d86a606320b3c28307ba059a0c6c6e3040a4ec20c1c6231a964d34ad0417f830606320bcc0271f720dea0bbc34307261cf41c7400b803a081c005416786660bb41b7893506b9058615b82af05e10576174868d05e504de38e83a3066904be1cb82d305d616441534129830e0f7c0de412583b2034a08fc49308d103ee4bb809081c3163c2c980170549037e0f8968681b3123c24882b281a7034c00482ca81ab1b4c2c48191033203fc07d88e928da0772069c05701a609c406a803106fd034e18b80d301ab101c1e840d386fe1c9c209817d00ad02ae05585b88193059c12f839a81730ee40af92390172054c0c880c907a606cc50081ac81930ee491c80090172054c09481db0732110c0de815f2806003400e814101920e044168bb905865ea445f87e727620c941028107062a06bc33b85a505ce12cc69d83930cbe1e1a064c0ad002a0ea40ac40b98772015c91c950902a604a2056c28b07520ada024c00700921182053c01d1a6e0592044cfdd053e43f203ec3c5000901d61b1800480e70fa40e7405387a6073a028c0a701a9010e2d08016807b167400b403186d204e2014c1c3002f005c2c080e12c2e071c2ad85b90aa2151c116811f03ca012a00bc0170ab6009405990bd00ad005e00b85810b72051c84c854a802f16042ad8029248616e200ac2b70e7a0cfa006c31306021cf41bc400980ae077c2db8c3d00ae16ac378868b002a077c23e86af0d3e169c1f983fb07a619e438b87270012034c43c814b0ed6012c26881030442110c1b9800d002e0ae4341829b0772083435891671fce457c8b090071f15005e00b80311ec63e047c78f9102623a5c4df4031806241a483c907320ea109424081bb08ae1e5a018c0bd026206e43ce8895006244dc212873e806302f409881b90f3200c44df945322ee44d4286842506723e7c1ae80e90b0a316200bd0d120a6433c86590c91ed6143424f8016801b05e4b74400980ae169c61e80150b561bc40ef847d0d5a1a7c1f983fb0e2e014c0c781970336067c004979d06561a741008f410a5e0bfc26882dd04423b1401e8043214a428482690091f96003485340439d8a0144021807500e601f486090510efa42ea03acfd91fa63edc0978f1080873d7c7b68f73090a010a039c26700fa235c612808880a3405c7aa8faf2022402c1338298807b3abc01e805102623d4c8008fad20061094133807d100d01460dc879b00ea014481b8073206501460dc87970f4e4fa402882671e9101d68158073204d01460dc87970f4e1e543b7829f27d2260c0568f5d094e3d6a01ecf57203640747ff80df1f61002600a80570d1630f4029818f033e16ac37881df08fa066c7648197074205742d385310d5e0fcc1fd83d302c219e438b8a4f00120b7418883c9059a075c98894ab1d8a00f4268854915360124025844b2ca6371411086310cae014485780751d5e4a3c81e8485208501d68689053219614340df4051949e01447eb80b90e0e01d421092eb20a2402c00690ba8173406482e8d29216501d619c8c450b22318a028c42303721ddc18387990fe20d8436085d710d221d48e5838523d20d9201ec05300ae1a2c61e8015031e067c2d383f3032e00241e485ab0d5e0c44a558ec507f64c4416e819b0de211f40b0803d00a2108c1e740519ffa0eb4210902d20a100f6527803d21a2414c86587d1201900f60dc87970ef60f3c6fb84251e19002602b868b187a0054029818f02ba067c0cd81970b4e077c2d586f10d3e0fcc1fd83d302c219e438b829b088600f400481e8807b098c52784d10a9207f402580d91d8a08f401e81b90f2e4a1c02883051f6655bc7dd40519eb255bc7b14009832e) (ReplayFast.packedGroup 6 0x188c18a85bf00021c3c08488fb001a46fc1d640538002008417b867101860e2430686e70b2e014c152858100b60f4c39688c1256e21ec53c88b5015a0e4a029c02105ee165c00080c30712183424983190d8a014c1c986230be20c52029c4b30926165c37386710e1e16f453c865b10d2214445c888b0f4652f465e824d05822b6a000c31900420b7406183b901960b9c17b838905f2015c02182a50966124c373829b00020b14338870f0c1a1b14029888f072621ec31188b50629032e17c82c5007a0c6412180cf0039030e010812305f20b1406182a501960b9c18c8243019f1b1402b809586321b7417b85952102059406980fb0129032e17b802101860a942ca867102460be416286630dce12cc02b809106ca01141c68125220e22fc0a881650742357c064c0d50725030e010812305f20b74021803d03b6114c17386e7017f441c1b240bb82be0fd49ad89628163239c33540ad8c460c52054c2d10696597c1a240a3a686015a04fc021045e0c6c487823081330ed40ce871c812f015c4cc8145036901460108051068501d60e9802080e7080c15283a304f901be04b81850bca128a02cc3a108e6067a029c65b02d900fe09b833511460bf201ac03f062900ce019803502b900ee0658020805f0f4c068809102ee0edc061402180ae01bc0f8803b00a6056c23981b9039e00bc0e1805903d206f4157824f004247040ee406f8076014c0ad81e703d211cc04c405380e6014c0f3805701a607740f08043037e03640e3859102c1014e01780590cbe00ec037822500a6077431186f72f0e5974067892880a7034c01d806f044a079402983b103ce07a404f87e9031a01d204fc1e5005e070c09d81bf02d622ec2d4805680eb23d40dc407380365dec02c406f80de140c04f803b03d2079c371802f0386016410b821101a6197403981e500ea00840ee85bf040a19bc44680a30c7a0dd415882ad037221dc47a85f303be184416387eb24d24914573832906ae438a051c5bf0cde06343f5863c813f00bc0e1824f03c901ce24781c680df1c4c10c890703bd00be02c865f00e602a405680b1097a1b4c051801b078a591c6148293013e07bc025854501fe4bbc037845d030200bc08a80e50d5e47f429540ad8162016401d80208153016401d80a90cee188c09180ac815302a4058c03b02460892054c1e103ba0794337803b03d2081402c81f303720b0c26886ef00e6197c10b81e70246056c362835303be020c00d83c5015246f4922871304a60a4c11986110fd21f94b2581d703de012c3e587db096e04b415482ef0176509a056d1a102b501ce12c80ad00b200ec010803b03d207940ee864b04b201cc0dc81df03ce0d4c08040ad80760892039c059007607cc1124059816201cc05683c5007600f409182250f1a0162058c0ad00e6079401d80b1010608540f081c703ce07a40ef82c700fa0d3448681dd0cee468430686c10cea094c38986ef080e16f406982750cb218f41ba94a10fd622ac28283248163048c03940ad80e6028e01d812302b501ce01d8073014611cc0ad40a380e6006c03fc61f26b101ce03981e1042a01fc05681cf043a006c1d0843507d6015a03fc03b03d2079c37181b906a60b0c0e1810f118e1f64306860f0fc60774b2e81ff064e0c8c083807503ce00ec0f4809903e2075402b4073807607a40dc82c301de070c10a80730146079c1a9807f02b6086c4e081bd00ad01fe01d81e9038606e40f3810f0fb2472c3ef87c105860d4c4638617037e1b242de84070162077c06b871304a246a44a394b524a602fc25b807f2b021f3a058c1530a59028e03981bf0742156410e4073807607a437781b90d92070c2de8711096652d405887d9039e079c36482c306a6043c17783a1043a039c02b815f0146064201dc1e70192078401481bf096601cc0ef813503720b1438986c500760774b3a8831038e124c2c8866d08da12a201dc07303be079437c813503721b1406481e10dc200a40df84b3058a00ec0f881c70332085406987130b7a19648e141358052071c06481e102c60774236866d0b7e04d429881e70dc201cc0ef81bf03ee143c009884303865d5c0694163807607c409a85490426012a09ac03b03e2162408180d101924cc40e893830982058c09a81dc82c7071c01d81f10b120344081925f037e124c064812f03ce07840b0c66d08da524423684930dc2210c28787050be104d60c1846081af06e40ef81c3043a4dd2064c03b03e2420402b4073848e01cc09a8123038606fc10c81cf019208540e3849301ae06e40568057268606f40b0824d0d41035ead38056819300ec0f880730b12058c08183b72b4e309c6ac80c903d6035c0174163824600ec0f885890da6015c9ad815f07ea0b5c03788f920f621e408e8162826b00ec0f8858302ea015a01fc2132ef6006c15f403b80ae010c0f38245039e00ec0f086fb037e0864268803f0cbe092c0ef80d30922015c2d28121026a095c0e181a704a219740d080d128be23fc0f281d703ba09bc2df866f2945068612581df04ae070c1288245034e00ec0f08057024216940df81cf01a606e414d82c5041257a43fe81510fba06bc0d096c884af06fc01d81e1048a073c01f824b03be015c2d284d1024204d436184b104324de40dc8359058a0794aa487370ffa075c9db96950c46)))) (q (q (ReplayFast.packedGroup 6 0x127c8bb401f831e034c3b581ed0a063e5483c90cf140e4252007c007000a0802003c00703620b744698147001d001e16e800506e616d40038a010322063c034959900ae010cb66801f038a5514050871b037a0b5c02e866500be490414b8077075a05a200fc2dd000a0dcc0918fe5052e090a003c2dd000a110c1b98057035a001c1318123043e54248488f8d20e257dc863400785ba00141b98057035a16d400093ff03260a6c38d808f0166097c3328297063205dc2b940058036001408b924b00a2007c01185b50b62163c699800700ae5b3404040238b6a16c40a28a01031e028401193372d9a049a003c01f00a216c4002924b006e001c0c7914100ad001e00084070036045c92585b10b6a10d406982dd009e05240c28221048208ec02b96cd035a02cc013802300f611dc00381051eee46ec569804700a6019c03582912a663e0c3828f8880d73e943828fa080cf06ec3cd87d50f2e4a1c24f80bd1312026c7c38267056a445c14e90fa806f101c00d8005022e492c02885b1003e16d421a82dd025a21f41bb81850482015c43e812d01a6000416e81ad0166009c0118007020a46ec2688037008f27a4875870501f100de03381bb027e04c48a487972106115c7b3401f8002006c02885b50b62001421a83a11a660b740a8817b008e007c0bf84f9269a56840148021047a11040b38157006d007e01480050036492c69980d3003e020c03540518036001408b8d3301a60b7400b88d30b6e0534115800f2de2025c2a1801f08a208da007c5b70362015cb59816f0a863b4a002c2dd001e234c2db80052b1610a4901801900de150c055920500a101be00d800f11a616dc002842905ba562c90180190482005c81d805120be015c0be802100ea0e5c132405183265ba402b400580a200141d8823680a3003c46980510a8600141d8807d002e01bc1118081804214f4040406f801e234c0288543000a0ec41d0807d002e0f4c0698021047a01d4220853d072e0114883865d049e23041b8890306a63b72028c005076201f4007801707a6034c00f806a801f015c00085b50b62163c1e980d305ba05f402196cd0346003c02880050326013c0a482410476480c0508027004611dc00381050c0e46ec4ca823d00ea08dc01b8b3b0111014600780e7008608642d880010b6a5b340be858f07a6034c1d083c50852061401080d9047a01d4220853d046e0e7c32e8081008a093c07681711182224424f8002801f068c2d885b52d9a010c0be83d30322063c1e285b50b62163c069802101b208f403a84410a7a0e7c32e89b703b25ea411788c1105201ba000c001001e022c1b5814d02920cb44698051085200640c881a301390146000800f01160534069836b0052036401088d30b1e0cb400d860d1a6610d4925807508820e8404f80510c4600dc2f880572d9a0dbc0628332813f000400d84350742003c045836b249634cc03a834d0c1a201446382c306e1027692581230419022e44c800e81030cfc19a890f05f9003e014800e80cb441c010835d05ea464412e400f800208a4069800f000200141d8801f00ca163c482812e80cb000400283b101a6003c00f857500fa022c04e817900ca027400080050762034c007801f0aea09549278080813b022c00080050762034c007801f0aea045c0408549029e06a42dc408b800200141d880d3001e007c07f80818102012a007c00f00ad0226010809d0089020601086270c4a000400283b1022e0f4c03e860d00ea01440588036801f034c000807d001e189c4ca80050762045c1e980430272008411e823700ea03b4220406b8042082c11e80750882016e32e80ec808f169402b400f81a6012c00785b70b6a15242a38017000200141d8811707a601f400d8021072e03641cf803922b23cfc87a9181013e011c0ec865d064204ac1b6400f8002003c114832c801f012c09680010036101c0078e531e6a3ae476d80c103821c2405a400f800216e4025812d0d0219f400283b1074201f408b801b05ba1e1c007814301fe03dc0bd822900ae010c0e581ab01e601ac2c680811ce6016c029847d08ee17ec9e9862305b607ea040d49509fa07d42ee8623005a062a035c68108ca4d8431185db01e2083c317405b8036101c9ab8fd51ee202dc85f405380363e14203928f2026446c8a88fa700d6426a007c001003601f4340867d0f0e3e142dc804b025a00141d88117080e0b740a7818f0352575c35c80db007a159c00781cd23c639cc7df901503c609840e0802d0f3611dc4ed87d51fe60ad492b81330112404c172917a80030004010873d0c1a0b740a080530c460c0c37280290662165402d83df11924b2446088bd001a21ec3fd88b5007e0ce48df81f9014d016e01081950001014e00080210e7a1834004805b00a6005202dc1410002034c247800900421cf4091807905fa154c0404053a59a0bf2000c0c300421c3c30682f7071219c402982e7007a00742498001001216f453c865b10d2222c12783648003014c17380c305ba189c000858901150006311831500a60b9c01e801d02ca12c402d83d300a60b9c0b285bf05ee008401e801d0b2a0c6436e80010ce2183416e80d3075a221455c8857058621ec00685f30df607fc054408b8116150c06e956280b70bdc010805305ce00f400e859506321b74338872d117e) (ReplayFast.packedGroup 5 0x8c0a08043003a021400281ed0042024484080390b2a0192011c02900460aac38d800104320094013801d01a6124401094ab0cca0e7cade824d00120efc00a8388804f001432980a2804b089c0014023800a00049cf80a28007015c001801f800a003c09c40038042015c002800105ba000c00f891d12ee4d0c9ad83f502be4e7c19c816f2cb6496c2b9819b05cd007e02b8043003a000c0118003003e05042ca802506660d7401c9106804b015c0a08595000a4204069809105ba1cf40b296f9007d007e02b804305ba00141d09239003e008c1d180848047015c00282dd05ce0be484082c501320252001c0570086001416e86e700060e8491c801f0966024408483b305ed007e03983208007015c021801d0b2612cc00186e7010a441c1b28141030e0422001c50300ae010c10c800500020b7438d891d05a24d0c9ad83f502be06f41268653273e19cc04680bb0142007cb2d82bf24b608e40d980d3023a084c01583450b6611f407a959d0d5a063c224899501ce112c00181730281007e11f95df039a00b4012804c80231a0c33f8786801f0da400240078172015a002c153000e003c2c7815101a600140a0800d091e015c021815f0b4a007404280110746090a008c10b0672037c18c400f80ae234c0028017003a0504003815105ba110c1b9815f001e46042ca8020801f001400680850216034c0a0848f003a0b740f682430a8604dc10380df0075001e01181930742063c008800f0086001c1e982dd000a110c1b98001004e007c81d81bd035e163c2da8fe1008e00dc07f804b044206f402180d305ba001422183730282003400e848f0cea0b0c010853d008a038c41a88c1117e010405288330fba1f9c42084a9023e00cc19281c90a164332023c0d322fa3e548c190cf212a1c14a7f8141003a016c0f340378086089a013c5a514320552011c011001e001c16e800506e6008c2d28a19035e48140fe819100d2010c069871b02465514332801d03da059405781188047003c003801f0246028401181a900be051c4694023803e1c6c09195450142021c332802708ee0094007800500b2004416e8373035e163c2da8fe1004606140078005003e06f4021800707a6034c16e8373028219d401b80af03da0084998873d0f9a100201bc005001a0b0c0698141091e007410c82dd08860dcc000821b045a0b9c18c8cbd242a20d425986c5027a37fc45f8063113d008e00084190ad60c6200fc007000a07f2008d509001e001c0d281ab00860b74002844306e6063c00888d309da007a008c00f000e06940d5804301a60b74002844306e6008c00588d30022007a011cf972302)) (q (ReplayFast.packedGroup 4 0x5640104005800215240028159049100162a3814b029a267400283a10792000c03c800d02160ce4006800300f2056c0a0809300e900160a5814d133a15242a380770006106418781130d6a00140cb8281002100162c0857508120084088853d043e08f425781090281000e00180050f1a00a41d6802106321b74001878d046a0a94010802f1a6e0bda002c2e700520a94259802101c2034c24883190dba000c2398085000a004c2ab87531186252c1b24005800611cc1218389000a16f42df8035072500160018473010a197401080e109220c6436e812b06c9000e074800180020b7400f83a1000e000416e801f03b600cc1be801f0122000401083a3058a0df41d0800305ba01cc1d383190cc61b741b280d3075a0bdc2ca97a9228e23040a88ac50192015a000c023001e00840158017000200dc00e40018002008c015801700060014012802703f219dc075807100aa00b201bc595028100ce091808480570084011800f0b1e009401180010b1e000c2ba8005004e19dc0758071005607e408d802da69a0432015c0050b1e00040118003004e19dc03881230aea010c01e808500c20ce42808141058a05441c340278046048c19a82fd0ee20c0a007c00f00f900960118123010a1b7439e80be8047008c00fc01f00ad008e06980570006) (q (ReplayFast.packedGroup 3 0xe2da80090f1a00a4001800d0016031a006c029001216d43c683b700060074103910b031207f2004c029001a015c002804b001e14c406980210006001c0b2801d03da050439e80d1025201b469b80090db61b9447f8302801f169446986fb0242084c263400d81a6059400e800300421cf409788850ea6230c19d80210006066c01c97a8800b000c0028547029a15240a58021007200a40698007133a059400e873d00f207b419d83d91a6d0016003800501fa0d9cb448056800b000c002832d001a001c2398079058e0f540a088d30b1e03f401086e90ce21cb445e87fb24c600541e4819102a2480411b40078002) (ReplayFast.packedGroup 2 0x14001807f0006000402b817d006206da002c01b0007001c004858900064e0c260810324820744002804b1ace0122001c0090206162400180cd0031000e1db800902061e3400285b50096015c001867f0d0614bc11f8f1723fe1ad40fe86b11331)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33066 : (runProg 6 (evenMask 217) (s33066,get4 s33066 0) p33066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h80 h87 h104 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7040,(R u1 Z4 1)⟩,⟨Z922,Z4708,Z922,Z922⟩,⟨(R Z1603 u87 87),(R Z5531 u102 102),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2658,Z6222,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3794,Z7262,(R u1 Z186 1)⟩,⟨Z1114,(R (R (R Z5009 u15 15) u103 103) u124 124),Z1114,Z1114⟩,⟨(R u4 Z1822 4),(R Z5663 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6390,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z482,(R Z4181 u62 62),Z7502,Z482⟩,⟨Z1326,Z5186,Z1326,Z1326⟩,⟨Z2188,(R Z5855 u62 62),Z2188,Z2188⟩,⟨Z3060,Z6572,Z3060,Z3060⟩⟩,⟨⟨(R u78 Z687 78),Z4448,Z7727,(R u78 Z687 78)⟩,⟨Z1459,(R (R Z5361 u62 62) u102 102),Z1459,Z1459⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6046,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3418,Z6818,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7091,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4918 u15 15) u124 124),Z970,Z970⟩,⟨(R u64 Z1624 64),(R Z5575 u62 62),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2692 u56 56),Z6273,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R Z277 u72 72) u102 102),Z3839,(R Z7404 u80 80),(R (R Z277 u72 72) u102 102)⟩,⟨Z1137,(R Z5046 u15 15),Z1137,Z1137⟩,⟨(R Z1945 u40 40),(R (R (R Z5705 u62 62) u102 102) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2931 121),Z6434,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z538,(R Z4250 u87 87),Z7574,Z538⟩,⟨Z1359,(R Z5229 u87 87),Z1359,Z1359⟩,⟨Z2233,Z5906,Z2233,Z2233⟩,⟨(R Z3207 u128 128),Z6633,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z746,(R (R Z4505 u62 62) u102 102),Z7825,Z746⟩,⟨Z1500,(R Z5406 u62 62),Z1500,Z1500⟩,⟨(R u112 Z2431 112),Z6085,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3477,Z6858,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,Z7124,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4949 u15 15) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1694 65),(R Z5600 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2738 117),(R Z6314 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R Z7431 u80 80),(R u4 Z351 4)⟩,⟨Z1235,Z5106,Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R (R Z5751 u103 103) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z6494,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4305 u62 62),Z7648,(R u4 Z566 4)⟩,⟨Z1386,(R (R Z5275 u62 62) u87 87),Z1386,Z1386⟩,⟨(R Z2268 u48 48),(R Z5969 u80 80),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),Z6690,(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4580 u124 124),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u78 Z1538 78),(R Z5445 u102 102),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6134,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3531,Z6913,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3753,Z7205,(R u4 Z153 4)⟩,⟨(R Z1070 u87 87),(R (R Z4979 u15 15) u102 102),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5627,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6353,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4114 u15 15) u62 62),(R Z7457 u80 80),(R u65 Z430 65)⟩,⟨Z1299,(R (R Z5145 u103 103) u124 124),Z1299,Z1299⟩,⟨Z2161,(R Z5793 u124 124),Z2161,Z2161⟩,⟨(R u57 Z3002 57),Z6525,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4392,Z7690,(R u78 Z629 78)⟩,⟨Z1420,Z5332,Z1420,Z1420⟩,⟨Z2322,Z6001,Z2322,Z2322⟩,⟨Z3357,Z6750,Z3357,Z3357⟩⟩,⟨⟨Z888,(R Z4643 u62 62),Z888,Z888⟩,⟨Z1564,(R Z5501 u62 62),Z1564,Z1564⟩,⟨Z2605,Z6181,Z2605,Z2605⟩,⟨Z3570,Z6966,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7068 u80 80),(R u1 Z12 1)⟩,⟨Z940,(R Z4728 u124 124),Z940,Z940⟩,⟨Z1611,Z5543,Z1611,Z1611⟩,⟨Z2663,(R Z6234 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z208 65),Z3800,Z7288,(R u65 Z208 65)⟩,⟨Z1118,(R Z5015 u15 15),Z1118,Z1118⟩,⟨(R u4 Z1834 4),(R (R Z5670 u62 62) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2916 57),Z6402,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z503,Z4188,Z7510,Z503⟩,⟨Z1331,(R Z5195 u87 87),Z1331,Z1331⟩,⟨Z2196,(R Z5862 u62 62),Z2196,Z2196⟩,⟨(R u64 Z3071 64),Z6590,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4461 u62 62),Z7744,(R u78 Z697 78)⟩,⟨Z1471,(R Z5372 u103 103),Z1471,Z1471⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6054,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3425,Z6827,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7103,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z4923 u15 15) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1633,Z5580,Z1633,Z1633⟩,⟨(R (R Z2716 u100 100) u124 124),Z6285,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3858,(R Z7411 u80 80),(R Z302 u15 15)⟩,⟨Z1155,(R Z5060 u87 87),Z1155,Z1155⟩,⟨(R Z1998 u40 40),(R (R Z5714 u103 103) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2935 121),Z6450,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z544,Z4264,Z7593,Z544⟩,⟨Z1367,(R Z5237 u87 87),Z1367,Z1367⟩,⟨Z2238,Z5923,Z2238,Z2238⟩,⟨(R u64 Z3221 64),Z6641,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z750,(R Z4509 u102 102),Z750,Z750⟩,⟨Z1511,(R (R Z5415 u62 62) u124 124),Z1511,Z1511⟩,⟨Z2440,Z6101,Z2440,Z2440⟩,⟨Z3491,Z6876,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,Z7148,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4960 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1706,(R Z5607 u103 103),Z1706,Z1706⟩,⟨(R u117 Z2744 117),(R Z6322 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3889,(R Z7436 u80 80),(R u1 Z395 1)⟩,⟨(R u121 Z1265 121),Z5114,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5763,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z6502,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4312,Z7657,(R u68 Z586 68)⟩,⟨Z1391,(R (R Z5289 u87 87) u124 124),Z1391,Z1391⟩,⟨(R u112 Z2281 112),Z5977,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨Z833,Z4588,Z833,Z833⟩,⟨(R u78 Z1543 78),Z5465,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6142,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,Z6923,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,Z7227,(R u4 Z157 4)⟩,⟨Z1090,(R Z4983 u15 15),Z1090,Z1090⟩,⟨Z1770,Z5638,Z1770,Z1770⟩,⟨(R u117 Z2788 117),Z6361,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z450,Z4128,(R Z7464 u80 80),Z450⟩,⟨Z1309,Z5151,Z1309,Z1309⟩,⟨Z2171,(R (R Z5814 u62 62) u124 124),Z2171,Z2171⟩,⟨(R u57 Z3012 57),Z6538,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4416 u62 62),Z7695,(R u78 Z634 78)⟩,⟨Z1425,(R Z5340 u102 102),Z1425,Z1425⟩,⟨Z2336,Z6013,Z2336,Z2336⟩,⟨Z3375,(R Z6781 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z897,Z4676,Z897,Z897⟩,⟨Z1580,(R Z5509 u102 102),Z1580,Z1580⟩,⟨Z2609,Z6190,Z2609,Z2609⟩,⟨Z3577,Z6988,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7075 u80 80),(R u1 Z18 1)⟩,⟨Z945,(R Z4732 u62 62),Z945,Z945⟩,⟨(R u64 Z1615 64),Z5551,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2674,Z6249,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z218 65),Z3806,Z7344,(R u65 Z218 65)⟩,⟨Z1123,(R (R Z5026 u15 15) u124 124),Z1123,Z1123⟩,⟨(R u53 Z1879 53),(R (R Z5678 u62 62) u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),Z6410,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,(R Z4202 u87 87),Z7523,Z517⟩,⟨Z1338,(R Z5209 u87 87),Z1338,Z1338⟩,⟨Z2212,(R (R Z5872 u62 62) u124 124),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6602,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4466,Z7773,(R (R u78 Z701 78) u80 80)⟩,⟨Z1476,Z5381,Z1476,Z1476⟩,⟨Z2412,Z6062,Z2412,Z2412⟩,⟨Z3441,Z6832,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7109,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4934 u15 15) u87 87) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1653 u80 80),(R (R Z5587 u102 102) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u53 Z2728 53),(R Z6297 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z329 u72 72) u103 103),Z3862,(R Z7420 u80 80),(R (R Z329 u72 72) u103 103)⟩,⟨Z1185,Z5075,Z1185,Z1185⟩,⟨(R u57 Z2089 57),(R (R Z5729 u103 103) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),Z6465,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4276,Z7633,(R u4 Z551 4)⟩,⟨Z1372,(R (R Z5245 u62 62) u87 87),Z1372,Z1372⟩,⟨Z2242,Z5953,Z2242,Z2242⟩,⟨Z3257,Z6673,Z3257,Z3257⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4546 u62 62) u103 103),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u78 Z1529 78),(R Z5428 u124 124),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u112 Z2481 112),Z6113,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R Z7190 u80 80),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4966 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1724,(R Z5615 u62 62),Z1724,Z1724⟩,⟨(R u117 Z2750 117),(R Z6334 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4062 u15 15),(R Z7441 u80 80),(R u1 Z404 1)⟩,⟨(R u121 Z1274 121),Z5119,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z5776 u124 124),Z2136,Z2136⟩,⟨(R u121 Z2979 121),Z6513,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,(R Z4362 u62 62),Z7669,Z599⟩,⟨Z1396,(R Z5302 u87 87),Z1396,Z1396⟩,⟨Z2302,Z5985,Z2302,Z2302⟩,⟨Z3331,Z6726,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R Z4609 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1548,(R Z5478 u124 124),Z1548,Z1548⟩,⟨Z2576,Z6154,Z2576,Z2576⟩,⟨Z3546,(R Z6935 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,Z7239,(R u68 Z162 68)⟩,⟨Z1101,(R Z4990 u15 15),Z1101,Z1101⟩,⟨Z1788,(R Z5645 u62 62),Z1788,Z1788⟩,⟨(R u53 Z2820 53),Z6369,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z464,(R Z4142 u102 102),(R Z7479 u80 80),Z464⟩,⟨Z1313,Z5157,Z1313,Z1313⟩,⟨Z2179,(R Z5826 u62 62),Z2179,Z2179⟩,⟨(R u121 Z3036 121),Z6550,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z639,(R Z4426 u103 103),Z7703,Z639⟩,⟨Z1441,Z5346,Z1441,Z1441⟩,⟨Z2346,Z6022,Z2346,Z2346⟩,⟨Z3384,(R Z6789 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z905,Z4690,Z905,Z905⟩,⟨Z1586,Z5515,Z1586,Z1586⟩,⟨Z2634,Z6201,Z2634,Z2634⟩,⟨Z3583,Z7005,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7080 u80 80),(R u65 Z23 65)⟩,⟨(R Z966 u87 87),(R (R Z4909 u15 15) u102 102),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u64 Z1619 64),(R Z5563 u124 124),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2688 u56 56),Z6258,(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨Z238,Z3830,Z7367,Z238⟩,⟨Z1127,(R Z5035 u15 15),Z1127,Z1127⟩,⟨(R u117 Z1917 117),(R (R Z5695 u102 102) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2926 57),Z6421,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z526,(R (R Z4242 u87 87) u124 124),Z7534,Z526⟩,⟨Z1344,(R Z5222 u87 87),Z1344,Z1344⟩,⟨Z2225,Z5886,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6617,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z742,(R Z4493 u102 102),Z7789,Z742⟩,⟨Z1496,(R Z5394 u124 124),Z1496,Z1496⟩,⟨(R (R Z2423 u15 15) u48 48),Z6073,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3471,Z6837,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,Z7119,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4940 u15 15) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5596 u62 62) u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u53 Z2734 53),(R Z6305 u80 80),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R Z7425 u80 80),(R u4 Z339 4)⟩,⟨(R u120 Z1221 120),Z5096,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2100 57),(R (R Z5741 u62 62) u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z6480,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,Z7638,(R u4 Z560 4)⟩,⟨Z1377,(R (R (R Z5256 u62 62) u87 87) u102 102),Z1377,Z1377⟩,⟨(R Z2263 u48 48),Z5961,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R Z3261 u128 128),Z6678,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4566,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1533,(R Z5440 u124 124),Z1533,Z1533⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6125,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3505,Z6903,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R Z7198 u80 80),(R u4 Z149 4)⟩,⟨(R u117 Z1058 117),(R Z4974 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1735,Z5620,Z1735,Z1735⟩,⟨(R u53 Z2759 53),(R Z6341 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4088 u15 15),(R Z7449 u80 80),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5128 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z5782,Z2154,Z2154⟩,⟨(R Z2998 u124 124),Z6519,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4376 u102 102),Z7682,(R (R Z621 u14 14) u15 15)⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨Z2318,Z5994,Z2318,Z2318⟩,⟨Z3351,Z6737,Z3351,Z3351⟩⟩,⟨⟨Z869,Z4620,Z869,Z869⟩,⟨Z1557,Z5494,Z1557,Z1557⟩,⟨Z2598,Z6169,Z2598,Z2598⟩,⟨Z3563,(R Z6944 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),Z3787,Z7244,(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1107,(R (R Z4996 u15 15) u102 102),Z1107,Z1107⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5652 u62 62),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6381,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z472 78),Z4160,Z7490,(R u78 Z472 78)⟩,⟨Z1319,Z5171,Z1319,Z1319⟩,⟨Z2184,(R (R Z5835 u62 62) u124 124),Z2184,Z2184⟩,⟨(R u121 Z3040 121),Z6561,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4436,Z7710,(R u78 Z683 78)⟩,⟨(R Z1445 u124 124),Z5351,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R (R (R Z2371 u14 14) u48 48) u62 62),Z6037,(R (R (R Z2371 u14 14) u48 48) u62 62),(R (R (R Z2371 u14 14) u48 48) u62 62)⟩,⟨Z3412,Z6799,Z3412,Z3412⟩⟩,⟨⟨Z914,(R Z4701 u62 62),Z914,Z914⟩,⟨Z1595,(R Z5522 u102 102),Z1595,Z1595⟩,⟨Z2646,Z6213,Z2646,Z2646⟩,⟨Z3589,Z7020,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7041,(R u1 Z5 1)⟩,⟨Z928,(R (R Z4722 u62 62) u124 124),Z928,Z928⟩,⟨(R Z1604 u87 87),(R Z5534 u103 103),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2660,Z6225,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3795,Z7267,(R u65 Z202 65)⟩,⟨Z1115,(R (R (R Z5010 u15 15) u62 62) u103 103),Z1115,Z1115⟩,⟨(R u4 Z1827 4),(R Z5666 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6393,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4182 u62 62),Z7504,(R u78 Z485 78)⟩,⟨Z1328,(R (R Z5190 u62 62) u124 124),Z1328,Z1328⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨Z3061,Z6581,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z688 78),Z4449,Z7728,(R u78 Z688 78)⟩,⟨Z1464,(R Z5362 u102 102),Z1464,Z1464⟩,⟨(R u78 Z2381 78),Z6049,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3420,Z6824,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7092,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4919 u15 15) u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 Z1625 64),Z5576,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u120 Z2693 120),Z6277,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z281,Z3840,(R Z7407 u80 80),Z281⟩,⟨Z1146,(R (R Z5049 u15 15) u62 62),Z1146,Z1146⟩,⟨(R Z1947 u40 40),(R (R Z5706 u102 102) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2932 121),Z6441,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z540,(R Z4252 u87 87),Z7576,Z540⟩,⟨Z1363,(R (R Z5232 u87 87) u124 124),Z1363,Z1363⟩,⟨Z2235,Z5910,Z2235,Z2235⟩,⟨(R Z3208 u128 128),Z6634,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z747,(R (R Z4506 u62 62) u102 102),Z7844,Z747⟩,⟨Z1501,Z5407,Z1501,Z1501⟩,⟨(R u112 Z2433 112),Z6090,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3481,Z6859,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,Z7126,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4950 u15 15) u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1698 65),(R Z5602 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),(R Z6317 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3885,(R Z7432 u80 80),Z387⟩,⟨(R u57 Z1239 57),Z5107,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R (R Z5752 u62 62) u103 103),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2949 57),Z6497,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4306 u62 62),Z7649,(R u68 Z574 68)⟩,⟨Z1387,(R Z5276 u87 87),Z1387,Z1387⟩,⟨(R u112 Z2269 112),(R Z5970 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),Z6692,(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩⟩,⟨⟨Z811,(R Z4582 u62 62),Z811,Z811⟩,⟨Z1539,(R (R Z5452 u62 62) u102 102),Z1539,Z1539⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6137,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3534,Z6915,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,Z7206,(R u4 Z154 4)⟩,⟨Z1076,(R (R Z4980 u15 15) u103 103),Z1076,Z1076⟩,⟨(R Z1762 u100 100),(R Z5629 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6354,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4115 u15 15) u62 62),(R Z7458 u80 80),(R u65 Z431 65)⟩,⟨Z1300,(R (R Z5146 u62 62) u103 103),Z1300,Z1300⟩,⟨Z2164,(R Z5794 u62 62),Z2164,Z2164⟩,⟨(R u57 Z3003 57),Z6526,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4400,Z7692,(R u78 Z631 78)⟩,⟨Z1421,(R Z5337 u124 124),Z1421,Z1421⟩,⟨Z2323,Z6002,Z2323,Z2323⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩,⟨⟨Z892,(R Z4644 u62 62),Z892,Z892⟩,⟨Z1566,(R (R Z5506 u62 62) u124 124),Z1566,Z1566⟩,⟨Z2606,Z6182,Z2606,Z2606⟩,⟨Z3572,Z6967,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R Z7070 u80 80),(R u1 Z13 1)⟩,⟨Z941,(R Z4729 u62 62),Z941,Z941⟩,⟨Z1612,(R Z5548 u124 124),Z1612,Z1612⟩,⟨Z2665,Z6237,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z212 65),Z3801,Z7320,(R u65 Z212 65)⟩,⟨Z1119,(R (R Z5018 u15 15) u124 124),Z1119,Z1119⟩,⟨(R u4 Z1838 4),(R Z5671 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2917 57),Z6405,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z509,(R Z4190 u87 87),Z7512,Z509⟩,⟨Z1335,(R (R Z5206 u62 62) u87 87),Z1335,Z1335⟩,⟨Z2198,(R (R Z5866 u62 62) u124 124),Z2198,Z2198⟩,⟨Z3072,Z6593,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z698 78),(R Z4462 u62 62),Z7746,(R u78 Z698 78)⟩,⟨Z1472,Z5376,Z1472,Z1472⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6057,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3427,Z6829,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7105,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R Z4924 u15 15) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1634,(R (R Z5584 u62 62) u124 124),Z1634,Z1634⟩,⟨(R u53 Z2722 53),Z6286,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3859,(R Z7412 u80 80),(R Z303 u15 15)⟩,⟨Z1182,(R Z5065 u87 87),Z1182,Z1182⟩,⟨(R Z2000 u40 40),(R (R Z5715 u62 62) u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2936 121),Z6453,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z545,(R Z4266 u102 102),Z7598,Z545⟩,⟨Z1368,(R Z5239 u87 87),Z1368,Z1368⟩,⟨Z2239,Z5926,Z2239,Z2239⟩,⟨Z3228,Z6642,Z3228,Z3228⟩⟩,⟨⟨Z751,(R Z4511 u102 102),Z751,Z751⟩,⟨(R (R Z1523 u14 14) u62 62),(R Z5416 u124 124),(R (R Z1523 u14 14) u62 62),(R (R Z1523 u14 14) u62 62)⟩,⟨Z2443,Z6105,Z2443,Z2443⟩,⟨Z3493,Z6878,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,Z7165,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R (R Z4963 u15 15) u124 124),Z1018,Z1018⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z6329 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3891,(R Z7437 u80 80),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R Z5115 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5765 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),Z6503,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4346,Z7660,(R u68 Z587 68)⟩,⟨Z1393,(R (R Z5290 u62 62) u87 87),Z1393,Z1393⟩,⟨(R (R Z2292 u100 100) u124 124),Z5978,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3323,(R Z6716 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),Z4592,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R Z5471 u62 62),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6149,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,(R Z6932 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,Z7229,(R u4 Z158 4)⟩,⟨Z1091,(R Z4985 u15 15),Z1091,Z1091⟩,⟨Z1776,(R Z5640 u124 124),Z1776,Z1776⟩,⟨(R u53 Z2817 53),Z6362,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z456,Z4132,(R Z7466 u80 80),Z456⟩,⟨Z1310,(R Z5154 u124 124),Z1310,Z1310⟩,⟨Z2176,(R Z5815 u124 124),Z2176,Z2176⟩,⟨(R u57 Z3013 57),Z6541,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,Z7700,(R u78 Z635 78)⟩,⟨Z1426,(R Z5341 u103 103),Z1426,Z1426⟩,⟨Z2342,Z6017,Z2342,Z2342⟩,⟨Z3376,(R Z6782 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z899,(R Z4682 u124 124),Z899,Z899⟩,⟨Z1582,(R Z5510 u103 103),Z1582,Z1582⟩,⟨Z2611,Z6193,Z2611,Z2611⟩,⟨Z3579,Z6990,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7077 u80 80),(R u65 Z20 65)⟩,⟨Z952,(R (R Z4904 u15 15) u87 87),Z952,Z952⟩,⟨(R u64 Z1616 64),(R Z5557 u62 62),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2675,Z6253,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z219 65),Z3808,Z7348,(R u65 Z219 65)⟩,⟨Z1124,(R (R Z5027 u15 15) u62 62),Z1124,Z1124⟩,⟨(R u53 Z1885 53),(R Z5679 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),Z6414,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4204 u87 87),Z7527,(R Z518 u15 15)⟩,⟨Z1339,(R (R Z5219 u87 87) u124 124),Z1339,Z1339⟩,⟨Z2219,Z5874,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6609,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4468,Z7778,(R (R u78 Z702 78) u80 80)⟩,⟨Z1484,(R Z5387 u124 124),Z1484,Z1484⟩,⟨Z2413,Z6066,Z2413,Z2413⟩,⟨Z3446,Z6834,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7111,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4935 u15 15) u62 62) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5588 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u53 Z2729 53),(R Z6298 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R (R Z330 u72 72) u87 87) u103 103),Z3866,(R Z7421 u80 80),(R (R (R Z330 u72 72) u87 87) u103 103)⟩,⟨Z1203,Z5080,Z1203,Z1203⟩,⟨(R u57 Z2095 57),(R (R Z5730 u62 62) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6473,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4280,Z7634,(R u4 Z554 4)⟩,⟨Z1373,(R Z5246 u87 87),Z1373,Z1373⟩,⟨Z2245,Z5954,Z2245,Z2245⟩,⟨(R Z3258 u128 128),Z6674,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4547 u62 62) u103 103),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1530,(R Z5429 u62 62),Z1530,Z1530⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6114,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,(R Z7191 u80 80),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z4967 u15 15) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1726,Z5616,Z1726,Z1726⟩,⟨(R u117 Z2751 117),(R Z6336 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4068 u15 15),(R Z7442 u80 80),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5121,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,(R Z5777 u62 62),Z2147,Z2147⟩,⟨(R u121 Z2980 121),Z6514,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z618,(R Z4364 u62 62),Z7671,Z618⟩,⟨Z1398,(R (R (R Z5310 u62 62) u87 87) u124 124),Z1398,Z1398⟩,⟨Z2308,Z5989,Z2308,Z2308⟩,⟨Z3337,Z6731,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R Z4612 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,(R Z5479 u62 62),Z1553,Z1553⟩,⟨Z2581,Z6158,Z2581,Z2581⟩,⟨Z3547,(R Z6939 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3783,Z7240,(R u68 Z165 68)⟩,⟨Z1103,(R (R Z4992 u15 15) u102 102),Z1103,Z1103⟩,⟨Z1789,Z5646,Z1789,Z1789⟩,⟨(R u53 Z2821 53),Z6370,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z465 u14 14),Z4150,(R Z7480 u80 80),(R Z465 u14 14)⟩,⟨Z1314,(R Z5163 u62 62),Z1314,Z1314⟩,⟨Z2180,Z5827,Z2180,Z2180⟩,⟨(R u121 Z3037 121),Z6553,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z640,(R Z4428 u103 103),Z7707,Z640⟩,⟨(R Z1442 u124 124),Z5347,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2347,Z6029,Z2347,Z2347⟩,⟨Z3385,(R Z6791 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨Z1589,Z5516,Z1589,Z1589⟩,⟨Z2635,Z6202,Z2635,Z2635⟩,⟨Z3585,Z7009,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7082,(R u65 Z24 65)⟩,⟨Z967,(R Z4912 u15 15),Z967,Z967⟩,⟨(R u64 Z1621 64),(R Z5564 u62 62),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2689 u56 56),Z6261,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z249 u14 14),Z3833,Z7379,(R Z249 u14 14)⟩,⟨Z1128,(R Z5042 u15 15),Z1128,Z1128⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5697 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z2927 57),Z6422,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z529,(R (R Z4244 u87 87) u124 124),Z7548,Z529⟩,⟨Z1346,(R (R Z5223 u87 87) u102 102),Z1346,Z1346⟩,⟨Z2226,Z5890,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6618,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z743,(R Z4496 u102 102),Z7799,Z743⟩,⟨Z1497,(R Z5395 u62 62),Z1497,Z1497⟩,⟨(R (R Z2426 u15 15) u48 48),Z6074,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3472,Z6845,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,Z7120,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4942 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u1 Z1663 1),(R Z5597 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R Z6306 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R Z7427 u80 80),(R u4 Z340 4)⟩,⟨(R u120 Z1223 120),(R Z5100 u62 62),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2102 57),(R Z5742 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z6485,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4293,Z7639,(R u4 Z561 4)⟩,⟨Z1379,(R (R (R Z5265 u87 87) u103 103) u124 124),Z1379,Z1379⟩,⟨(R Z2264 u48 48),Z5962,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3263,Z6681,Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z4568,(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨(R u78 Z1534 78),(R Z5441 u62 62),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2507,Z6126,Z2507,Z2507⟩,⟨Z3506,Z6906,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3741,(R Z7199 u80 80),(R u4 Z150 4)⟩,⟨(R u117 Z1059 117),(R (R Z4976 u15 15) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1736,(R Z5623 u62 62),Z1736,Z1736⟩,⟨(R u53 Z2760 53),(R Z6342 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4092 u15 15),(R Z7450 u80 80),(R u65 Z424 65)⟩,⟨Z1282,(R Z5129 u102 102),Z1282,Z1282⟩,⟨Z2157,(R (R Z5786 u62 62) u124 124),Z2157,Z2157⟩,⟨Z2999,Z6520,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z626 78),(R Z4380 u103 103),Z7683,(R u78 Z626 78)⟩,⟨Z1415,(R Z5325 u62 62),Z1415,Z1415⟩,⟨Z2319,Z5996,Z2319,Z2319⟩,⟨Z3352,Z6741,Z3352,Z3352⟩⟩,⟨⟨Z882,Z4629,Z882,Z882⟩,⟨Z1558,(R Z5496 u124 124),Z1558,Z1558⟩,⟨Z2600,(R Z6173 u80 80),Z2600,Z2600⟩,⟨Z3564,Z6948,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3789,Z7248,Z175⟩,⟨Z1108,(R (R (R Z5000 u15 15) u62 62) u102 102),Z1108,Z1108⟩,⟨(R Z1815 u100 100),(R (R Z5653 u102 102) u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2843 117),Z6382,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4166,Z7493,(R u78 Z473 78)⟩,⟨Z1320,(R Z5180 u124 124),Z1320,Z1320⟩,⟨Z2185,(R Z5836 u124 124),Z2185,Z2185⟩,⟨(R u121 Z3041 121),Z6562,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4438,Z7714,(R u78 Z684 78)⟩,⟨(R Z1446 u124 124),(R Z5353 u102 102),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),(R Z6041 u80 80),(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩,⟨Z3413,Z6801,Z3413,Z3413⟩⟩,⟨⟨Z915,(R Z4702 u62 62),Z915,Z915⟩,⟨Z1598,(R Z5523 u102 102),Z1598,Z1598⟩,⟨Z2647,Z6214,Z2647,Z2647⟩,⟨Z3591,Z7031,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,Z7042,(R u1 Z6 1)⟩,⟨Z935,(R (R Z4724 u62 62) u124 124),Z935,Z935⟩,⟨(R Z1605 u87 87),(R (R Z5539 u103 103) u124 124),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2661,Z6226,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3797,Z7283,(R u65 Z206 65)⟩,⟨Z1116,(R Z5012 u15 15),Z1116,Z1116⟩,⟨(R u4 Z1828 4),(R Z5667 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6394,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z490,(R Z4183 u62 62),Z7508,Z490⟩,⟨Z1329,(R Z5191 u124 124),Z1329,Z1329⟩,⟨Z2193,(R (R Z5860 u62 62) u124 124),Z2193,Z2193⟩,⟨(R u64 Z3069 64),Z6582,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4452,Z7730,(R u78 Z695 78)⟩,⟨Z1469,(R (R Z5370 u103 103) u124 124),Z1469,Z1469⟩,⟨(R u78 Z2384 78),Z6050,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3422,Z6825,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z7093,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4920 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1626 64),(R Z5578 u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u120 Z2699 120),Z6278,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z291,Z3841,(R Z7408 u80 80),Z291⟩,⟨Z1151,(R (R (R Z5054 u15 15) u62 62) u124 124),Z1151,Z1151⟩,⟨Z1949,(R (R Z5707 u62 62) u102 102),Z1949,Z1949⟩,⟨(R u121 Z2933 121),Z6442,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z541,Z4256,Z7584,Z541⟩,⟨Z1364,(R (R Z5233 u62 62) u87 87),Z1364,Z1364⟩,⟨Z2236,Z5914,Z2236,Z2236⟩,⟨Z3209,Z6637,Z3209,Z3209⟩⟩,⟨⟨Z748,(R (R Z4507 u62 62) u102 102),Z7846,Z748⟩,⟨Z1502,(R Z5410 u62 62),Z1502,Z1502⟩,⟨(R u112 Z2434 112),Z6093,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,Z6861,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,Z7128,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4951 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1700 65),(R (R Z5605 u103 103) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),(R Z6318 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R Z7434 u80 80),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5109,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z5753,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),Z6498,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4308 u62 62),Z7655,(R u68 Z580 68)⟩,⟨Z1389,(R (R Z5282 u87 87) u124 124),Z1389,Z1389⟩,⟨Z2272,Z5973,Z2272,Z2272⟩,⟨Z3317,Z6694,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4584 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1540 78),(R Z5458 u103 103),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6138,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3536,Z6919,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3757,Z7215,(R u4 Z155 4)⟩,⟨Z1087,(R Z4981 u15 15),Z1087,Z1087⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5630 u62 62),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u117 Z2784 117),Z6357,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,(R (R Z4116 u15 15) u62 62),(R Z7461 u80 80),Z436⟩,⟨Z1302,(R Z5147 u103 103),Z1302,Z1302⟩,⟨Z2166,Z5802,Z2166,Z2166⟩,⟨(R u57 Z3010 57),Z6533,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4410 u124 124),Z7693,(R u78 Z632 78)⟩,⟨Z1422,(R Z5338 u62 62),Z1422,Z1422⟩,⟨Z2325,Z6009,Z2325,Z2325⟩,⟨Z3372,Z6755,Z3372,Z3372⟩⟩,⟨⟨Z894,Z4673,Z894,Z894⟩,⟨Z1568,(R Z5507 u124 124),Z1568,Z1568⟩,⟨Z2607,Z6185,Z2607,Z2607⟩,⟨Z3574,Z6978,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R Z7071 u80 80),(R u1 Z14 1)⟩,⟨Z942,(R Z4730 u62 62),Z942,Z942⟩,⟨(R u64 Z1613 64),(R Z5549 u62 62),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2666,Z6241,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3803,Z7323,(R u65 Z213 65)⟩,⟨Z1121,(R (R Z5019 u15 15) u62 62),Z1121,Z1121⟩,⟨Z1871,(R Z5675 u102 102),Z1871,Z1871⟩,⟨(R u57 Z2918 57),Z6406,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4198 u87 87),Z7514,(R Z514 u15 15)⟩,⟨Z1336,(R Z5207 u87 87),Z1336,Z1336⟩,⟨Z2207,(R Z5867 u124 124),Z2207,Z2207⟩,⟨Z3076,Z6594,Z3076,Z3076⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4463 u62 62),Z7760,(R (R u78 Z699 78) u80 80)⟩,⟨Z1473,(R Z5379 u124 124),Z1473,Z1473⟩,⟨(R u78 Z2393 78),Z6058,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3428,Z6830,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3680,Z7107,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z4927 u15 15) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1637,(R Z5585 u124 124),Z1637,Z1637⟩,⟨(R u53 Z2726 53),(R Z6293 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3860,(R Z7418 u80 80),(R Z306 u15 15)⟩,⟨Z1183,(R (R Z5071 u62 62) u87 87),Z1183,Z1183⟩,⟨(R Z2001 u40 40),(R (R Z5722 u103 103) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2937 121),Z6461,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,Z4274,Z7601,Z546⟩,⟨Z1369,(R Z5241 u87 87),Z1369,Z1369⟩,⟨Z2240,Z5934,Z2240,Z2240⟩,⟨Z3237,Z6645,Z3237,Z3237⟩⟩,⟨⟨(R Z752 u80 80),(R Z4520 u103 103),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1527,(R Z5417 u62 62),Z1527,Z1527⟩,⟨Z2446,(R Z6109 u80 80),Z2446,Z2446⟩,⟨Z3495,Z6884,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,(R Z7188 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z4964 u15 15) u62 62),Z1023,Z1023⟩,⟨Z1717,Z5611,Z1717,Z1717⟩,⟨(R u117 Z2747 117),(R Z6330 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3892,(R Z7439 u80 80),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5116 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5766 u62 62),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),Z6505,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4348,Z7663,(R u68 Z592 68)⟩,⟨Z1394,(R Z5291 u87 87),Z1394,Z1394⟩,⟨Z2295,Z5981,Z2295,Z2295⟩,⟨Z3325,Z6719,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),Z4600,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),Z5472,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2560,Z6150,Z2560,Z2560⟩,⟨Z3543,(R Z6933 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,Z7233,(R u68 Z159 68)⟩,⟨Z1093,(R (R Z4988 u15 15) u124 124),Z1093,Z1093⟩,⟨Z1782,(R Z5641 u62 62),Z1782,Z1782⟩,⟨(R u53 Z2818 53),Z6365,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4138,(R Z7470 u80 80),(R Z461 u14 14)⟩,⟨Z1311,(R Z5155 u62 62),Z1311,Z1311⟩,⟨Z2177,(R Z5816 u62 62),Z2177,Z2177⟩,⟨(R u57 Z3014 57),Z6542,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z637,(R Z4422 u102 102),Z7701,Z637⟩,⟨Z1431,Z5342,Z1431,Z1431⟩,⟨Z2344,Z6018,Z2344,Z2344⟩,⟨Z3378,(R Z6786 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z901,(R Z4686 u62 62),Z901,Z901⟩,⟨Z1583,Z5511,Z1583,Z1583⟩,⟨Z2622,Z6194,Z2622,Z2622⟩,⟨Z3581,Z6997,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7078 u80 80),(R u65 Z21 65)⟩,⟨Z958,(R Z4905 u15 15),Z958,Z958⟩,⟨Z1617,Z5558,Z1617,Z1617⟩,⟨Z2680,Z6254,Z2680,Z2680⟩⟩,⟨⟨Z225,Z3809,Z7349,Z225⟩,⟨Z1125,(R Z5030 u15 15),Z1125,Z1125⟩,⟨(R u53 Z1891 53),(R (R Z5684 u102 102) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2922 57),Z6417,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z523,(R Z4216 u87 87),Z7528,Z523⟩,⟨Z1340,(R (R Z5220 u62 62) u87 87),Z1340,Z1340⟩,⟨Z2222,Z5878,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6610,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4480 u102 102),Z7780,(R u78 Z703 78)⟩,⟨Z1487,(R Z5388 u62 62),Z1487,Z1487⟩,⟨Z2415,Z6069,Z2415,Z2415⟩,⟨Z3469,Z6835,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,Z7114,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4936 u15 15) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5589 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u53 Z2731 53),(R Z6301 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R (R Z332 u72 72) u87 87) u103 103),Z3868,(R Z7423 u80 80),(R (R (R Z332 u72 72) u87 87) u103 103)⟩,⟨(R Z1207 u56 56),(R Z5085 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2097 57),(R Z5738 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2941 121),Z6477,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4282,Z7635,(R u4 Z555 4)⟩,⟨Z1374,(R (R Z5248 u87 87) u102 102),Z1374,Z1374⟩,⟨Z2250,Z5957,Z2250,Z2250⟩,⟨(R Z3259 u128 128),Z6676,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4548 u62 62) u103 103),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1531,Z5430,Z1531,Z1531⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6117,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3501,Z6897,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R Z7193 u80 80),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R Z4969 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1729,Z5617,Z1729,Z1729⟩,⟨(R u117 Z2752 117),(R Z6337 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4072 u15 15),(R Z7444 u80 80),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5125 u62 62),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z5778,Z2149,Z2149⟩,⟨(R u121 Z2981 121),Z6517,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z619,Z4368,Z7678,Z619⟩,⟨Z1401,(R (R Z5311 u87 87) u124 124),Z1401,Z1401⟩,⟨Z2310,Z5990,Z2310,Z2310⟩,⟨Z3339,(R Z6733 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z859,(R Z4614 u62 62),Z859,Z859⟩,⟨Z1554,Z5482,Z1554,Z1554⟩,⟨Z2582,Z6161,Z2582,Z2582⟩,⟨Z3548,(R Z6942 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3784,Z7241,(R u68 Z166 68)⟩,⟨Z1104,(R (R Z4993 u15 15) u102 102),Z1104,Z1104⟩,⟨Z1791,(R (R Z5650 u62 62) u124 124),Z1791,Z1791⟩,⟨(R u53 Z2822 53),Z6373,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4156,(R Z7483 u80 80),(R Z466 u14 14)⟩,⟨Z1316,(R Z5169 u124 124),Z1316,Z1316⟩,⟨Z2182,(R Z5830 u62 62),Z2182,Z2182⟩,⟨(R u121 Z3038 121),Z6557,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z641,Z4430,Z7708,Z641⟩,⟨(R Z1443 u124 124),(R Z5349 u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2348,Z6033,Z2348,Z2348⟩,⟨Z3386,Z6794,Z3386,Z3386⟩⟩,⟨⟨Z911,(R Z4697 u124 124),Z911,Z911⟩,⟨Z1591,(R Z5519 u62 62),Z1591,Z1591⟩,⟨Z2639,Z6205,Z2639,Z2639⟩,⟨Z3586,Z7014,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7083,(R u65 Z25 65)⟩,⟨(R Z968 u87 87),(R Z4913 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u64 Z1622 64),Z5565,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2690,Z6262,Z2690,Z2690⟩⟩,⟨⟨(R Z250 u14 14),Z3835,(R Z7400 u80 80),(R Z250 u14 14)⟩,⟨Z1134,(R (R Z5044 u15 15) u124 124),Z1134,Z1134⟩,⟨Z1931,(R (R Z5700 u62 62) u102 102),Z1931,Z1931⟩,⟨(R u57 Z2929 57),Z6429,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z531,(R (R Z4246 u62 62) u87 87),Z7561,Z531⟩,⟨Z1348,(R Z5225 u87 87),Z1348,Z1348⟩,⟨Z2230,(R Z5894 u80 80),Z2230,Z2230⟩,⟨(R Z3205 u128 128),Z6621,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z744,(R (R Z4502 u102 102) u124 124),Z7808,Z744⟩,⟨Z1498,Z5396,Z1498,Z1498⟩,⟨(R u112 Z2428 112),Z6081,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3473,Z6851,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,Z7121,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4944 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1689 65),(R Z5598 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R Z6309 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R Z7429 u80 80),(R u4 Z345 4)⟩,⟨(R u120 Z1226 120),(R Z5103 u102 102),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u121 Z2112 121),(R (R Z5745 u62 62) u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2945 121),Z6486,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4302 u124 124),Z7640,(R u4 Z563 4)⟩,⟨Z1381,(R (R (R Z5266 u62 62) u87 87) u103 103),Z1381,Z1381⟩,⟨(R Z2265 u48 48),Z5965,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u64 Z3271 64),Z6682,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z4569,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨(R u78 Z1536 78),Z5442,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6129,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z6908,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3745,(R Z7200 u80 80),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),(R (R Z4977 u15 15) u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1746,Z5624,Z1746,Z1746⟩,⟨(R u53 Z2763 53),Z6349,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4100 u15 15),(R Z7454 u80 80),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5135 u102 102) u124 124),Z1288,Z1288⟩,⟨Z2159,(R Z5787 u124 124),Z2159,Z2159⟩,⟨(R u57 Z3000 57),Z6521,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4384,Z7688,(R u78 Z627 78)⟩,⟨Z1418,Z5326,Z1418,Z1418⟩,⟨Z2320,Z5997,Z2320,Z2320⟩,⟨Z3353,Z6745,Z3353,Z3353⟩⟩,⟨⟨Z885,(R Z4641 u62 62),Z885,Z885⟩,⟨Z1560,(R Z5497 u62 62),Z1560,Z1560⟩,⟨Z2601,(R Z6174 u80 80),Z2601,Z2601⟩,⟨Z3566,Z6955,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3792,Z7260,(R u1 Z176 1)⟩,⟨Z1110,(R (R Z5001 u15 15) u102 102),Z1110,Z1110⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R (R Z5660 u102 102) u103 103) u124 124),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6385,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4169,Z7497,(R u78 Z478 78)⟩,⟨Z1322,(R Z5181 u62 62),Z1322,Z1322⟩,⟨Z2186,(R Z5837 u62 62),Z2186,Z2186⟩,⟨(R Z3050 u124 124),Z6569,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4440,Z7723,(R u78 Z685 78)⟩,⟨Z1447,(R Z5354 u102 102),Z1447,Z1447⟩,⟨(R u112 Z2375 112),(R Z6042 u80 80),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3415,Z6803,Z3415,Z3415⟩⟩,⟨⟨Z916,(R Z4704 u62 62),Z916,Z916⟩,⟨(R Z1600 u87 87),(R (R Z5529 u102 102) u124 124),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2648,Z6217,Z2648,Z2648⟩,⟨Z3593,(R Z7038 u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7048,(R u1 Z9 1)⟩,⟨Z938,(R Z4726 u124 124),Z938,Z938⟩,⟨Z1606,(R (R Z5540 u62 62) u103 103),Z1606,Z1606⟩,⟨Z2662,(R Z6233 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3799,Z7287,(R u65 Z207 65)⟩,⟨Z1117,(R Z5013 u15 15),Z1117,Z1117⟩,⟨(R u4 Z1833 4),(R (R Z5669 u102 102) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6401,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z493,Z4186,Z7509,Z493⟩,⟨Z1330,(R Z5192 u62 62),Z1330,Z1330⟩,⟨Z2194,(R Z5861 u124 124),Z2194,Z2194⟩,⟨(R u64 Z3070 64),Z6588,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4460 u124 124),Z7738,(R u78 Z696 78)⟩,⟨Z1470,(R (R Z5371 u62 62) u103 103),Z1470,Z1470⟩,⟨(R u112 Z2386 112),Z6053,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z6826,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7100,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z4922 u15 15) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1627,(R Z5579 u62 62),Z1627,Z1627⟩,⟨(R u120 Z2705 120),Z6282,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z297,Z3854,(R Z7409 u80 80),Z297⟩,⟨Z1153,(R (R Z5056 u15 15) u62 62),Z1153,Z1153⟩,⟨Z1995,(R Z5709 u103 103),Z1995,Z1995⟩,⟨(R u121 Z2934 121),Z6449,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z543,Z4262,Z7586,Z543⟩,⟨Z1365,(R Z5234 u87 87),Z1365,Z1365⟩,⟨Z2237,Z5922,Z2237,Z2237⟩,⟨Z3211,Z6638,Z3211,Z3211⟩⟩,⟨⟨Z749,(R (R Z4508 u62 62) u102 102),Z7849,Z749⟩,⟨Z1505,Z5411,Z1505,Z1505⟩,⟨(R u112 Z2437 112),Z6094,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,Z6865,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,Z7133,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4952 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1703 65),(R (R Z5606 u62 62) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2742 117),(R Z6321 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3887,(R Z7435 u80 80),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5113 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5759 u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z6501,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,Z7656,(R u68 Z581 68)⟩,⟨Z1390,(R (R Z5283 u62 62) u87 87),Z1390,Z1390⟩,⟨(R u112 Z2275 112),Z5974,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,Z6702,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),Z4587,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u78 Z1542 78),(R (R Z5462 u62 62) u103 103),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6141,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,Z6920,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,Z7220,(R u4 Z156 4)⟩,⟨Z1088,(R Z4982 u15 15),Z1088,Z1088⟩,⟨Z1765,Z5631,Z1765,Z1765⟩,⟨(R u117 Z2786 117),Z6358,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,(R Z4122 u87 87),(R Z7463 u80 80),Z440⟩,⟨Z1305,Z5148,Z1305,Z1305⟩,⟨Z2167,(R Z5809 u62 62),Z2167,Z2167⟩,⟨(R u57 Z3011 57),Z6537,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4414 u62 62),Z7694,(R u78 Z633 78)⟩,⟨Z1423,Z5339,Z1423,Z1423⟩,⟨Z2334,Z6010,Z2334,Z2334⟩,⟨Z3373,Z6759,Z3373,Z3373⟩⟩,⟨⟨Z895,Z4674,Z895,Z895⟩,⟨Z1571,(R Z5508 u62 62),Z1571,Z1571⟩,⟨Z2608,Z6189,Z2608,Z2608⟩,⟨Z3575,Z6982,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7072 u80 80),(R u1 Z15 1)⟩,⟨Z943,(R Z4731 u62 62),Z943,Z943⟩,⟨Z1614,Z5550,Z1614,Z1614⟩,⟨Z2668,Z6245,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3805,Z7334,(R u65 Z214 65)⟩,⟨Z1122,(R Z5023 u15 15),Z1122,Z1122⟩,⟨(R u53 Z1874 53),(R (R Z5677 u102 102) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2919 57),Z6409,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4200 u87 87),Z7518,(R Z515 u15 15)⟩,⟨Z1337,(R Z5208 u87 87),Z1337,Z1337⟩,⟨Z2210,(R Z5868 u62 62),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6601,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4464 u62 62),Z7761,(R (R u78 Z700 78) u80 80)⟩,⟨Z1475,(R Z5380 u62 62),Z1475,Z1475⟩,⟨Z2401,Z6061,Z2401,Z2401⟩,⟨Z3430,Z6831,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7108,(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z4931 u15 15) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1643,(R Z5586 u62 62),Z1643,Z1643⟩,⟨(R u53 Z2727 53),(R Z6294 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),Z3861,(R Z7419 u80 80),(R (R Z328 u72 72) u87 87)⟩,⟨Z1184,(R Z5072 u87 87),Z1184,Z1184⟩,⟨(R u57 Z2086 57),(R (R Z5723 u62 62) u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),Z6462,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4275,Z7627,(R u4 Z548 4)⟩,⟨Z1370,(R (R Z5244 u87 87) u124 124),Z1370,Z1370⟩,⟨Z2241,Z5946,Z2241,Z2241⟩,⟨Z3256,Z6646,Z3256,Z3256⟩⟩,⟨⟨(R Z753 u80 80),(R Z4524 u103 103),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1528,Z5418,Z1528,Z1528⟩,⟨(R Z2453 u103 103),(R Z6110 u80 80),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3496,(R Z6886 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R Z7189 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4965 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1720,(R Z5614 u124 124),Z1720,Z1720⟩,⟨(R u117 Z2748 117),(R Z6333 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3954,(R Z7440 u80 80),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),Z5117,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z5767,Z2131,Z2131⟩,⟨(R u121 Z2978 121),Z6506,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4360 u124 124),Z7665,(R Z595 u80 80)⟩,⟨Z1395,(R Z5298 u87 87),Z1395,Z1395⟩,⟨Z2299,Z5982,Z2299,Z2299⟩,⟨Z3327,Z6720,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1546 78),Z5475,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2573,Z6153,Z2573,Z2573⟩,⟨Z3545,(R Z6934 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,Z7238,(R u68 Z161 68)⟩,⟨Z1098,(R (R Z4989 u15 15) u62 62),Z1098,Z1098⟩,⟨Z1787,Z5642,Z1787,Z1787⟩,⟨(R u53 Z2819 53),Z6366,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4140,(R Z7472 u80 80),(R Z462 u14 14)⟩,⟨Z1312,Z5156,Z1312,Z1312⟩,⟨Z2178,(R Z5825 u124 124),Z2178,Z2178⟩,⟨(R u57 Z3015 57),Z6549,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z638,(R Z4424 u102 102),Z7702,Z638⟩,⟨Z1432,Z5344,Z1432,Z1432⟩,⟨Z2345,Z6021,Z2345,Z2345⟩,⟨Z3382,(R Z6788 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z903,(R Z4688 u62 62),Z903,Z903⟩,⟨Z1585,Z5513,Z1585,Z1585⟩,⟨Z2623,Z6197,Z2623,Z2623⟩,⟨Z3582,Z7004,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7079 u80 80),(R u65 Z22 65)⟩,⟨(R Z964 u87 87),(R Z4908 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1618,Z5560,Z1618,Z1618⟩,⟨Z2681,Z6257,Z2681,Z2681⟩⟩,⟨⟨Z228,Z3823,Z7351,Z228⟩,⟨Z1126,(R (R Z5034 u15 15) u62 62),Z1126,Z1126⟩,⟨(R u117 Z1914 117),(R (R Z5685 u62 62) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2924 57),Z6418,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z525,(R Z4230 u87 87),Z7531,Z525⟩,⟨Z1341,(R Z5221 u87 87),Z1341,Z1341⟩,⟨Z2224,Z5882,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6614,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4492 u102 102),Z7787,(R (R u78 Z704 78) u80 80)⟩,⟨Z1495,Z5389,Z1495,Z1495⟩,⟨Z2418,Z6070,Z2418,Z2418⟩,⟨Z3470,Z6836,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3707,Z7116,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z4939 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5592 u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u53 Z2732 53),(R Z6302 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,(R Z7424 u80 80),(R u4 Z335 4)⟩,⟨(R Z1208 u56 56),(R Z5086 u62 62),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2099 57),(R (R Z5740 u103 103) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),Z6478,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4284,Z7636,(R u4 Z557 4)⟩,⟨Z1375,(R (R Z5249 u87 87) u102 102),Z1375,Z1375⟩,⟨Z2258,Z5958,Z2258,Z2258⟩,⟨(R Z3260 u128 128),Z6677,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z4556,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z5437,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6121,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3503,(R Z6902 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3738,(R Z7197 u80 80),(R u4 Z148 4)⟩,⟨(R u117 Z1056 117),(R Z4973 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1734,Z5619,Z1734,Z1734⟩,⟨Z2753,(R Z6338 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4080 u15 15) u103 103),(R Z7448 u80 80),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5126,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z5781 u62 62),Z2151,Z2151⟩,⟨(R u121 Z2982 121),Z6518,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4372,Z7679,(R (R Z620 u14 14) u15 15)⟩,⟨Z1404,(R (R Z5312 u62 62) u87 87),Z1404,Z1404⟩,⟨Z2316,Z5993,Z2316,Z2316⟩,⟨Z3341,Z6734,Z3341,Z3341⟩⟩,⟨⟨Z864,(R Z4616 u62 62),Z864,Z864⟩,⟨Z1555,(R Z5486 u62 62),Z1555,Z1555⟩,⟨Z2585,Z6162,Z2585,Z2585⟩,⟨Z3550,(R Z6943 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,Z7243,(R u68 Z171 68)⟩,⟨Z1105,(R (R Z4994 u15 15) u102 102),Z1105,Z1105⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5651 u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6374,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z467 78),Z4158,(R Z7484 u80 80),(R u78 Z467 78)⟩,⟨Z1317,(R Z5170 u62 62),Z1317,Z1317⟩,⟨Z2183,Z5831,Z2183,Z2183⟩,⟨(R u121 Z3039 121),Z6558,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z651,Z4432,Z7709,Z651⟩,⟨(R Z1444 u124 124),(R Z5350 u62 62),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2353,Z6034,Z2353,Z2353⟩,⟨Z3390,Z6798,Z3390,Z3390⟩⟩,⟨⟨Z913,(R Z4700 u124 124),Z913,Z913⟩,⟨Z1592,Z5520,Z1592,Z1592⟩,⟨Z2645,Z6206,Z2645,Z2645⟩,⟨Z3587,Z7018,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7084,(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R Z4915 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1623,(R Z5574 u124 124),Z1623,Z1623⟩,⟨(R Z2691 u56 56),Z6265,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u78 Z262 78),Z3837,(R Z7401 u80 80),(R u78 Z262 78)⟩,⟨Z1135,(R (R Z5045 u15 15) u62 62),Z1135,Z1135⟩,⟨Z1942,(R Z5701 u102 102),Z1942,Z1942⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z535,(R (R Z4248 u62 62) u87 87),Z7567,Z535⟩,⟨Z1349,(R Z5227 u87 87),Z1349,Z1349⟩,⟨Z2232,Z5898,Z2232,Z2232⟩,⟨(R Z3206 u128 128),Z6622,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z745,(R (R Z4504 u102 102) u124 124),Z7813,Z745⟩,⟨Z1499,(R Z5405 u124 124),Z1499,Z1499⟩,⟨(R u112 Z2430 112),Z6082,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3475,Z6853,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3715,Z7123,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4946 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1692 65),(R Z5599 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2737 117),(R Z6310 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R Z7430 u80 80),(R u4 Z346 4)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5105,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R u121 Z2115 121),(R (R (R Z5750 u62 62) u103 103) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2946,Z6493,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),(R Z4304 u124 124),Z7641,(R u4 Z564 4)⟩,⟨Z1384,(R Z5269 u87 87),Z1384,Z1384⟩,⟨(R Z2267 u48 48),Z5966,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),Z6689,(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z4572,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1537,(R Z5444 u102 102),Z1537,Z1537⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6130,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,Z6910,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3749,Z7204,(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4978 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5626,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6350,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4112 u15 15) u124 124),(R Z7456 u80 80),(R u65 Z428 65)⟩,⟨Z1296,(R Z5137 u102 102),Z1296,Z1296⟩,⟨Z2160,(R Z5788 u62 62),Z2160,Z2160⟩,⟨(R u57 Z3001 57),Z6522,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4388,Z7689,(R u78 Z628 78)⟩,⟨Z1419,Z5327,Z1419,Z1419⟩,⟨Z2321,Z5998,Z2321,Z2321⟩,⟨Z3355,(R Z6749 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z887,(R Z4642 u62 62),Z887,Z887⟩,⟨Z1562,Z5498,Z1562,Z1562⟩,⟨Z2602,Z6177,Z2602,Z2602⟩,⟨Z3568,Z6960,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3793,Z7261,(R u1 Z180 1)⟩,⟨Z1113,(R (R Z5006 u15 15) u103 103),Z1113,Z1113⟩,⟨(R Z1817 u103 103),(R (R (R Z5661 u62 62) u102 102) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6386,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4178 u124 124),Z7501,(R u78 Z479 78)⟩,⟨Z1325,Z5182,Z1325,Z1325⟩,⟨Z2187,(R Z5854 u124 124),Z2187,Z2187⟩,⟨(R u64 Z3057 64),Z6570,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4446,Z7724,(R u78 Z686 78)⟩,⟨Z1450,(R (R Z5360 u102 102) u124 124),Z1450,Z1450⟩,⟨(R u112 Z2377 112),Z6045,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,Z6807,Z3417,Z3417⟩⟩,⟨⟨Z917,Z4706,Z917,Z917⟩,⟨(R Z1601 u87 87),(R (R Z5530 u62 62) u102 102),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2649,Z6218,Z2649,Z2649⟩,⟨Z3594,Z7039,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33066 ok33066)
