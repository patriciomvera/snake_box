import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s41881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 8117360117232259432486) (lf 90117)) (node (lf 12148088997) (lf 1117015861950873696) (lf 12148088997) (lf 12148088997)) (node (lf 7047028807) (lf 1144046255204073526) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 15571116136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384593) (lf 3440993) (lf 114362497499206) (lf 1384593)) (node (lf 129753781928076) (lf 102258474139676) (lf 129753781928076) (lf 129753781928076)) (node (lf 62127843418129) (lf 9298194958719975735382) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676941) (lf 5682272792713718054926) (lf 15906676941) (lf 15906676941))) (node (node (lf 801725406134829203) (lf 117656804573212) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 31339638464533) (lf 9297969756748374245422) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1022418280012775438) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 7674566191972782178324) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521685) (lf 102263507337270) (lf 51129505521685) (lf 51129505521685)) (node (lf 1423205656064114716) (lf 8855355988668131672116) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332690018385) (lf 1022438072698765348) (lf 53332690018385) (lf 53332690018385)) (node (lf 16980476124) (lf 8117504223624242528278) (lf 16980476124) (lf 16980476124)))) (node (node (node (lf 1138823) (lf 3227961) (lf 120957419880486) (lf 1138823)) (node (lf 1035923583015338118) (lf 1144039658604183652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 8486511182484352008250) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 81373255860236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3408241) (lf 127558247841886) (lf 1155085)) (node (lf 105015240155303) (lf 1116994970222805020) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353741) (lf 9298240000213807661152) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 84671925010446) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 136348502523932) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 8486340039101441851438) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 1022431474555158548) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 8117423157731438084116) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128791) (lf 138547391594550) (lf 4228128791) (lf 4228128791)) (node (lf 140200551866543) (lf 8855473082258443518004) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961617) (lf 1022431476434206768) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293443) (lf 8560081968405024210970) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3178821) (lf 104465953177656) (lf 1155205)) (node (lf 11879653541) (lf 1144046255204073479) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 9298276008120105762874) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 8191075021639542636556) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688721) (lf 1135024762163740700) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482261) (lf 9298240003512342544486) (lf 16443482261) (lf 16443482261)) (node (lf 132507057856721) (lf 855761998687207438) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 963865986695086126) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119897) (lf 8412724199592309817390) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555702301) (lf 1044959918186889238) (lf 53332555702301) (lf 53332555702301)) (node (lf 13872496543863466164312) (lf 8117261029244364079126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613844508694) (lf 1144016568860000314) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 124258103099587) (lf 1135009369000722486) (lf 124258103099587) (lf 124258103099587)) (node (lf 1859747) (lf 124808529051708) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 8117315077937450762272) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3162451) (lf 14898937916) (lf 204817)) (node (lf 11745452195) (lf 1035923578652311580) (lf 11745452195) (lf 11745452195)) (node (lf 14966988943) (lf 9298185946023162839116) (lf 14966988943) (lf 14966988943)) (node (lf 1958115) (lf 104463000387596) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 139647037456389) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 1144040757645852700) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215052822) (lf 1022413881831981068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811059) (lf 6051207677487115059220) (lf 811059) (lf 811059))) (node (node (lf 3959644171) (lf 918833288956182580) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 9298276001523035996206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338135) (lf 1022421579755667488) (lf 6510338135) (lf 6510338135)) (node (lf 1121531562716496056) (lf 91269531746326) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2885984291) (lf 1008923973201428566) (lf 2885984291) (lf 2885984291)) (node (lf 12027664485213765386246) (lf 1026943867054456886) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731273252903) (lf 1022438075651555408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391773) (lf 114359947362336) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286727) (lf 3522863) (lf 7674674288259443916838) (lf 286727)) (node (lf 1368103) (lf 1144037459580928096) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 7896125300132025040954) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 7010402336126691033100) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646761) (lf 3391845) (lf 127556637229126) (lf 1646761)) (node (lf 34637904994347) (lf 125351036895260) (lf 34637904994347) (lf 34637904994347)) (node (lf 12396716465226405969936) (lf 9298276023513268551766) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941709) (lf 7010438366023221690382) (lf 1941709) (lf 1941709))) (node (node (lf 10182836929063844724740) (lf 123154362794012) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 963865983540707374) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882073) (lf 1022435872199081998) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 87970862596116) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537050976269) (lf 123154228576310) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341815) (lf 9150548929844295155764) (lf 4228341815) (lf 4228341815)) (node (lf 53332555800609) (lf 1022418281623388198) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902529086) (lf 120956346138646) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3391803) (lf 101166881374256) (lf 1204363)) (node (lf 3825541159) (lf 1117019159478976517) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688581) (lf 9371954898024021098554) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404873) (lf 7010438364923710062604) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940491) (lf 3391859) (lf 9731940491) (lf 9731940491)) (node (lf 131404458762415) (lf 1008918473160097820) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353681) (lf 9372081019704308629600) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 7674566188674247294990) (lf 17114718383) (lf 17114718383))) (node (node (lf 117657945956486) (lf 139646432673797) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638307581975) (lf 9371783754641110941742) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 1044959918052671508) (lf 16711884953) (lf 16711884953)) (node (lf 7986798647) (lf 108861583835156) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858209) (lf 918836583665713157) (lf 6375858209) (lf 6375858209)) (node (lf 12819243169) (lf 9150666023434607001652) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714764496) (lf 15235153968) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 990876586591354906) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3342661) (lf 120958627840056) (lf 1105927)) (node (lf 15637815465) (lf 1135043453861691399) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 8412679180088710447180) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 747674507984289804) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 1080987063388209180) (lf 1450159) (lf 1450159)) (node (lf 134155184308372) (lf 9372081023002843512934) (lf 134155184308372) (lf 134155184308372)) (node (lf 1085498367919587536) (lf 8117423154432903200782) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877015) (lf 1026916381612605486) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9371954891426951331886) (lf 12416622761) (lf 12416622761)) (node (lf 1843421) (lf 124804905009178) (lf 1843421) (lf 1843421)) (node (lf 13872496543862660726840) (lf 7010483406417541988374) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1318945) (lf 1026932874152804428) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 1026932871938015286) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280612) (lf 1859644) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 8560081971703559094304) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3473751) (lf 8117540274411494113342) (lf 598041)) (node (lf 12550758539) (lf 1144009971319816220) (lf 12550758539) (lf 12550758539)) (node (lf 16040648847) (lf 9372026965513663807564) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 8191345237617185357836) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 98959536390151) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 1135043453861691420) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 1022431474018287628) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 8117243013746342936596) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 1035926879268028468) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1026919677798301748) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843423) (lf 1022435873407041568) (lf 1843423) (lf 1843423)) (node (lf 1007675) (lf 828744798835245078) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 1080981567239487574) (lf 11476983971) (lf 11476983971)) (node (lf 14430052551) (lf 1144037459110920246) (lf 14430052551) (lf 14430052551)) (node (lf 131407277777095) (lf 15235416144) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440927) (lf 120957017227296) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 1044926379994873894) (lf 548875)) (node (lf 56628540203047) (lf 1080989263820882020) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 8855355991966666555450) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 5903624713299868942348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812045835) (lf 3408231) (lf 122059750096976) (lf 1812045835)) (node (lf 34637770711055) (lf 138546787041308) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 9150612004428334268512) (lf 15101206733) (lf 15101206733)) (node (lf 7584210991) (lf 82472901722126) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 126450682527751) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 1080959575597170734) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048137830297584074776) (lf 1022399588717477908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007269) (lf 7010555462912068419604) (lf 2007269) (lf 2007269))) (node (node (lf 85837127537679366701088780) (lf 126452897726518) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341883) (lf 9150593965840568942644) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517664) (lf 1022425978204897318) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 140204310257855) (lf 7010483408616565243930) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597587) (lf 3522875) (lf 107763951239216) (lf 1597587)) (node (lf 7046766629) (lf 1135033558861054054) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 9371972912422530613306) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803301) (lf 8117261023746805940236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 1117004865827602460) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522263958621798418) (lf 9371981942711529554020) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 62129454063665) (lf 90169483231246) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 810743593928343557) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 8486421103894734667822) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967087259) (lf 1022408384944848918) (lf 14967087259) (lf 14967087259)) (node (lf 16712130775) (lf 120956211920916) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228079631) (lf 1035930175722176517) (lf 4228079631) (lf 4228079631)) (node (lf 12752191648) (lf 9372062981116543303732) (lf 12752191648) (lf 12752191648)) (node (lf 1013431976446263456) (lf 1022431476971077688) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 8191210137324945391642) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3260743) (lf 990896377800671292) (lf 581639)) (node (lf 3959808043) (lf 1144052852877934716) (lf 3959808043) (lf 3959808043)) (node (lf 990906280989720716) (lf 9298122895628379537484) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 909387) (lf 7674638245168773726220) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 1035953265466703900) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106587207) (lf 9372081032898448162936) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367650955440) (lf 108861181181966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416458905) (lf 1080959577141149742) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 9371972905825460846638) (lf 136901614280857) (lf 136901614280857)) (node (lf 2072797) (lf 1022438072027676698) (lf 2072797) (lf 2072797)) (node (lf 136905641238745) (lf 87970996813846) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 53328528777241) (lf 1080976069815566412) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758963909) (lf 1135019264605519926) (lf 13758963909) (lf 13758963909)) (node (lf 134705812644005) (lf 15235317828) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 990879885126238240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3227993) (lf 122058542137406) (lf 1253511)) (node (lf 11879620749) (lf 963869282075574300) (lf 11879620749) (lf 11879620749)) (node (lf 130855843971214) (lf 8855446079352376918102) (lf 130855843971214) (lf 130855843971214)) (node (lf 8389501029) (lf 5534689832924518449166) (lf 8389501029) (lf 8389501029))) (node (node (lf 5570224147) (lf 9060139036) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 6862999539014284247086) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1044959917515800588) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 693635710502256660) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 1116991672560844852) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 1144013269854765108) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114603743) (lf 15235022880) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675347548) (lf 990874387568099350) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894308389) (lf 1144031962157006934) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 1135032458745249846) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 15235481688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 96768029491236) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 108862791794726) (lf 1138821)) (node (lf 783718705347707014) (lf 1117018059967332359) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 8486466146488078221370) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3260777) (lf 122060286967896) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1008908577555300380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16175079633) (lf 9150621011627589025888) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 7010456380421731205134) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838675991) (lf 131950455947292) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 7527109347266800336942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1022408384810631188) (lf 14564384921) (lf 14564384921)) (node (lf 8523817079) (lf 855765297222090772) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813711) (lf 131950455947318) (lf 2214813711) (lf 2214813711)) (node (lf 8523341871) (lf 8855464075059188760628) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 1044959919260631078) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204243140798) (lf 90170288537626) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 106501) (lf 3277117) (lf 120958090969136) (lf 106501)) (node (lf 11342766245) (lf 1135039056419192944) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 9371981919621785370682) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899561) (lf 720652910220017676) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745239183) (lf 3473785) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 1026938369496236060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 9298276031209849946212) (lf 14564237461) (lf 14564237461)) (node (lf 13577312604388730732592) (lf 8117360104038119899150) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410069) (lf 95666437537838) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 8412679163596036030510) (lf 66524279136309) (lf 66524279136309)) (node (lf 1802394) (lf 1022431474689376278) (lf 1802394) (lf 1802394)) (node (lf 1144050661371723990) (lf 6125012669280108625942) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 6375530511) (lf 1080966174076698682) (lf 6375530511) (lf 6375530511)) (node (lf 1597507) (lf 1026922976333217846) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 120956614574106) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3211601) (lf 13288128572) (lf 1630343)) (node (lf 1433771) (lf 918829986595848220) (lf 1433771) (lf 1433771)) (node (lf 14966988999) (lf 9150593979034708475980) (lf 14966988999) (lf 14966988999)) (node (lf 109412288176133264657432618) (lf 990868890009960460) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 1450153) (lf 1144039658134208540) (lf 1450153) (lf 1450153)) (node (lf 48934106488855) (lf 1022401787203895308) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 120955809267726) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1022408385615937568) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933528) (lf 6494001593950499291158) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 1135019265209892940) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 1035945568885194806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 1022439174492110918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211543) (lf 8191210140623480274976) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3277149) (lf 122058944790596) (lf 1253509)) (node (lf 96768433094796) (lf 1080962874132037660) (lf 96768433094796) (lf 96768433094796)) (node (lf 1712209) (lf 8855464093750886432854) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 7010429358823966933006) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 112155286536197) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8412526041208705155118) (lf 1482805) (lf 1482805)) (node (lf 999917878962077846) (lf 1022401787338113038) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8121131109) (lf 84672327663636) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069837) (lf 1135006071070359604) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 8855274923874838855732) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 1022424878559035428) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 8191210135125922136086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11342749859) (lf 1035951068658057312) (lf 11342749859) (lf 11342749859)) (node (lf 1646665) (lf 1135033558256894006) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 1044959923018727518) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 104464611000356) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 8560081975002093977638) (lf 155653)) (node (lf 15369314469) (lf 1135030259721961477) (lf 15369314469) (lf 15369314469)) (node (lf 5436416069) (lf 1135043453861691446) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 5460875833932270125068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646737) (lf 3490145) (lf 8560262136579375169606) (lf 1646737)) (node (lf 129754184581260) (lf 112155286749212) (lf 129754184581260) (lf 129754184581260)) (node (lf 62128917192777) (lf 9150666042126304673878) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941733) (lf 5903633721598635327502) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 123151744991237) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 9371756733043346669614) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 124804099702798) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980582645) (lf 8117288049742616723476) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 102263641554998) (lf 33537319477261) (lf 33537319477261)) (node (lf 1423205656064065564) (lf 9150503893848021368884) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 53332690018337) (lf 1044959919126413348) (lf 53332690018337) (lf 53332690018337)) (node (lf 139104597410012) (lf 114359276273686) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1204359) (lf 3277113) (lf 122056931524646) (lf 1204359)) (node (lf 1384489) (lf 1144039658738401380) (lf 1384489) (lf 1384489)) (node (lf 5167996995) (lf 8855446063959214129210) (lf 5167996995) (lf 5167996995)) (node (lf 132506789404901) (lf 5903633720499123699724) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887580933094851559428) (lf 3441009) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318524477583) (lf 1135009369000722460) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 9372026976508780085344) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958119) (lf 6125039686479826386958) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 138546786828293) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 8855274920576303972398) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711950553) (lf 1022435872601735188) (lf 16711950553) (lf 16711950553)) (node (lf 8523800663) (lf 8191210134026410508308) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612439) (lf 138547525812278) (lf 6375612439) (lf 6375612439)) (node (lf 139650796044462) (lf 9150620987438333214772) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 1022435874480783408) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 96767358402586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3195205) (lf 108863999754296) (lf 1220741)) (node (lf 12416524453) (lf 1144046255808168048) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 9372062984415078187066) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 87970325725196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 1369121227842846736) (lf 1144031961552699420) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443285653) (lf 9372026979807314968678) (lf 16443285653) (lf 16443285653)) (node (lf 132507057856689) (lf 990869989521588238) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893333) (lf 1008901982968873006) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 8855446057362144362542) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057693) (lf 15234940950) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872496543863466164280) (lf 8191048005539336503318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613844508686) (lf 963882479503720524) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1613893) (lf 1144016568389681206) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 124809065988156) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 8560036935707285307424) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3342675) (lf 15570108476) (lf 335889)) (node (lf 12550791339) (lf 1080959575597105180) (lf 12550791339) (lf 12550791339)) (node (lf 16040730767) (lf 8855473095452583051340) (lf 16040730767) (lf 16040730767)) (node (lf 1958059) (lf 107761535320076) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 95666437472284) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 1117024657037197340) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038389123694614) (lf 1022418279878557708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 6789077440436839301140) (lf 679987) (lf 679987))) (node (node (lf 12550627475) (lf 1008905281503756340) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9372062977818008420398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523620447) (lf 1022424878290599968) (lf 8523620447) (lf 8523620447)) (node (lf 1121530463204868280) (lf 7010555464011580047382) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1080987063388209206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 1022439175163199568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490077) (lf 8560262115688654241824) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 8117396146029278461990) (lf 548871)) (node (lf 56628003282983) (lf 1144037459715145824) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 8265060181606887161914) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 8117206980551277395980) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 8560262142076933308496) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 126450682740764) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078722576) (lf 9372062999808240975958) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1957999) (lf 7674521152677973508110) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931263069331460) (lf 125353251864604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 1008901980485500974) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 1022438071222370318) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549861) (lf 90169885884436) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 123154362794038) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705591) (lf 8412724202890844700724) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555735073) (lf 124805710315558) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902398014) (lf 122055857782806) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3440955) (lf 11811651632) (lf 1335435)) (node (lf 7046766631) (lf 1117019160351539302) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 8486529196882861523002) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 8117243009348296425484) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 1026932871938015260) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 8855473108646722584676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958063) (lf 8117288046444081840142) (lf 1958063) (lf 1958063))) (node (node (lf 117657878806662) (lf 139646903238684) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 7896125293534955274286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930377) (lf 15234924564) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 114359142055956) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127759) (lf 918836587491065914) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 9298239976024551850036) (lf 12416589985) (lf 12416589985)) (node (lf 8302034753247350751392) (lf 124806918275128) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 999883785980313626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3162439) (lf 122058139484216) (lf 122887)) (node (lf 15637881001) (lf 1144050653720461432) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 8486466156383682871372) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 7010510422517748121612) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 1117015860944044060) (lf 11879702673) (lf 11879702673)) (node (lf 134154915709076) (lf 9298276037806919712880) (lf 134154915709076) (lf 134154915709076)) (node (lf 1085498367919587504) (lf 8191210130727875624974) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780629) (lf 1080959575597105157) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 8855464071760653877294) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1022425977399590938) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 7674566193072293806102) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6509830173) (lf 1026932874287022156) (lf 6509830173) (lf 6509830173)) (node (lf 13490495683) (lf 1035940071326974006) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076771388835266596) (lf 1022431477373730878) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 96767761055776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3539287) (lf 118760007204926) (lf 598057)) (node (lf 11879669925) (lf 98959670804508) (lf 11879669925) (lf 11879669925)) (node (lf 16040845455) (lf 9298276018015710412876) (lf 16040845455) (lf 16040845455)) (node (lf 7584194661) (lf 120955675049996) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 98965106622492) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1144050653250650140) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1022435872064864268) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 8191029990041315360788) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 1035926879402246196) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1080962874132054068) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 1022438072430329888) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 8117396137233185439766) (lf 2072701) (lf 2072701))) (node (node (lf 12013854883) (lf 1080981567373705302) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 1035953265466703926) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777063) (lf 1022438076188426328) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490079) (lf 122056528871456) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 11140562982) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1080989263955099748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 9150503897146556252218) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 6051198665889813790732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3424615) (lf 127557308317776) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 139646432886812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948557) (lf 9298185957018279116896) (lf 16174948557) (lf 16174948557)) (node (lf 8523735143) (lf 5903651735997144842254) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 126452897726492) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 1116988373153005614) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691900407449987383320) (lf 1022401787740766228) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16443547829) (lf 96766955749396) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663781805736280084) (lf 131948911968261) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 9298167918430513791028) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600452128) (lf 1022431475763118118) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140203773386943) (lf 7674566195271317061658) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3178813) (lf 108863462883376) (lf 1597603)) (node (lf 3825606697) (lf 1135033558995271782) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 8855473085556978401338) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388489) (lf 8191048000041778364428) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154255887) (lf 3408249) (lf 3154255887) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 1135019264605519900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836805) (lf 9150666049822886068324) (lf 14832836805) (lf 14832836805)) (node (lf 13577312605488510992464) (lf 8117315068041846112270) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9150503890549486485550) (lf 1515577) (lf 1515577)) (node (lf 1818844) (lf 1022418280549646358) (lf 1818844) (lf 1818844)) (node (lf 17114783975) (lf 122055723565076) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375563279) (lf 1035930177802911802) (lf 6375563279) (lf 6375563279)) (node (lf 12752126112) (lf 9372080995515052818484) (lf 12752126112) (lf 12752126112)) (node (lf 1013430876934635680) (lf 1022435875017654328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227913) (lf 104463939911706) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3293511) (lf 999903577189630012) (lf 1171591)) (node (lf 3154468875) (lf 810743593928343580) (lf 3154468875) (lf 3154468875)) (node (lf 1062963875027648652) (lf 9371909871923351961676) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909355) (lf 96766418878476) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 1080989262411497500) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 1022395190134030348) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085497268139327664) (lf 8117504219226196017166) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563942553) (lf 1116988374025961518) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 8855473078959908634670) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 1044959918455324698) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 6789140491931134230550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 53328528777233) (lf 1117004866700378188) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840344261) (lf 1144026463994478646) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 999887084515196960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3277145) (lf 127556100358206) (lf 1384583)) (node (lf 15906250917) (lf 1008905279020367900) (lf 15906250917) (lf 15906250917)) (node (lf 130856783577230) (lf 9150593984532266614870) (lf 130856783577230) (lf 130856783577230)) (node (lf 7315693645) (lf 5682263785514463297550) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570256915) (lf 102258473926661) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 7527082325669036064814) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 15234859020) (lf 135804653068439) (lf 135804653068439)) (node (lf 135256306630834) (lf 7010456383720266088468) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 33537051025429) (lf 1116991671687872519) (lf 33537051025429) (lf 33537051025429)) (node (lf 102816283967642) (lf 7527109350565335220276) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827031) (lf 1022408385884373028) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675347516) (lf 999881586957058070) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773132748219717271556) (lf 1026943867054456837) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023044291) (lf 1144039658134208566) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1022439175968505948) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277089) (lf 101166076067876) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 8117504232420335550502) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1117018060974129252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 8855401027962940342330) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 7674512144379207122956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3457387) (lf 127557845188696) (lf 11476787339)) (node (lf 97318524510375) (lf 1026922976333217820) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 9298194964217533874272) (lf 16174948497) (lf 16174948497)) (node (lf 17114734831) (lf 7674539167076483022862) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447000599) (lf 136347495137285) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 7896044228741662457902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509769) (lf 1022418280415428628) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 990873288056471572) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128795) (lf 136347495350277) (lf 4228128795) (lf 4228128795)) (node (lf 12819325103) (lf 9150611980239078457396) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 15235072038) (lf 123710025179345) (lf 123710025179345)) (node (lf 140203706269886) (lf 7010510430214329516058) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 172037) (lf 3309885) (lf 122057602613296) (lf 172037)) (node (lf 11879653543) (lf 1135039056553410672) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114897932) (lf 9150666026733141884986) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 7010483400919983849484) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222795) (lf 3506553) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 1035945568885194780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449493) (lf 9372063007504822370404) (lf 16443449493) (lf 16443449493)) (node (lf 132507192074449) (lf 8560081961807954444302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136297) (lf 8855401021365870575662) (lf 66524279136297) (lf 66524279136297)) (node (lf 1818778) (lf 1022435872735952918) (lf 1818778) (lf 1818778)) (node (lf 2039929) (lf 6493947550754970746902) (lf 2039929) (lf 2039929))) (node (node (lf 6375858199) (lf 1116994971095728186) (lf 6375858199) (lf 6375858199)) (node (lf 4765294659) (lf 1035930175722176566) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 15235219512) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 122056126218266) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3244369) (lf 13959299132) (lf 204807)) (node (lf 1400995) (lf 963865983540641820) (lf 1400995) (lf 1400995)) (node (lf 16040730823) (lf 9298167931624653324364) (lf 16040730823) (lf 16040730823)) (node (lf 1958125) (lf 9395732492) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 16174686377) (lf 1080990361923141660) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 1022405085738827788) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 122055320911886) (lf 974947) (lf 974947))) (node (node (lf 3959660571) (lf 1144009971924451374) (lf 3959660571) (lf 3959660571)) (node (lf 34638710399003) (lf 9150666020136072118318) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 1022413883174158368) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 6789149499130388987926) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123156108083344) (lf 1135019265344110668) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 1080981565829988406) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1044959921408114758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227927) (lf 104464342564896) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3318163) (lf 7969930297422576746566) (lf 1384581)) (node (lf 129754184630436) (lf 1116991671687872540) (lf 129754184630436) (lf 129754184630436)) (node (lf 53331750395977) (lf 9150611998930776129622) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 8117234003248553295886) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 112159246352412) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286643) (lf 8486313017503677579310) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568621101206) (lf 1022405085873045518) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8121131061) (lf 6493974571253223391252) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 1144013269854748677) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 9150422829054728552500) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 1022425978070679588) (lf 1843297) (lf 1843297)) (node (lf 139104597410012) (lf 104463671476246) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12148056227) (lf 1080987064797626464) (lf 12148056227) (lf 12148056227)) (node (lf 4899528773) (lf 1144040757645852726) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 14898978910) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 114360215797796) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3440943) (lf 96768163708966) (lf 548869)) (node (lf 15369412773) (lf 1135030259721961479) (lf 15369412773) (lf 15369412773)) (node (lf 5973286981) (lf 1144050653250650166) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 5903597691702104670220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1384601) (lf 3514795) (lf 118760544075846) (lf 1384601)) (node (lf 1433647) (lf 117653515976732) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 9298239994716249522262) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484301) (lf 6493929531958414721038) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 123154228576284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 837765192095285294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 1022425976594284558) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 8191075026037589147668) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521677) (lf 112159112134710) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 9298077846437966217268) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 15235055652) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 8191327228716233981974) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3309881) (lf 127554489745446) (lf 1335431)) (node (lf 2751782949) (lf 1080990363332509798) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 9150593969139103825978) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 6124994649384040972300) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 1144016568389681180) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579089) (lf 9298276029010826690656) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 720654009731645454) (lf 16040911023) (lf 16040911023))) (node (node (lf 83573018345606) (lf 138546786828295) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772698647) (lf 9150422825756193669166) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 1022438071625023508) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 104463537258516) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128783) (lf 139646903238710) (lf 4228128783) (lf 4228128783)) (node (lf 12819308721) (lf 9298194940028278063156) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 1022438073504071728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3416479) (lf 101165404979226) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 3227973) (lf 114361557975096) (lf 1351813)) (node (lf 15637749925) (lf 1135043453861691397) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 9372080998813587701818) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 738667308729532428) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1026943867054456860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134155184308420) (lf 9298276032309361573990) (lf 134155184308420) (lf 134155184308420)) (node (lf 132507057660081) (lf 999877188910546958) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 1008901983103090734) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 9150593962542034059310) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718491165) (lf 1022405086678351898) (lf 68725718491165) (lf 68725718491165)) (node (lf 13872496543863466033208) (lf 84672461881366) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613844475918) (lf 1008918475777507404) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 55530505150531) (lf 963882476215304246) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 124809334456380) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 91270202834976) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3408215) (lf 108864402407486) (lf 598033)) (node (lf 11745452171) (lf 1116988373152940060) (lf 11745452171) (lf 11745452171)) (node (lf 16040845511) (lf 9150666036628746534988) (lf 16040845511) (lf 16040845511)) (node (lf 1859755) (lf 114358605185036) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 95666571690012) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1135039055815114780) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 124803965485068) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 675621311992741908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 1026919680013271092) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 9372080992216517935150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604055) (lf 1022425977802244128) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 8560081966206000955414) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1117015860944044086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359007) (lf 118757993938976) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 8560118003799113007142) (lf 155659)) (node (lf 56628540153895) (lf 1035953267547095140) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 8412634134196832010298) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 78074720927756) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1138699) (lf 3457381) (lf 118761215164496) (lf 1138699)) (node (lf 26941189316623) (lf 131948911968284) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 8486529217773582450784) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 8117243010447808053262) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 125351036682247) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1026916379263418414) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438467608) (lf 1044959917650018318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072821) (lf 7010510426915794632724) (lf 2072821) (lf 2072821))) (node (node (lf 51131384569877) (lf 125353251864630) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341807) (lf 8486511179185817124916) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 1022421580158320678) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544365527102) (lf 127553416003606) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3473723) (lf 8117423173124600873008) (lf 1597579)) (node (lf 3288670245) (lf 1117019159478976519) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 8855464078357723643962) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915977) (lf 82472767504396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758505101) (lf 3539315) (lf 13758505101) (lf 13758505101)) (node (lf 105015105904807) (lf 1035940071326973980) (lf 105015105904807) (lf 105015105904807)) (node (lf 5839151171) (lf 9150621013826612281444) (lf 5839151171) (lf 5839151171)) (node (lf 1974385) (lf 8191075022739054264334) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 139646432673799) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 8265060175009817395246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930329) (lf 1022401787874983958) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114800375) (lf 118757188632596) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228079639) (lf 918836583665713159) (lf 4228079639) (lf 4228079639)) (node (lf 104465954111648) (lf 9372026952319524274228) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764448) (lf 1022421581366280248) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3383707) (lf 10335256602) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3211591) (lf 127555697705016) (lf 188423)) (node (lf 8560118009301034123428) (lf 1144050653854679160) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 8855401037858544992332) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 91268860657676) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 1135030259721961500) (lf 16174686383) (lf 16174686383)) (node (lf 134155184144532) (lf 9372063014101892137072) (lf 134155184144532) (lf 134155184144532)) (node (lf 8892402629997261095088) (lf 104463134605326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 1080959577006932014) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 9150611976940543574062) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 1022431474957811738) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 8117288050842128351254) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830169) (lf 1035940073541779532) (lf 6509830169) (lf 6509830169)) (node (lf 13758931139) (lf 1080976068271767606) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132933) (lf 15235268670) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 101165807632416) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 8560280146579838173246) (lf 79791760605869320014184452)) (node (lf 11879669901) (lf 837768490630152220) (lf 11879669901) (lf 11879669901)) (node (lf 130856783577286) (lf 9372062994310682837068) (lf 130856783577286) (lf 130856783577286)) (node (lf 8389533805) (lf 122055186694156) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 3624108037) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1144052852273938460) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1022438071088152588) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 82473304375316) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 1080962875541815348) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466155454634) (lf 1116991671687888948) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321431) (lf 1022439171941974048) (lf 15101321431) (lf 15101321431)) (node (lf 68727329235005) (lf 101165136543766) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8338730055520019054755) (lf 1117010364392734806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 1080989262411497526) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 1022439175700070488) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522847) (lf 127554087092256) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 8117423167627042734118) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1117018059967332357) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9298077849736501100602) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 6124985642184786214924) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 3457383) (lf 8560280160873489334360) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 918836583665713180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432081) (lf 9371972933313251541088) (lf 14027432081) (lf 14027432081)) (node (lf 7449927727) (lf 6125012664882062114830) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910035) (lf 131950321729564) (lf 1677910035) (lf 1677910035)) (node (lf 1098979476296319140) (lf 1135002771930923054) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272279) (lf 1022405086275698708) (lf 15101272279) (lf 15101272279)) (node (lf 2007221) (lf 8191183112428646236180) (lf 2007221) (lf 2007221))) (node (node (lf 85837127663781805736280076) (lf 131950321729590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 69823216672815) (lf 9371954894725486215220) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738332016672) (lf 1022435873809694758) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 140204243271902) (lf 8191075029336124031002) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 7158066364012550996100) (lf 3195197) (lf 114361021104176) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1144040758115811430) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 9150620990736868098106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 84671790792716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154239499) (lf 3424633) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715651750) (lf 1144026463994478620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836757) (lf 9298240002412830916708) (lf 14832836757) (lf 14832836757)) (node (lf 13577312605488510992432) (lf 91268994875406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 810743593928343559) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 9298077843139431333934) (lf 31339772813353) (lf 31339772813353)) (node (lf 14899970202) (lf 124804636573718) (lf 14899970202) (lf 14899970202)) (node (lf 17114783959) (lf 127553281785876) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858203) (lf 1035930175722176519) (lf 6375858203) (lf 6375858203)) (node (lf 104465954111648) (lf 918836583665713206) (lf 104465954111648) (lf 104465954111648)) (node (lf 827491) (lf 1022438074040942648) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 114359544709146) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3342663) (lf 12751192124) (lf 1237127)) (node (lf 3959775267) (lf 95661135872028) (lf 3959775267) (lf 3959775267)) (node (lf 1062970472298815628) (lf 8412724216084984234060) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 811051) (lf 101164465455116) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1117018059967332380) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1022398488668962828) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 114358739402766) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 9150620984139798331438) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 15234973722) (lf 15101305037) (lf 15101305037)) (node (lf 136905641107641) (lf 738672806287671318) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10625756950164750401552) (lf 1117004866834595916) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369576645) (lf 1008923970718318646) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 10737909792) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3293529) (lf 114362363281476) (lf 1646727)) (node (lf 15906250893) (lf 1026919677798285340) (lf 15906250893) (lf 15906250893)) (node (lf 1071978771065127054) (lf 9298167937122211463254) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389501005) (lf 5903624714399380570126) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 102258473926663) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7896017207143898185774) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 7674539170375017906196) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 1116991672695062580) (lf 51129237069845) (lf 51129237069845)) (node (lf 855786745484361882) (lf 8264979113515059462196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114587351) (lf 1022418281489170468) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 10066821142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348921001831055364) (lf 1026943869269082208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503909063) (lf 1080990361923141686) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394310) (lf 1044959922884509788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 11006345252) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 114360350015526) (lf 1335429)) (node (lf 1035920284480454790) (lf 1135032459349426276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 9150548933142830039098) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642313) (lf 8117234002149041668108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3285391) (lf 122060555403356) (lf 11476885643)) (node (lf 105015240155307) (lf 1035930175722176540) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085556937) (lf 9371981940512506298464) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974511) (lf 8117261024846317568014) (lf 1974511) (lf 1974511))) (node (node (lf 3691175955) (lf 136348368306204) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296204436) (lf 8264979110216524578862) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136904298930391) (lf 124804502355988) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 1044916484390223892) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612443) (lf 136347495350279) (lf 6375612443) (lf 6375612443)) (node (lf 17114325179) (lf 9298185932829023305780) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 1022418282294476848) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148553160883421374) (lf 91269800181786) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 303109) (lf 3350935) (lf 127555160834096) (lf 303109)) (node (lf 12416524455) (lf 1144046255204073477) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 9298239979323086733370) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803241) (lf 7674566187574735667212) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 783705509597364358) (lf 3187075) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 1080981565829988380) (lf 1450033) (lf 1450033)) (node (lf 16443482309) (lf 9372081021903331885156) (lf 16443482309) (lf 16443482309)) (node (lf 132507192074417) (lf 96766553096206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825475609) (lf 837765197262700590) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 9150548926545760272430) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1022438071759241238) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 7010456384819777716246) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375858191) (lf 1135009369605242938) (lf 6375858191) (lf 6375858191)) (node (lf 5570601027) (lf 1080966172666970166) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 124807320944700) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 127553684439066) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335879) (lf 3260753) (lf 14496235580) (lf 335879)) (node (lf 1532075) (lf 1008901980485435420) (lf 1532075) (lf 1532075)) (node (lf 14027382927) (lf 9371954907919625748556) (lf 14027382927) (lf 14027382927)) (node (lf 1941731) (lf 8117423153333391573004) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 131950321729543) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 1117019159478976540) (lf 1450129) (lf 1450129)) (node (lf 103367511432038939215151174) (lf 1022407284762116108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 127552879132686) (lf 974931) (lf 974931))) (node (node (lf 32437539397651) (lf 98964972421172) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064487963) (lf 9298239972726016966702) (lf 33539064487963) (lf 33539064487963)) (node (lf 1826911) (lf 1022418281220735008) (lf 1826911) (lf 1826911)) (node (lf 1121531563521802424) (lf 8117315072439892623382) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1335331) (lf 1144026464464650316) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1117010363385823286) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 15235334214) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277079) (lf 8117459193125526880288) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3375457) (lf 8117504250012521594950) (lf 1646725)) (node (lf 1062946280492531852) (lf 1135006070465789980) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843418185) (lf 9298185951520720978006) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974509) (lf 8191020979543525720078) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 117653515763717) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 8855247898978539700270) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270018969750) (lf 1022408384407977998) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566565) (lf 720657308266528788) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888187405) (lf 1144013270325116980) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 9371783757939645825076) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051161) (lf 1022431475628900388) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980541676) (lf 107762206408726) (lf 16980541676) (lf 16980541676))) (node (node (lf 15369281699) (lf 1080987064931844192) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 1117024657037197366) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 15235530846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 122056797306916) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 7305739406784581795878) (lf 155655)) (node (lf 8412526037914533249156) (lf 1135030260460388448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1144052852273938486) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 6124958620587021942796) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646745) (lf 3375461) (lf 122059079008326) (lf 1646745)) (node (lf 26941189349415) (lf 123151745204252) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396644407632368042000) (lf 9372026971011221946454) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072813) (lf 675618013457858574) (lf 2072813) (lf 2072813))) (node (node (lf 10182728842672787832836) (lf 123151744991239) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568007182266614972436) (lf 918829986595913774) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348761) (lf 1022431474152505358) (lf 53332287348761) (lf 53332287348761)) (node (lf 2040053) (lf 8560009907512451268628) (lf 2040053) (lf 2040053))) (node (node (lf 51131384602653) (lf 117656670355510) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576148527) (lf 8855401024664405458996) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555800657) (lf 1022413883576811558) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529118) (lf 118757322850326) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597575) (lf 3359035) (lf 8560118009296671146032) (lf 1597575)) (node (lf 3288670247) (lf 1080990363466727526) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140427) (lf 9298167921729048674362) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905372803303) (lf 675616913946230796) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015240155279) (lf 963882476215304220) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353737) (lf 9372063005305799114848) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089199) (lf 7010483402019495477262) (lf 2089199) (lf 2089199))) (node (node (lf 963853893275631750) (lf 138547525812252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307680295) (lf 9297996778346138517550) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 1022439171136667668) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 107762072190996) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612431) (lf 139647037456438) (lf 6375612431) (lf 6375612431)) (node (lf 12819308705) (lf 9371981916323250487348) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 1044959919931719728) (lf 123709622460577) (lf 123709622460577)) (node (lf 3449251) (lf 855768595756974106) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1613957) (lf 3260741) (lf 118759604551736) (lf 1613957)) (node (lf 12416589993) (lf 1135043454465704056) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 90169349013516) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 1369155862660448272) (lf 1035951066443415580) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 120960776175764) (lf 9372063008604333998182) (lf 120960776175764) (lf 120960776175764)) (node (lf 132506789224625) (lf 9529950222) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393367) (lf 1026916381478387758) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9298167915131978907694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1567305453124812828) (lf 1022418280818081818) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 113643491687329514818043960) (lf 720658407778156566) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613441822734) (lf 1026932871938015237) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 55530505183301) (lf 1008918473160097846) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 127558583386172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 7674638256163890004000) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335897) (lf 3424599) (lf 114361960628286) (lf 335897)) (node (lf 12550758563) (lf 1135002771930857500) (lf 12550758563) (lf 12550758563)) (node (lf 14966907023) (lf 9298239989218691383372) (lf 14966907023) (lf 14966907023)) (node (lf 130857723248810) (lf 118756651761676) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14027202705) (lf 98959536390149) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1144046255204073500) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 1022425976460066828) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 7010438369321756573716) (lf 2023669) (lf 2023669))) (node (node (lf 102264984453258) (lf 1026919677798285319) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276715) (lf 837768490630168628) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321431) (lf 1022431475360464928) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 96767089967126) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504451858438) (lf 1135030259721961526) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563297027211302) (lf 13959454800) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408159) (lf 8191345248612301635616) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286731) (lf 3260721) (lf 101166210285606) (lf 286731)) (node (lf 56628003266595) (lf 1035953267681312868) (lf 56628003266595) (lf 56628003266595)) (node (lf 13490512069) (lf 8486421110491804434490) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 5682263784414951669772) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1006739467) (lf 3359079) (lf 120960238452816) (lf 1006739467)) (node (lf 34637904994319) (lf 136347495350300) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432137) (lf 8855464099248444571744) (lf 14027432137) (lf 14027432137)) (node (lf 8523751535) (lf 8191029986742780477454) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 125353386082332) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 1035923578652377134) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 15234875406) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 91269397528596) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 126450682740741) (lf 51131384569869) (lf 51131384569869)) (node (lf 69823216705583) (lf 8855446060660679245876) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517712) (lf 1022424878693253158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 720660606801412122) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3506491) (lf 104465416306736) (lf 1335443)) (node (lf 3825541157) (lf 1117019160485757030) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 9150611983537613340730) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 693631312455745548) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904783) (lf 1080976068271767580) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839151123) (lf 9298194966416557129828) (lf 5839151123) (lf 5839151123)) (node (lf 62129856716849) (lf 87970459942926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910037) (lf 139647037456412) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 8412634127599762243630) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9150593986187843141784) (lf 1022405086409916438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 8191345242015231868948) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375563287) (lf 1026922978548154426) (lf 6375563287) (lf 6375563287)) (node (lf 12752191664) (lf 9298276004821570879540) (lf 12752191664) (lf 12752191664)) (node (lf 1013431976714698912) (lf 1022425979412856888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178761) (lf 8117423161029972967450) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3227975) (lf 936853181466918972) (lf 319495)) (node (lf 1400875) (lf 1144052852743716988) (lf 1400875) (lf 1400875)) (node (lf 1062970472298815684) (lf 9150548943038434689100) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 909411) (lf 7010555458514021908492) (lf 909411) (lf 909411))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 1144037459110920220) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 107761669537806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 1080959575597105159) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 9298185929530488422446) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810637) (lf 1022435873004388378) (lf 1810637) (lf 1810637)) (node (lf 136905775325369) (lf 8191075027137100775446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6509830161) (lf 1080976069681348684) (lf 6509830161) (lf 6509830161)) (node (lf 15369543875) (lf 1117004865827602486) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132901) (lf 1022425980218163268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 855771894291857440) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3211609) (lf 120959030493246) (lf 1187975)) (node (lf 11476967565) (lf 918833285130780700) (lf 11476967565) (lf 11476967565)) (node (lf 122059750949006) (lf 9372081008709192351820) (lf 122059750949006) (lf 122059750949006)) (node (lf 7584194637) (lf 127552744914956) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 3624108039) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 810743594062610478) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1022439170599796748) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 5903651739295679725588) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521691) (lf 1116991671687872517) (lf 51129505521691) (lf 51129505521691)) (node (lf 104466155454618) (lf 1135006070465806388) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202833862871) (lf 1044959918857977888) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 855766396733718550) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351717) (lf 1135024762902249558) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 1117018059967332406) (lf 14430036163) (lf 14430036163)) (node (lf 135805324288167) (lf 1044959922616074328) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211553) (lf 91270471270436) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 104464745218086) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1117018060839911524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 9371864826031473524794) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 666609714691473420) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 3539303) (lf 120960775323736) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 963872580610506780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948553) (lf 8855473106447699329120) (lf 16174948553) (lf 16174948553)) (node (lf 8523735087) (lf 6493947546356924235790) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691192343) (lf 131948911755271) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 1144009971319881774) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711885015) (lf 1022407285298987028) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 101165002326036) (lf 2023543) (lf 2023543))) (node (node (lf 2214813719) (lf 131948911968263) (lf 2214813719) (lf 2214813719)) (node (lf 8523341879) (lf 8486529193584326639668) (lf 8523341879) (lf 8523341879)) (node (lf 12986944727638820388896) (lf 1022438072832983078) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 140204243271870) (lf 87971265249306) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1089541) (lf 3244349) (lf 118759067680816) (lf 1089541)) (node (lf 7046897705) (lf 1144040758250029158) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 9298194943326812946490) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 6493974566855176880140) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 1008923970718318620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449541) (lf 9372026978707803340900) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510795824) (lf 7010555459613533536270) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 810743599498428462) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813337) (lf 9371864819434403758126) (lf 31339772813337) (lf 31339772813337)) (node (lf 14899970202) (lf 1022425977131155478) (lf 14899970202) (lf 14899970202)) (node (lf 16577781975) (lf 5903651740395191353366) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228046863) (lf 1035930177937129530) (lf 4228046863) (lf 4228046863)) (node (lf 12349472928) (lf 1008908577555300406) (lf 12349472928) (lf 12349472928)) (node (lf 843875) (lf 1022439173552586808) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 118757591285786) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3457357) (lf 13153894460) (lf 1368199)) (node (lf 3959775243) (lf 837765192095219740) (lf 3959775243) (lf 3959775243)) (node (lf 1062970472097415308) (lf 8855446073854818779212) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 614443) (lf 855760899175579660) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 1135032458745249820) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775720983) (lf 1022399588180606988) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 118756785979406) (lf 958547) (lf 958547))) (node (node (lf 7969822190145161576596) (lf 1135002772669693998) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424494424216) (lf 9298194936729743179822) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980386013) (lf 1022407286104293408) (lf 16980386013) (lf 16980386013)) (node (lf 136904835801273) (lf 90170020102166) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 1135019264605519877) (lf 15100813465) (lf 15100813465)) (node (lf 15369609413) (lf 1026938369496236086) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229092) (lf 1022438074980466758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 8117423164328507850784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3342681) (lf 120959433146436) (lf 1187973)) (node (lf 15906152589) (lf 1035926877187244060) (lf 15906152589) (lf 15906152589)) (node (lf 130856783495310) (lf 8486529212276024311894) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175177957) (lf 6124985643284297842702) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 102263641554972) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 8264952088618760306734) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568621101254) (lf 1022399588314824718) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8389599349) (lf 8191048004439824875540) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 1135006070465789957) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 8486340042399976734772) (lf 33539064504349) (lf 33539064504349)) (node (lf 2089183) (lf 124805576097828) (lf 2089183) (lf 2089183)) (node (lf 14020088513050138345532) (lf 8117423158830949711894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10773348927599102173188) (lf 1026943869403299936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466154191170060422) (lf 1117019159478976566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 15235514460) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 8117423166527531106340) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 118758396592166) (lf 1597573)) (node (lf 1035923583082487942) (lf 1135032459483644004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 8412724206189379584058) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 8191020978444014092300) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 765696608578928779) (lf 3375473) (lf 127558113624156) (lf 765696608578928779)) (node (lf 97318524510351) (lf 1080966172666970140) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 9150666047623862812768) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 8191048001141289992206) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 136347495137287) (lf 5838659603) (lf 5838659603)) (node (lf 31339772796967) (lf 8412553062806469427246) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043033) (lf 1022425976996937748) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147447) (lf 9932603412) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780943) (lf 136348502523958) (lf 2214780943) (lf 2214780943)) (node (lf 17114325167) (lf 9371972909123995729972) (lf 17114325167) (lf 17114325167)) (node (lf 123710025113761) (lf 124806381404208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162371) (lf 7010555466210603302938) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3547567) (lf 12348522552) (lf 565253)) (node (lf 15637749927) (lf 1144046255673950320) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 9372026955618059157562) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 8117288045344570212364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 1117010363385823260) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832672917) (lf 9150666050922397696102) (lf 14832672917) (lf 14832672917)) (node (lf 132507191877809) (lf 101164599672846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 918829990421299246) (lf 5972959257) (lf 5972959257)) (node (lf 66524279119913) (lf 9298122879135705120814) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057741) (lf 1022439171270885398) (lf 68725987057741) (lf 68725987057741)) (node (lf 66527500640313) (lf 7674539171474529533974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551816850932691550222) (lf 1135009369739460666) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13356277955) (lf 1116994970222805046) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 124807857881148) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 90170691190816) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598023) (lf 3342673) (lf 14764703804) (lf 598023)) (node (lf 1400971) (lf 1026916379263352860) (lf 1400971) (lf 1400971)) (node (lf 16040845521) (lf 8855464088253328293964) (lf 16040845521) (lf 16040845521)) (node (lf 1941675) (lf 8191210129628363997196) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 136348368306183) (lf 11879456909) (lf 11879456909)) (node (lf 1974449) (lf 1135033558256893980) (lf 1974449) (lf 1974449)) (node (lf 103367511432038939215151126) (lf 1022408384273760268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 5903633724897170210836) (lf 974899) (lf 974899))) (node (node (lf 3959644179) (lf 837768495663366196) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 9372026949020989390894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 124805307662368) (lf 69825498701911) (lf 69825498701911)) (node (lf 9187586568371679461560) (lf 8191102048734865047574) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2617548835) (lf 1144026464598868044) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 1135024762163740726) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 1022435876628267088) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 108862389141536) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253521) (lf 3408225) (lf 8560226107782356140102) (lf 1253521)) (node (lf 129754184630412) (lf 1144013269854748700) (lf 129754184630412) (lf 129754184630412)) (node (lf 62128917192781) (lf 8855473100950141190230) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484325) (lf 81373390077966) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 117653515763719) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 9150395804158429397038) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 1022413881966198798) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 7010483405318030360596) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 1144013269854748679) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423171021246464028) (lf 7896125296833490157620) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 53332690051105) (lf 1022435873675477028) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980541660) (lf 108861718052886) (lf 16980541660) (lf 16980541660))) (node (node (lf 125906229436579) (lf 1117015861816655968) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 1135039055815114806) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 15570108515) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 6789194543922755797030) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p41881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19044b750a9a1522e0a4b7cb91175e469c8aa8baf172246ac8b4896f20e146a634d879a92df1d948b4897312de0e745d88b6d235a3fac46783a9074e1eb481d904b10fa46a28aad155172146ae1c291aaa35f1a7489651ad8e4a1e2a441c7a9110546ae8d58aff07262db28d5c26306da1bbc5b6839717621aa43ce51a98466164c2c880d3081205048a3c06d228e0d1a8d3c54314f545d607d812aa2d345a48ba8bb10aba46961ce879aa2d345d48b451a38d2e1d9c39283950f11468634e8666a33f22dc46a51758ac645d28cec7670ee245ac8cdc7670e421a4c3c451998b6e179a8cbc5bd0d460fd439b85fca32b0e843cb5193847e08e42eb51918b7a170410d518f8c0217928c6d16311a945e62df85c10069215e45388568ab31564854c6850f011e9e8bc90a9174609743d3518b8e462e223d3c5bd0d1e1d9c8ab8209231a462c1b682e50dde2db439283970f12233c46a87ad0f4e227c40c86b5066217fc8c7518b8d1e0af45b6839706da2db4392837102b207ac37782e50b7a1d9c8ab820912ea1e2446a88d90f4e1ea440c87eb06620cac089918b066617d41d6823f0392086415c80b10242070c5c4855d09fd463e8c585f4a31b19a4333518b87ea04845c451898d6a461e46188c5114145e68af9178a2ff429c44f5179a1522e8c8bf917917354606344912ca2f30e148c288cf0f5a23042de915704ba19ac3b386670d0e2ebc37e91790ee142a639090a9070a461446a87a7112646028c2c68f23071d9c3c451818e4216dc34782090bca18045cd917fa2ae45ba8bec39b15fd42a639085df0d1e1d9c8ab820912ea25c48bd86f1215207ac17a917304762db413182b9072e02ec01a917d0f4e23543c4517d8b6e224c2f285e70c020f6c5cd83cf078145ee12e836ca2f329ec8bbc54322eb43bc5c8517383d608828b8c0b108e145be2dd8683225945b61c58b6ca2d7454c46748098cc609ea3d5c7ab101145a63538bb0a2cf1a745d45165900a458e45b8892a2af455c331865b22654586128829290d322544538868a2bf1c945b65157a2ae1a8c5d1515d85d60d7a8adc25105d60d928acc1490249455e8ab872916d9455e2ef915703c6198432d915b22b22e6c8ae864708361c442ee5159a2b22ebc8ad8ba90b6e455c0f1868b041218042f2888f0f5a227c336868b0cc6196c35a82bd04f545768ab81e30cc2196c38885d6a2b7177c4ba869f043d15362a68532a2b3196c86e47878ece1e1a8abc975229945560e58a7a8aaf155c852515391a223028a7c7670f1e453c14b5151914e201a8a7c807114e235a8a6c2190d4a08728a5c05704321a948815149868a01b48a3c8230f6b22743da42a580ae17ac152821a863b011411c81e3040d0c4e18986eb0639451602b823b054208628a1c8bf0fdd450607c86f2a27f0bb41b6426584ca199a89ec6ef09ed44ee2cf86cea273139c37951378086053404551358be2105488b5133847608e413d51318d0219ec321512fa25e0fdc22c83bf089d44be2078411089d44b612e8666a2571a8c3334001802200041e4511780ae445a894c057047a022a893c0f7022144960b3836b0ccd448e07b814d02214486057911f84b244763448666a23722fc4055119810602040379117843a00cc1fb511580b2105404551139fda1ac47f051118082442a887c3a51f9544362de87330de5442e07b830f0221442605791078d1209ea882c3a7075640ba3fbc8bf0fed440e11c805703c60872880c2a121ff015c11d821e909722f442550fd8e5a43ea24ec49d011520a61b281c7105223143f350fb8d520e7c3cb50f984ba0a0413d8373012a037c05750f78cfe1c2c3be50f586a60d5404550f38ece1c941cb878ea1e3107c04550ef8a9243b62b48532a1d7234441350e98ece0bac3928365219a1e22873d0ad0b1d43962a98538a1c71bac3be50e184ba0dc286fc4b5062d4376386877ca1ab0bb418d50d38b761752868c34d062d42f620c8758a15b429c43e4c63a15a32fc6618c63198242e638190c0a16f04840e04c6398c630cc1c890b721a142ce100808aa14715cc2994cab8ae614ea631c5630ece42e463188c10f5a233c8694c63a1461d9c86a90bd21661dd43bb86f50dfe1bf43348675174232ac63190db840a435e2dd83d70bb942ce86c90d70dfa32ac34190b2a1b309741b950d78ece42f43b886690ce242cc65550d585da0da45d086ff215e1dd41be8adaa15f14f429c50a384ba1d9c1b682ed21462e8446786ff0f5a230485e90af0ee9434e3c5872517e943468678adaa1931d9c86850bb8ece43243d688c1217620a43d288d321a31e2c3c686d50c961dca85dc3610db242ea867c5630ece056c2a190c90f5a23043ba86d50db21e2c1b090cd91a6432e4628828a1931d9c41388cf06c21b7c3c550c785d20d7a856d0ad218b3304861c70d2183154485fc6870f0542b685690bd8a862b6a85dc3630c9a1dca856ccc30e32158c3b390ad11821eb4467878b21730e5c5fa50ad8dee330c3b387710eea19a43388cab215a30cc85bc37b15b542d620d8646a15b097485990ad06e542ce12e90af06d22b6c1be8ba10e260814858c27b074a0c52857c36d215b0bb456d837d174142ae0e58590a1530bcc10e50a791a2233a852c70d0f05428e5fa8725072e1e2a320c5510a6518fe31f80890c81) (q (ReplayFast.packedGroup 6 0x13e2954c6950e421e3a953c5c10cca081c13e52a58e0e14a43ae52a39d9a0a3480b50bd8e0a42f42ea52a18e621c1c28b875ca53f1a5c3498b56a4871cc427d47638e0e490a3b0c7610dce1d8a94ece5d1e4205f47eb4f2f8d3a11ca734c7070de5387e7348181030a387a734cf2f02fa39a294dce3b1dfe062c7eb52998d3a124c36752978e0e149c3ac52958d3a126c36752938d3a18ec24b86c8904f1d94413529182b242ba947d0a7110d4a361c7838713494a2e2db86950e524a2a3d3c7a711854a2e10885e4a5131cb42bb91c88f131d943c4528782724522939c043008e49ca942d16505254a0e38384cca5030ccc3ad527f8dfa19c493ec7650ee549ee1b5853aa49b16f4926527985be097413e52778e5a493a40cc72b024222dc40c832ca4eb3fd478f8301207d49ce29184c6a4e30cac91588c6a4df05c46a2526d8086011438490d488eb1a7424c84748eeb1d943ba50c784a2431a926c6270e5e4932935c2bd052549a67848e4302e23e5a933c69d09321b3a8a9c6270d321b2a3c4c77322a61e22932d1bd1c7205c47c751bd82d205f47174827a37a209a931c2f70de549863b48251070e0d7a92fc97924bb0d34189525b8082011492cc2df0505495e33186cea4ab45444165233881248ca929c2251b3148ce919806ca4a301b491980a6a49f1a6c3cb524d8d3217da925c043008e132c26685010a7a163a924c69f05aa1b2a923c5bb0e0a18c42ea52458a2e13da446c8a71119490e29184caa4831a4c2f1523f915e1ecc036523d8916288e511806c8fef01b43fb81f2a477222c45b88c6a473051c0455219a43648643ae47d7917a1f5a90cc151243122a646288a90dc948de437911b917e1f323dec7bd22360b1a91ac4050a2548ce90f87b090e321c445792318fe207528a1d1430f7914b6296922f8952022a916c8d5245722dc40c48ab916e22ac3724813918a204a914c8af10e11f1e45e87c6a44b1c8434984fd244a13ea913c7210d2611cc23892258aba0f6c3c7918d0bc5488e8f3882c90d31c9c26e88690bc5488642c921f917e1ef290ec0c72291486e0a9921981c6022a90bc38b071e2c5290ac41d0eb1484e072808aa42327d44fb808aa41f01b40fa87f78fee1ec2906d0cb102d482e28987b580da1ed4439520980da1234511ca230f65481e204813f0b1a144c246920590e2288e457885a8ff322bc3fc4a219442288c045520381b6022a900c155011547fe17182e1011547f62a191fb8396164a8fcc3bf098946563549194a3ef1ccc3508796a3eb1da41c591ac8f531cac3d451f384aa07ca8e8d1d10f2d47b645b88668f4b1e943c68b7a8f4b1e943438baea2db1574320515f82aa091c8abc0e7011542a641f88308f4b42a43d290a90aba1a0c5cd86fd0cfa2ea43b486690d1e457c3c388cf11a223048ab8772a15347b45d891e52152230446888cf22be45b28f8c2c9056945b633e8ba90d1e45b28f7c2c9057147b63418b9b0b6a19f45d4865b0f361e548e083850e2e1ccc5c48ba316da1a34175839f15fe04841088331231e47a640d91e7914e22528f2c53d0a6545763b4838b22b9478e3b482eb07120d7a8c5c3f50be91e2646788270ece1e2436f835ea2db1d9c8b68788a2fb056c53d5169a1d623028abc37b14f5438e0ac853aa1531da433491e90ee125be8bc86668f4f231443f478d92de1e343d2c57717611e363d2865b0f1a2bfc131839b059219f415a87a717512e0e39086930f0d1ea609083308f4b25bc871853121522ebc53d90e30f4a2e0c2a2917d0f511e9653d90a9175e1e3457f87a51722150c1cd87a996da0e5c83747a582b242a45d7878d15fe098c3b3896f22d245f41b686eb0de22db433391570d3e1a945d48ba30f520b9439291cf0b6e234c3d288a90dca1bf45cd87ad87ae113c2cd84c48f5342a45d7866d0f1a2bfc131876722d21b5c36e91cf119e23643d687a911821fac3b98771030e0b241cb81c301620aca8bec78d22f945de37582f3098a0f3401a50e38f1a46ec57f50a98d0e1e3457f82630736438c1b6478d92de1e342988a7b23161e948f2896f0ad245dc5c88baf0a8242a28c5c3990d2e1d9c8b488d323c6462c3c751e58f1a25bc29888c323ce1dfc5d791e523d31bf43418b9aa3cf1e340b1816523d21a748f351e98f1a058c0b291e923cd47ae790817f1fad47a63c68ba912de14c48f48781175d47a63c6839912de14c48f191e906d225c44ba816302ca45e43c287670cda1dc437a86f30d461ce28f4cb8912ea2db48ba81211eed479e4b8897522f244b28f2c7670cd21dc23bfc70d0efd478e2b9896ea3c3124c23851678836022a3c6c3990d2e1d9c8b485390a7a47745d7878d119e1eb443e88c123c21dc437e8b9b0a92153c5c88a7b1706072c2c9847f22ce45ba8f0c66d0ce22ea45cd91df8d3a45ba8eec5510a71476e2a78538a3b31ed403651d78fe22086457882090eb21d4412c87b104947562f88644a3a719ec36451d18dde0db28e7c68f0f0d473634f86cea397226c32c51c98d361e524b7c96f238f152429951c58cfa46828e1c1211f15470639a8794a37f1e9446151bd8f5a23043b951bb84c60e6c1b851b984c6199a8dbc3d7089d467e8cf8866a36b1bac26451b38a0213228d8c1650a7546ae3b3878ca34f09a40b28372a2ab020c04381da92df) (ReplayFast.packedGroup 6 0x16dc3b28997132604a47ce8b5518020e642b292a911ae229c44a85e707b610048038221005602f42385007a03a3d847e4c0d31f4304648a44f9da01e36ec7b2c22103d2199a3cfc79f002d3aee06987cc8bab2c3c2ff8bdb17ea26544cb899302522ff421386030c222fb42dd8f650baa1c4475d4f6597ea180c5f685bb1eca1cfc6ff901e9ecb16ec8078dff8e22464a2eac5bb0a5e1c442bd85d5232637fc1e7901d1ec204cc1fb80d30f9a406275dd193091537fe2dd87110baa464c1e790091eb60fdc06981190f9a401a587c5ff17b62fd45ff8997132604a411585e1161e1cec6408b551802159481d9029206a3d9c81981330816119c90e8ebc990317fc3b0850117ea17845ed8b110eca0a341458b551802159495488cf11b22344442887d0fd6148c5f18bcb979631fe0e481c3252216425e5cbcb17bf072c5464bcb9fbe3abc2338fea96ab1cb459dc7070eb52c3e5fa82090bfe26545fe84270c0609341018bec931f3a446a187728f672c3c06780d31fc111f605e802d07ed109e3238bdf084e087c094808b08fa263c3d9903c931f32fc5fe8b5b257a320a3d9c129043e191c7d0848b97ea180c5f685bb200a17844c7903288fb04a410f847d197e2ff45ad92d1190511f63068235017e04a410f847d1326265c5fa8bdb1622183c5848f61203a403c08c873f00da407c3d9852f115e15ec42d848a96132fd43078bdb046a02fc2f0828d133a1cfc5848b0f027a04647a84b0f932e264c163c06d0f6622bc40682c69613035c76b852f0b3a11ca4cecf6d1d7e410c06b8fcd08ce068c825447d8c1a04a410f8647133626745a9847d0c0617847b68d4316963dfc19c83f715fa0efc38985d4933b08441468c7f02422f54748499ba01e1cfc966901e931f1c441fb83bf0ba9183610f86470c1a2c44812828d17aa3b723e6c3fd2479183610f86471ec911f60908b3a884f087c213847d00fe04b43e68b1317ee266c4ce8b09207a182c306821f200a40d42f0903307ee00b401880bd02563af4063898e96132fe416082bf051a2c24358860b22924112584d093209a3b748a480bd07fa00b41fb90888f9b01fc3e69175028a04ac018802907ee02f45848fcb1f46066475e4b0997f2444c96c86b121023b542f0828d16a911f6213821f0252022c05f87cd16262fdc4cd899d08fa40f4305860d131f40a44c78f6688fb04a43e6899d13362fdc05f8bf9057e0a3423e86b10c1641147c1898f8266452223ec12917ba26744cd80bf212641347c692c91dba04cc29780d5229211f45e788c38aaa11523e6c7cd1f3a4b523e6cbf91f3a1abe82683251f19109e10f842700fe1abc95d815302923f2c7b3819f032e3af46408fa28d5f01fc7e48bf90f9a1abc8ba81451d7604aa3e6c6090d622c3c6f4828d1daa1dce05e809b0ccd1abe113804f025a01fc3368dff212641347c686af01a61f342808153029e3fb479a80ed0ee62c3c14681971dba32047de477380761bdc3b2871b0e8222e445988a7118a225446185e30ee60ff40bf82ff00da041488d87b08f9b01fc3e6828d1dba02f404d809304fd1f3684d8f8d16124b24282819f1616075c8894427843e3f24094808b017e109c95d9005207a36a48148f67009e187c30e86090c2604cc4c78bd917d601b408f87110f62175445f84b909660f5c3e68f1320722f2c2a28106884f3f245fc84270c121ac4587828d1daa2f5606b83b6884f04a42138b0f259e2f62213d04d02523e3409990930d5e37fc113804f017e1bdc33687650e364afc14682871dba035c06a8fed1cde00e45ea85010e8222e445988a7118a225444d88c30bc619643b9877107fa109c0c1925097ab3fb47c690932592426c2c6819703462f547de90a10a6216ca95fc71b21261abc0948f8d1bfe1bdc58492bf0a0214bc3a088b91162229c4688895119e178c26d90a1239e15c458b52bf96123e34964909b033e141488981d916153f267b28f9d0252052495d86b1208a1cfc8464f9d9f3a3e868029029064a3d9a7cecbf90d6241141928f829ecb409482683251f1a45d40948145025601fc75dd2db1fd92f7e10f8647257e01fc5ef8cc116ba2ffc969821122ea05140958029017a3e747e281991d692f7e5ef8b6118063314108900517f34094358901c97bf01fc5ef92bb02a6052496b8bf90c123d947e48197033e3e8475d8c81813202f25efcc81162a2fe43049025051a4b745fc860917be4b240a983b699034b046408121258a4b760a283b6a58b0edc0eb815325894b0603f8609258245d40a2812b22264b6e01480bd25b33b740cc8fbca58f08443049024a57f087c323812901164b4c96392bf25ae2fe4304903ca5af4b543048c8102423d9a96ad003204e0c947b252d399822d745ff92d119094b1e09492c716c232246018cc525a308440908f60a58f04a49638b1517f22f7c3049025259f0a3496492cd8a5e4b2e0ec83b6a5933e3484d8edd09ae1364850846721114b1e9608c8102420edc0ec852f258b326c961c5051f0d4b06304902504222cfc0908f8ca57f2d846448c03198a4af609082111eb14aee81e90370e7e40a295cc6f30202027a95bc6650de54ad67ea905b0b1a417204fc665013e45e2959c6930bc94ac637486ed0eb14abe0298057056d4ab638286310eb1462e398869d0b7a189c8c552ab80b2))) (q (ReplayFast.packedGroup 6 0x200643d88008ffb21ec3fe4835917e210a3ffc8bf10691ede45e87b68f3f22f43cf47b9917a1ffa372c8ad0dc912c643184b08f6f2184258406d8f7201b23d8c7b700d91ebe3d8806c8f471ebc03640178f46005a4cdc1ef0b9520c6418883f11b61e3a467c68d0b6e463a1afc76906bd0d963b4836486c31da41b047718eca1dc23bcc7650ef11dde3b287768f1f1d9c3c745c98b6a17222e5c5b50b95226e02a9158912b19ec94c48678aee14ca403c05722e50a9611d82a48f4308e48a5465980ae4532306c5bb232517f602a91748bf7010c89145f9847e44d22fbc043224d17d60a691108433015c10c421b80ae086a10ec0570439088602b822087ef01641fb421f80ae087a057c041015d07b62e081ec878316fc1e04111808604422f3c5bd0bf9049e02a812682570154095412980aa04a205ec0530179049602a81248baf16ec2eb45db8b76176a2eec5bd0bf517662de85f88a1316f42fb448b8b7a17d2103c045040d0f6602383d888fb16ec2ec44278b76177214bc677248d094e02b9190849b2ffc126865b04a60a5c2ff8b550aee2ff4588812908e611b41fb802d006602f411080d7084e2c247b3903b03463f2a213d0231f8a068c7b0429784a6109c14b8bfd0cb62f6c1a2852f17c610a62b085050aee426214bc081052e191c81e44278cb63d921a2c57108e611f4236429781021832129cbf517b61d9458881291802224c1298297068a2ff4301868317d90d165fa85e1045617fc5ed8b110eca300444988d5116e219c2b28727132e264c39d87610a0232042709029206a40ec81981190816119c63f429791ae229c44a88cf11a22304334865b0e4e1a542db87650bce0f6c23686830d122fb45e686fd0ee214fc2b48be284a72fd458887651802224c46b88a7112a233c46888b10e4e1a542db89971326178c959820b04a62ff437b87410a121364282848a84a71d945fa85b7162230041cc865b0e4e1a5444988d7114e225491380b12566083c10585e307be201c4cb89930e760a5c8148f67052a046408f8253002e1e844128344852f264c4cb8bf50e4e2c4434a87651802224c46b88a7112a16dc2f183dd07324acc105873b1f3a196c913889b119e234446088870cd20a1c32c829701021a0c32142978eca265404580bd0c72024c5f686fd0b8e1dc41e1853d085211445e6424d97ea2f6c3938b110d2a16dc5ff8129084e09343538c01073215948cd88cf11ae236446888a7110a21f444a87eb133a17fc3b08501052e179c291899b20761194819499b97c62c441468bca852f04a45fa8bdb049a1a9c4ce8b1118020e648cd88d7114e201c39d8695132e264c20085e1133640a47b38297046e04645ea499b82522fd45ed824d0d4e26742f084010e76265c4c982351336020410f9007201d266e0948bf517b60934353899d046a178420083db0e7619844ca808b133602c4062846f17ea178420085ff0ec21cec5ed8997132637fc3838fa11ec23db4881919322923d5c5f681390b8a3bb425c8f7c9f4304640cf914903b63f326ffc59d076d266e60085650cc6265c4c9899b2266034c80e499d962230041cc919b11ae229c44a85650e761c9c34a85b7132e264c2f192b307ba082c4ce90291ece40ec08c846b18ff3af45eac0b3229126764c989970e762c4460083990b6e466c46b88a7112a1c9c959820b0d2a178c1ee8f9d0aca265414682871f922fb431c808b017e266e804846b1d7e3e8474845d58a4616ca126c66117ea2f6c3938b110d2a16dc4cb899302522ff437b86a718020e648cd88cf11ae234445388b1112a09342f187410e864acc0a084d90a0a082c245cf831d763d9a126cbf5162230041cc919b11b222143f588d5116e219c46788d110fa2f6c2b28bfd132a04a4126848b043e266c045448b97fa2fd43018bed0bfe37fc101424d97fa2fd43018bed0c22183c2ff8bdb0e4e265410485e109160a34101808b133a1cfc27081190f6643bc63f8be28407080c126442797ea2f6c3938b110d2a16dc5ff8997132604a42ea84270e763d9460083992336235c45388952566178c10583dd17aa40a481a8f671b5204648a480bf018e1dcc75e4bd58252264c4cb8bdb0e762c4460083990b6e1c9c8cd88d7114e2254959820b0d2a178c1ee8f9d0eca26541438fc917da18e404585b717aa489a804cf8b1f42412a7e4d19b11ae229c44d88cf11a2221c2db87650ce21bf42e3919d0cb20f0c29e8429089e2f327ced093209a40f47e48f8c9ecb1cb44c7c5770f29224e1cc85652551109e2ea8bf517b61c9c58886950b6e2ffc3b2899502522ff421386f701023d9431f823f0b763e744c785e51ec2223c449877311a222dc75a88b111aa06dc3a0919b0a0a30045878be29f3b2fd42db81291ece1dcc75e81b71f3a2c3c9138c009f3b2ff45ed852f17c6141481b498f97fa2fd45ed872716221a542db812905160a344c78f9d1802159495488cf11ae234445388b1112a1d0426c85e29f3b2ff45ed8b0f0ee614bc5f185051dad3d9639386950b6e380481e8f8d0ee63b7414690250bca0884447803311a20fdc458908909b21d02587c5710f2a11cc37687728bab2ffc58785d51f3a40146d48f649f3b1cec5ed8997132604a411a8f9d010202fc10f901d201e3d842058fa09f3b08d439d85ff17ea2f6c3938b110d2a) (q (ReplayFast.packedGroup 6 0x492101c24d17ea21a410190ff224e0a1c2d8d0c317fd0a1e5fe8b1118020e6445b88d510c2235c8f386f7050e16c43018bed0e221a0c5888c010732434c2b38b0f17c516c689190c7204613b42f09086850f30043908b1107321a544c9904d212617942f190730e82082c1d481411fda03442c687cc840721a45fe8b1118020e645fa88b711ae2234101865b0cba19a43438bff0dee46743418bfd162230041cc8bf50c7e2fb430185c7212641cc21683a323022f32101c20321ba2ffa101c86917fa09345888c0107322fd445b88d723ce1bdc2d8828717da080c5f1898f179a2f5638887b387ae434a101cbf510d22ff45888c0107321c8445b88d723ce2354430824d0b620a1c5f687b30c1e1844101871316d62f542b390c697ab1bdc4c989970a021d141a085672076424406982c6840726644ca85d72206080c965808a8f671bdc34a8999132a413484985e50bc61d0481e823307fa08240a0828d0f66080c76e80d701150a1e39086950c063f242f28287207916c65fe86f707322fd445b88d90fd6235443088d723ce1c8434a85ff0c7e191c2f285e30e8209141ed85010b622f8c3888427161f0f5c5e6898f8cea14fc8ce45b18732159c27c903b0b62044c14681c9038921a6950824c8e7b2f7c2c843458e0a190a126cbf516221a54094824d068a2f545ff8f65131e2ff4893873d0cfe2fb437c860322951cf6126834517aa2ffc7b2898f224e2ff487f8bdb02522fd45888695210a4094826914b04161b5c39e8b0f10d13d96126834517aa2ffc5fa8bdb02522c4434a8c01073222dc46b88d523ce218485c8bfd224e1a1c3be86f50e164024897434597b626642ae85650ac230045f186a708e603641a24bd5849a3d948938bfd0dee04a45fa8b110d2a2f548a5860317da1a0c842cbf517fa180c5f6912721fe4534867912717fa2f6c353857117c614bc2829085217a442a867cbfd07b61784807873f0ae214bc867514da1fe2fd47d090230dce178486990bd210d452e5fe8bdb21423e348a584d9213615c4297514b97ea2f6c39385e323ce15c445c8be3226b14143a04b0f97b604a47c6811921262c3c26c857b0a5e426a832c25106c92c3e5f1899913261f3435380bf161d2f5637b90ff17ea2f6c393812916221a546008399116e235c46a8bd523ce2184891912f0c0617845f6906508ca42f4341910b8b7611f41358666a0cb2c44600839920ca3dfc88583a91da2067c7ef512f8e4e178c3a084d91f19449e1248646a2472c44600839920e23e2c88583a91db6067c7f54f6597b63d942ae8565180244463968fa09ecb401c7b28669049a43fc5fa8bdb0e4e04a45888c01073222dc46b88d511a6479c8f691bf222217fc3b0850117aa178426e86d70ee2148c5f191218a862a32888cb110cb61c9c34a85e307b6442c2384f659eca401e396901c9f431a9c3ca4f658e76093487f82bd17ea2f6c3938129162230041cc88b711aa47b47b285ff0ec214047d08bd50bc2083c10584dd09c212b408c9111217a17fc6008399116e235c8a88bdb0d2a264c4cb87070eb61bb4232866721a6093c5f682950c0a02d40599006a2232c4460083991326265c840904320ca102c1d4910b1fbe45240618ed097ab0e6415e901717aa3d841d4819f1f893e865888c010732264c4cb904b20e242447c582370752102c08c910b1fd645240618eda9ecb2c44600839917ea22dc46b91e7049a2f6c39386950b6e26644ca85e50bc6083c10583db07ba0f7c8888fa12242022c1248e010ee63d92890cc010b6e03647b24fa197b604a45888993132e11ac8908f8d21263b7408c811f018e02d47d05121932a266412482dd01154446885846ea21f02cc7d0510b9332265406c910985b2022a874d0ef17c5433e80f85e12109431e825873f213142f61df83f6931f1c0c396877d0cb6263a80ec6a7131d09364cc90c3049940663018740a013180c5f650078232047c7d0c79f0f453e763b392249ecb1d9c9134ebb85ea45da6ffc0511d751f3602887cc990300e492848298ed220a23b9c0530ee531fe2dd92a690d316dc434452d894e14b25eac697229d2f2e020912096ab01048844b098b7642f24cec0d1240d234602c912e918b0dec86748bf871643a2449c767112522f62db92b2916f1d9c95448b582fe46f2457c769218d22b62db9240914f19f492c48a58cfa49e244ec03d23e522661c3915a911f1d9c8d6488b829a442a444c3a7221d0d8e3b483628b8f16d42e34105807604122f1c5b70bc507d601e81f483e700f40f943c9807e0f22051c0390145029601c80a4814f00e40534123809a048a084c03b021102de02580b6842b013c10a4217809e085a109c04f0425042e01d810a83ef00f40fb41078076041a1f1c05107c50f9602883e487c301441f043e780a20f9a3c5c7670f1517962db85e48fc323143f04885918a222243dc8d1111d1f9646887e4908f227442347fb913a1fea3e0c89d0f81217644e8898901f22744074851913a2172427c89d10a1211645788448fb722bc3ed47cf915e1f3a41fc8af109d207641f881c8fdb20fc3f647eb910a1faa3f1c8850fc521de45391ca90c7229c4524861916e22d240ac8b7102920f645b888a896320f42584849907a212242fc83d10ed215641e885e908720f442a483b90f620ea408c87b1021) (ReplayFast.packedGroup 6 0x14f40ac8dfb17fa1c6496987150a9e12f45b58bcd151a41e48ad81cb23fa0df421788cb032b1f8c0ca4dfb8e0e1cf65de922504062ef45f191090f9a2f6c8908c010a6614f46fd8bfd0e321bdc96985050e791f3639b87cc9bf72ef45f191090a6614f41018dfb224230043b385bd0e5e1f345ed87231cd2153c17292e10a762f3454692d30bfa456c0e585911f16231c26988aaa5bf18943d947cd8b7a0fd43e684f6a2431ccc3508794977b15a45de92d117c62ef4383912117f949061cd9240977b15a45f18bbd17fa16c4890c57317b6141437b912125bd2ef62d88be32242080c2de872f1cd24b845f192df0a021d643ae85ff0c4a18b45de8beca5c3080c39786ff0dfa2dac5f68625069a1d6a96fc577180215cc5ed87230aba4b4c39e52dd8a0a16428cfd19f09bd4b4e43f887d237e429c3b8864b0f0d1eb634087ac8c1b18349698218a5b717fc96bc5010e814b568b5927c977b1bf43388bbd069a0d54464888d0b8e0f0c26580f90221177639786250eb21d6c280835309ba0f6c24585dd0cb61964969c1e30bad4b463868bfea59f153c30787b307ae1084297814f0999448e89188caa59b49f48b48360a597065c7bd52c987b21312962c23f043148f68a0830b0221080e877820297eb0df43bc420397c644245fa8203010e020c54681db2297072c7f5512f879221240364bf58406021c2b9812917b648f45ff855d17ea452c2bb8c010d262e0c46b88d523ce218487b912ea58319fc385877aa29748f48a552bb882610543ac523d8ad215745fa8be325762ff438d86f70ae62f6c282857718022e0c46a88d310c246fc3a0915b24794afe3b98470a57b21ec45852bb97c615741018bf50e0e149c2bb8c011706234c8df92a9179a456c37f86fd16d62fb431b92b3869a1d82954c3d10a9e1312953cfe51fbe13647a84b098c6e2c2294cc33306294a4604c80bca4b303d409251cba37e22ca101d0ef040545de07d9175828e0492101d25904062f8c884929117fa472c600917717b645d4282815521314a465f1910924b2080c5fa911118022e0c46991bf177a489292cc56924b149e61258642a4b315741018bf517c615dc6008b8311a646fc8e58bbd2295472e5fa8b8311a646fc46a88610e420ccc5fe925117da472c37b915b247a1d0a928c6f90c061d0a5dec34d16d626544cc90f50dfe456c5e69251015a1a2429e8bbd08ae49f41eb867117d949461a68b6b0dfe1dd43b88669177b26644ca834d06aa43d45b58b0f015a0de413f825d1779098615c82bb04c20872408c8110f61491e0a68110a483098c1b647b38d021eca885d1410221080e8778202a18f3fb47f2873f1f992f7e3d888110589264e10283148a3f431c85043458aaa16ca101c20317c644241a28bdb0a3e264c5fe85052132054c5ef8fea932744240428bf5222230045c188d3237e14a43b0864321ee264c5ff4997846e08a445e451f97ea0d145ed872717c64424101807f010a265c5fe86470a0a15dc60086931706235c46a88d323ce21848df851f17fe154487b85390bfa44ba28fcbe30dee147c3a0910b095548f68858bcc932f2f8c10180850aee30044cb8bff0e0615443bd867f0c8614a43b04997a2122fd45c188d3237e264e04287070a524a943b086ef0c86183c5e6915b0dfe2dac08783168c1f153c1eb84c4868b2f8c8848203025a02145fa8993132e133c1a28bfd0c8e15cc82590a1218e08dc3078153029e05247f58f331f16073c076922782461f5c3d1451f8e361bdc8ad8bcd0a9e442c84f87410b0e424a1a2c731010a147c3b083450eb9080e8778202a40f2f342a28a8ca36f12443408555236d44be5fe8bf517da18fc37c8603225d46b634091b6a31f03ec0b34b118a461d82167c2d3059e022a101c20317ea2f8c884918f235a2ff48ba8b11240e30045c188d3237e43dc5ff86f722b648745e652258c822ffa90ec54f0a65481e35491c0a3e70e7c8dec6a90f35463e5f182030d5615cc5ed91ad17fa14bc28291bd0aee30048c791cba1ee2ffa8c7cbe322122fd45c188d3237e1bdc8c7915b179946f65fe8bf517da18fc301909aa35b080c8a586ab17c644245fa90fd18022e0c46991bf231e2f348ad86fd17da464e2dd825923231a0c333518f97c644245fa8b8311a646fc2a7918f0cd21a045f686fd22421dc28c7d1211bee0964333515b8a7e453e33a8770a21717fc3018bed17ab1a045ea50e98e6a43ea101c20321d244262ae85630ac230048bb8bda840743bc1014b1197fa2fd45f6863f0c064282101d10b040611e45888bf517c6456c8ba917718020e6445b88d9110644245ff914f0e1a45cc25551778d4e47028bacbe317fa2f6c29785052131456e230857322b545ce342855b0ef5456e5f18bfd02522f6c29785051dae3e1c0cf8fe522b303940ed514d89ca14ba885d0ef04062fd4885914d17fe1c0c3be86850956453e07280e7076d45368888b1118020e6445b88d911062f8c23c9108a217442c8a5d0b917fd448e441858ea217080c5f1847916222fd42bb8c01073222dc46c8883221347f454650cf8a9614ca842c72d0ae31a9c126c5710f29080e12682031f431cd42ba8fa0a0133abc0d08e909f9307241da4f658492190a587c2dd221121a607e81248f9b14ec37984ff01fe226a101cc010406158c874428781f6)))) (q (q (ReplayFast.packedGroup 6 0x503604980d5015e02f4a05c6ab223d50260b3933f01794efe0a493bea80f03b408454058cb6114a9a1c64326861922226c44d0ccd500e179826706e55006082834327ff20943e953e187f60eec08393e107911ee60a3823d06ad084e3dc8213050a02f22e6c5cd087e0f629fec0c90072013407687af22364fda9fdc65f08a94fe60a880d722cd029e0be80a68d771b0435d8666a7ef05f408353f581de05a408353f380d6019c031887190e214329e7c41b0cf64f3a9f8c6770c8944c620a85f12262199a3efc8430fbd182e350879c842b163484c41f5809e00f40ef860b042a1ee43fa87a30c2a07d2424c3c910921f129f7c0850a5d4fb607384aaa7d701fc29753e9888a12aa9f3c44709554f9637384c8a7c7196c22a53e190921f52907c1530a5d182e01e860b0c02483a9efc7570c8d4f7607d889aa7b703f41b951898cda46229ecc401247d4f5e09093931f0d111e2238666a7ab08bc01e804d026647629e9c24b08421d5c32453d18a5e1c1c39786f2896f12dc37953cf8b9a0f629e6c0ff0de54f2e0768106a793079c10353c7861a04429e2c23904311ff62e9864880d301a4032806b03e61ff43e987c3278704149e0c00d01454efe2768126a77b1d5c1ab53bba712041a9dcc0ef02e2041a9dbc095015d4ed63fe87d28dc3023c05b46db8db61b849d9d183276343341af53af812e4eb607080aea75709041035189a3121dc28b3c04722cd4ea68ec806d0fba210c091801507c14e9e4308742a74b1c5426553a38dbe0d7a9d0c4091bc94e7e6ea8d950bc237ba9cec7fd0f6122b6390919b231a22b214ac251052942f620790bca737096c333539990c223529cbc1df03e54e4637e919ca69b1c949a95311a35643e68568592a1bf17fc3b045dd8aa217725c3c6eb06e517762a485310aee43e42b985dd15ca328464281cb0e4614f48dd820316ba0e5c9b788d711aa23648f3922b23da220c5c392dd19952e1e0908707170e2eac17387a9065a082410883332622318a5c3c70705da4d341a690de8bbb15dc2b990f90a6217746388ac90e4614f48dd8b4326de234c8df931b272a2e3a2eec203072e1c949b988d511a648ac8f691bf170e072c55e81210a9e2abc8ad86d70dfe177426f4b8784064dcc46c888311a646fc46a91ed24561c941cb853d0b22153c2ee86ff2636456c55745dda37617749ca8afc8bbb080c9ca8b87170214148ad8ba90dea1b5c36c86fd0f522e6410885dd18c54d361a693410ec24d3463150f98a6215dc6678ae70ae6321c65181cb0a7a46ec1018b5f07264e5c66686f70a0a4e442c88bad10fe0bb42a791bf21f21dc29cbc20316be0e4c643872b024214f49ca8bad05ce153c3838c690cea2fd4463922b23da0cb43d483330412084466193118e5e1a8c988539585da43629c9c14502514e461be83391faa4e3e82a83a7207d4e360d58ea6a7171bdc3ba437186de0dc437786630f2d4e263e087d0a70f47649c352f98e321e2a1d0c3a125f14e1e439850ea70b19d43bb538381f6049a9c0c2e706594dfe090832ca6fb1c649a9537b8e2a1bca9bcc1ef0b914dde351873707ea122a9bac4210c914dce1cb888ea6e30b9c455536f87321e2a9b4c39926d14db63388770a6d70de445753698d2e46aa9b3c71b11554d9607181daa6c71c3c3be536186f60de453c535f84b209fa9aec25905714d6e102831aa1f319a433a8671139e317c10290f8a56f0bb495b913ea6b30ccc197535784221ea29aac80d10420d1a4c9c71313254d4e3b8916b0f154d4616483a290d3145c3838731254213ec379835510d1147628e933aa5fb1e643cd86ef25f94d3e39b86f2a69b17fc945534b8cea315a9a4c72d0f314d1e0498034a5c71aa497153458ba6190a9a1c72f0bcd2d4e34b8b52a6831cbc384533f87364c7299ec39b05920eca99dc7310e112fd637f8bf4a6730814858836c88730f0c21c53378e4a1c7c66653358e5a1c22986c2eb26191c26384834d0eb94cce0a18124a66308142eb532fa31a4a2a996c7370a1147a63948211251647a4195532b85da0dba994c37d17594c9e1c48c3e84d309a41b853258bfe1422991c7b70f454c8638890daa63f0814213531d84c644fa98dc37d0dfe1dd298cc8610e894c5e09585fd01fa0dba98ac33325414c4e17587a8a6231d742f3850107b61382987c6f722b54c361738b78a6171c248685309829204a2983c39307122c8a982d30517560ddc61e530586fa0dec5bc5303847a087a980c081010a076a97fc6e70dd61e5c97ec66306d94bee19c8fd525ee40fa97cc6a904c6474297bc15103b602041ab496f82ca058c1b5896ea5eb020c1ec52f38992131c978c71107b14bbe1e684c4a5db0494975c07f09554ba60ad8360a5cf0bb418b52e5828a0492971c39f0f394b8688d87aea5a30814912c683084d481e1ce84bca2131aac3335079899a054c20c852e918b0e444624ebba3b6153c0b28eba9bf719341b24bdb85da1bca5dec7a70b2112262058237144612225b5c8d3237e1dc239ec6710dfa1dc225ec25d227d080e1018bbd2242300425e873d0dce2dac2b28bdb0d4614cc1fa84f70b4211b239ec203177a4484600873d16d72ef49128bbd097a1524867920721391f360fd827a8e7b15943e68bda897b1cf49688bbd040644846008be30e7a1bd488485330a76) (q (ReplayFast.packedGroup 6 0x4b6054866d0ee24c6c37a86d50db21bdc28c8af726f224dc4998af90d060974096827b084e175c140824905ba0f5c1ea80af22ce43d404a92a50dde0dca096c523025a1bbc17a875d0eb2491c2e984ca825b097457785230d1e45ec1b9838523062354915812d0ec21d641998731065a048457a412d8d1e460c46b886323ce24d4498866d0bfe18942e986b30d6a2bec06988ad117a0ff411382c3101a1d8c91f812d0bed146635782ed0cda1a3c12e913f070a460c46b88d910c61fac28c85ff0d6a0af459c92b3840a1a0c13d4b3985da0dcc0ac913f070a2d04291834d26760edc5868b390392159485b45198a3208145a08523256514661a68314815319b405485190a8650143b886f50dee1bf49bc8b250d5f2d34176825d0d064ce228cc0a90af619b435793790ee2456c29e8a6514b2294c28c8613274d228644288a0a74f1c64299855d14aa4dcc19c87b3a74e235228cca5f0e220f5c59892cf099a14644cd46af8cda1a3c38a94370e321bdc3b8915b0a7a2964299855d0f0e235c46a886310c21abc2ff86130f66297aa1cc6130b924c7c3a1543781522992a19c6130b8d4de637b86ff15fd4c7e44288b28d5f1acc2c3874083f322349bc40a983f2456c36a866d0dfe1bf437a847f0d5e1a3c0549405263e24ec49e8af1163e0d3410286830626109c18a810f021a0f3c1ea82ef006a2c3c12f827aa63f50cc5778563263e4dcaa19c2ed22f60e148c18563263f236444191fc815302a45298a5f040a1a0c213834d0c7312fc18940a994a623944718a5f0d06081498f84c90bae0f3c1ea834d021e043431c9167062a2c3c1779435015200d24a4c681089e115c86980e10c7218dc04541f992921abc3368707286607e42a194050ee21bf43078b1e83f31c1c47288e314ae2cc4954854f23b649fc26284c906f20f3407b868914a60d340878b0f286a02b4055808b006a07e41778314a86b0a0c13f81fb04be00d2a19cb1914b250162a1837b0eed2526357866d0e0e2524a0287710dfa1bfc57c860f15e550163368949280a1c1c357853d0a861db452c88e511c62cc48ed8ebb02c60594262853322f645e41e1855d070a39a452a888f0e5e235c530888d285f18042e3542d90c61ad2a02c77724fa150c37f8a529663183c52f49498d5e19b459885430ee21bf493682ed0e0e0d3418b8315021e45ec59782ed21b20dac344820504022524954808b161e02b413f4b3194b242cc357857b0d1e2cc446b918321571c9452a4b3190c61c1c176834d062e043c18a866d0d1e1ab49a0876114c217fc12288ad0d661ad41ed8479057a0edc0ed80dd01ae020c238864307ae5012597c205165d1abe35785170a0219b43478b31215650b4a1986d70daa1bf4a1a838b285e1ddc2a18a54a85f1b5c36a86fd286a0deca1754358e0e140458d8b1f0abe4b7c3d98787164217fc46b88d523ce47b445e84df06522c12a19c66d0d5e2cc43b88543285d50c68538786a85f0e4452b542d96320e2c58354298dfe0de493e50ab8cda14fc8ad87770daa50bc3479428966314a438386af070a145c2808b31215650b41c284bca85b1a3c57a8af30e46157ca14d431215a1e1a855c5010cda1a3ca1485430ee21b542a7942b0f0e236444190aaa85342cc3575425a2fe1e1a859c39714a92cc633682f90dfe1dc48ad853d0a8629644cd91db099a05940b18047079a239401a8b2b85e645ea357c5010d1e50b4a1591ab11b2220ca188b2b0a86296459585430d1e50b4a1591ab11ae218c33686af24fe2cc2357cb2b0a861a3ca16942b2356235c44690b30a4e14a4383866d0eda1abc17c899b099a011c1e183d711ca297c587825d0d12172c0f7827a933717dc8ed46af96561db42a1868f0a2e50b4a1591ab11ae218c8f3888d2166149c29487070af619b45988a5324da0bb44cd810d11ca296c39191a722f2049c9e886f30ea229843a788cf0c021abc52a499b899a43541e1899a96631c1c598942909992cc652f84b90e0e1ecc34085ff0d6611e42274b2b8a02145ca16942b0d1e46ac46c8883286223548f690b30af619b43b8858f0dae1b5437e86ff08f22cac59884b920431a242274b318e0e13341eb90d115f12cae2808b2b09ba2bcc1768b2f0b76149c2948707284a4f443a884b91662176c84f85e122064082a18c47f0a7e163aa16d0b30e0e145c280866d0d1e14f425984b50ee21b5437e86ff2306235c46c88631106153ca12847f0d66163c2ff855f16722bd410285daa1a31c1c17690d0a84b2cbc57985bb05da1bcc3a78316a1671c1c28b85010cda1a3ca1287770ee21b5437e86ff2306236444190b3096650b423f858f285f157c58d837b14b550b62a78b2f25a22bca859c68f2306236444187070a0250ac2c7847f21660dec58c8b1f15e2436e34490daa8571574299542987ae297a859ca5721662962a12c66d0d1e150c29f942514b250a41bc8a56a853295c859c68f23b6056429385292166093c45f8a54a1671a2447288e314a62c3c13f827b015a42caa12d27d0daa1b648c188d32196509452b542787ae1332a12c36102b2476c52c54238d064cc2a10c53d2145507e8bf86b2a83b318c64b541ba5160844a0cc897103a0cc2a0bc63d24b6022aa0ac4ab01b611da3a8c7510e961bcaa09c30103e550460a387550e9e049ca07c0fd0de5) (ReplayFast.packedGroup 6 0x1cfc767897309860c0473f48df809e3ad48818eb100a23b44044808511be3b5c27683f70062049a46fc04f1d6a08f475f823f1dba021402d85010e7e1d844b983011cfe13d607a811080b701447688d0f00b61c5427a940f024a013c75a8d0f00a23b4438a805b28fe07ac042947d0439016e0278eb500a23b4402d88df028e052488b8ebf1dae17c439f8edc80b70be4003805b11be043ca3a8e7f10de446c08448df91be1c540278eb500a23b446879480a8eb016c02f814502923abc76b94750a2551de0288ed100b6017c26784ed0a1e3b5a46fc8df00a23b44209840f2749237e043871500a23b4468780f511be3afc185947691bf014476884130112021c041871511bd475611f91d4a9071cfc2e28a1892cf0c042e28966a903049c018940f0be60fda46fc04f1d6a01447688d0f11be087401781eb28ef51fc09348df9dae013c75a80511da2015468785f10be651dc76e940f0e7e049c46f83ed011551fe27a86f2a8fb01441fa8ed0a22f021c0429116a8f708f410e547981ea050c09354778be217cc3ac547580a23b442c685831daa116476d54738286051c73f83011d7d519638691729c9339241948e26a8c3081c18e82450a11516e0a58110a883179c962848aa6db476c2a7936ca8671a24140543182ca09a29b6c01f05da1bac75d83cd099a4c660a785f6a3cb1be4a19518b8e5a5102859c0e501ce0eca598c67b094a1b1606e84548d7f035c94842978d8a1afc33340a98152298ca2d829714b62cc45348565052e296ca2d90b3231614d2859c53d052e296c391946114ce18342a78a590cea42cc9a9518b94aa17f48e150b1a6322352598c39d23512cb636883ab0ec1266e87a808b0c7a1d8214bc297216122c63929182852f5194534945b0152298c2b18297118e230443090a717062984306918b26ee512c53285ff0a021c643a04297a8ca29a42b1946114ce516c306899b14ca1c648f28771052e192ca1888b093375184533860d22b62964598945b0152298c39885170e0e13ec5968a5f26da14f4264814313352cc65988a650e620bb4a328a690ac6516c6fe937a96630bb4a328a690ac65184533860d0e3251d48df930f14b251dc2ff947311aa21843a0850128d21c54530946b166151cea328a690ac60bb4a395477a8ea46fc9878a590e321834a34871517aa298452f946b170551d64699473970651a453052b78e6e4adaa38c71517b551be0178206852f18348ad8a590152298c33e871926da297c14b874328db17fc5ea546b8ce2180c28c54698b7a1cdc9bd54678996112426454658e6a02a453194638d365102a2ed2d50f0d1b4e8ff86d18da6196c368545b8ad215dc534855d28c2299ca2e88c1214e516aa30c0a914c6517e33c90dca8bb02a45318a5d0c1a456c52c889501520b7c531545ba6e62952a2cc7712397472c3a054538e6a1e62a26c5e30e820f6c28084f683eb08c40fa40a98152513452a872b14b544461ce91f6815302a45348577015229a4a29911114c9515e0908f4ea8a7514c52e944d14b602a4534860d0a0a1a9c299853d0ac2515c530868d0c121d0445c88bb23ce220c2f1858f07b611e423654578e660e743055453815229a42b59452a8ab051c094487b90f62302a29c0a914d20e74a28c6a70f35513e46488630d6551360548fa114d102a605490b0a8970fd439b84f6a46348fc91854498d0609faa23c4790bfe1acaa22c6130e8142ae17e85c8815342ac34785630f0e234c8df80a92887430c533512b8b7a44aaa20c39d0f2d50fe1e185c6a87b23544308740a87742a446d9182a1af1c4486b429785be097413f827b14aa0814529833914ca18c414b84410da54c7e98f85c8a86f1a64530542d8aae299aa15c7bf0145202e06582c30146487c405541fa306194c1af53a78e864de643088a2a673188c34c86c8a6631a6c8e0532182b214e2952c56f22414a669cc91828aaf1a1c2ab50db88360f62306c60d216343bc52e460da162299c3068a690dee401c53250b78a021d72306c60d14ce42c637a90c096831a3c3378b3988fe1aca306c6f50dee1bf437f8a6514be294c30688d3237e02a453186770c624cc2306c6fd14be1bdc53286d50dea158c5c191cf14c2298c31286770c1a4932342c68526c52cbe2ff82bd0d692cb61eb829695f71a3c38c8613283e460a57cc205126f09ec14082dd015d04b6054866d025a49fc37e837d06f61dc429e8545126e2bd68778b1c926f24dc57a82ed21b21c5417691a702c643bc4a18945168a2cb41a691790d120c54734853303f61cbc398803511a20f341e04af7848a190a49bc6fd0cda1a3c309893715eb43bc57b4af3872e42da49bc71905da1c5428c942b0f0d146646b88d5111a21842e4874303de4a62096c12d015219b428c837d06f62bc458e8b1f0e2a0814341842707ae2c642a287710dee2c94291834d0e121eb637783148a3304b4054866d0eee49f429e85450dea1bdc37f851915e6476c3d681590a662c7c2ae839121751eb62dd83d717aa1a043078427099a14cc18687ad0ea22d12357d42d11ad04b6054866d025a14f42a286af24fa1bd437f8519126e436c579d0ef16591abe2a2853d06fa14643578937a1de2d0249ac7eb03811abe35789318d024c82357c71305da2cbc8bd825d0d0642c228ccaf715f22bcc38887ad219d))) (q (ReplayFast.packedGroup 6 0x55de27881268a2347644398510aaeb10c40c59573811e55ca86bc68121ad55ce06080a4aae309bc333556f888e02baab6c413011555ae3528666aad301449185567888202baa6dc0e129b51b0620f86830d821922141c4212ac509e613c865f05051f7e09187df07c9559617c8108aac7054ca8d55618bd6086c34f8646aabf174c322555d8bbe0872aadc17d2ab307549e187eea77b05549de55578be20872aaac1712a99445e88b8206aaa71124057555181ba02baaa7c0cd085e0292aa6c091014915e639a857908d1552e1fe83e0aa93092c0455547808e106404555458c6219dc365512982aa44a2aa1c7ef03a9550621683c8aa7f024c06a80aeaa7b091488a5537a43e20d4a9b553b81ea049aa9cc41d0b4e14baa9bc433030a0f2400880a4aa6b02545aa431180a24f6200dc01b0046022a00cc0190042022a184c31106121bca9e1d21f27854ffe9ff810aaa6710cc052553182221c1c8a0552f8e621cbc1fb552d80a20eec897552b8612081aa94c24b0c894fd609b93f4aa4f025c333552589d25472003c03b03aa1fbc3f8911b247e001c08348758a2621d41a355238ba60f62a79c03b29e5548601d813b081253caa8fca9b14ea0de456b551d82924e0aa8dc04101ba022aa8cc4630ccd1e761fd83bb07c20f2441a884c88d31a9c3ce42ab88d2199a14fc29f0556199aa8bc085010e17c432347fd88361ff2a8ac59903b5544e2e8831caa23052427481268f631ec441283429003013c20085e10f62085e4008216a46f04ec08392370a19543e12582430bad543628b950b8e0e132a427c84f23b200141f050f181ce43c2707c03f080a476245ac8b51c1e05b470b470f8e1e1c2c10354c98d0e5322a77d4ef030605b466c550989b23502442c5c9110a2242053c0c9014d541e6f785831bf1541604c9178a8ef51dc56255039a9e16346a64973a99a25caa7ec66529f935d6a6e8d751b560c0c68d55018186341aa7fd0a70f1553f614094e304fd53ee42583e2a9b30bfc09c8104a4a716ec2de8b9b972e2e6c3048b989b0753649298d82a9f30c0c9cb54f7827e04dc69154f58cca16f42e094c4a9e747643e88106a9e3035404980bca9df35240b58ce4a9db36ac0c18ce2a9d701140208280a9bf199437885bb0b821ba413f827b23aa537aa74d1d90e7e208c1a354e78122028aa72cdbf02da352aa71c5bb0b824eaaa70c0d3018a341a2adc55b07b1537e18b8206a95f52bc5d154dda9ba347417e8d16a9bb0bfc1808d76a9b7111405754d9846208ac6b94d79807e00f46bc47f783be1fdaa6bd4d702fe05b468954d79a3a05a46a454d58192034467454d3a9522b2aa68d23f0f5e1efc9e1d11b2785533e55686031555530ea618ce502fa3472a61c17f29855336010806f015d532e1879472a9931ba43be54c79bca16346f754c5a2660872a61c18319a94de69bc86b49b0f361c6d382271b31361e11a822b1b0d52562099494a98337b46b48d6d0b02359a6f6cded1bbe160c6f14ded8b1a16146f654bf9a46163469054bd9ace05a46a654bb8d8e49e2a5ccd1f09b23442a5bd4891c0152d63588da4a967060469e4afb8cd62beaa44c5bb0b7a5224a4e94b18c12184c56854af8c022ea2a56cb990c062e82a55c5f700e2475227ac14309e951ce2dd85c128e552a62dd85bd158e180c5624c8da95232343098c96a953180c3048c8ea94f00a40574d638b8a358aa52c051009a34daa51c0cf058d528637684fd08b213eaa4fce011be21cfc6dd549d8b7616f4a4dcadb0c062b4aa4cd4990b1a162c6f554999bc216246ef54978b761704122820698ff01dc04080e101ce31faa4ac5bd0b7e13941fb48e391c6239404554939be237a42c68d70a92310f4a47c41707b1523616d824b0d95522e1928d2ea3ab010c8ea54898b7616f4a43cad515c6180456e5485882e038422084aaa907234c8658360a90316ec2de807500e6190aa3fd47f19da05f4692547f8302061466a547da8fa35ac676817d02d6349498c8d50a8fb51f466d816f0302336498c8cd4a8fb06140bc818b1a8a4c6468a5477958e180456453bf9bea05bc9df53e981c24fa2408c811058551d618e82b4a42b1bb4374841f24294aee37686e9257551ce1218206a84704dc11593fca82337646f684d91a7d4efe6a98df5030206146948cf123ab03dc4b9c09522f1259e2dd85bd010e021432148df8d1e1c648c1485d8e26508a3dac41523a9016e026805b1d2118863da850c80bf196c32f82b880bb213c439405b9a1e01440278ed11d6a237c2f885f312ce016c3ac875b09da504202dcd0f009e3ad40288ed111be17cc4b3940f00b64efc76b405b92e6170c02d804f1d6a1ee475f8d0f00a23b4446f85f312ce503c2f88edd0bbe017c02e873f0c422174439947728ea049a4b9c05b009e3ad43dc8ebf1a1e014476888df0be6259ca0785f11dba0c74758947d1dae1cfc4b994730602044473f547d809e3ad468780511da2237c2f98967281e4efa4b3c0511da2013c75a88df0be23b742f9805b1a1e1bac38387110f720c7475f8eb128fa3b5c25b84bb1d9e259c73f51178d06434a46fc04f1d6a01447688d0f11be087401781eb290251fc88b8126a9030144768804f1d6a237c10e802f277e3b5c8818eb100b61c1c38887b91d7e51f476e84150c8951f638887072906) (q (ReplayFast.packedGroup 6 0x418c39f903ead271cd437956918aea14eab47c04500860c6a234c57708d15a360ac8caaad170fd439b86a328815a2634b92d4ad0f188c9bb568584224662327c7670c9d5a0e34b9182ad03429c46f46e58d1e19b496a46558d3e447a327c64f0dca22ac85488d5283d193e32a864eacff572c457567d9d8e069c7ea51b98d3e46e2af5c69f2bd559ee35491b8ac9b569cb2656798d52447ab3bced7033e3e1a8e0c575238159d68308ec72ce706e47ba56718cf6124c22a566f8c06326ab36cec91eee067c7eb566b8926114ab34c047008a109ab33c0d70ee5599603780349187128433d88c2a6cf16dc9b356638f9e216ab30c40b247d597e3558472acbb1cbc245565b8dd61bbc3af565980ae01642f356338d1a58ca389c71317b548869108486acaf078c10d56558d1a182438d85e4aca71cd427b46518902032435b8651086d59460778104ac9f182438d8742ac8f16dcb2345378ad214da931c0310066498ab26d3cd02cd592e38d85e2ac93021c04286489143228435956478e4e22aa9bcc66b0c264de4af35325a2a2218c14986b504124c92b22c609195d590e35087330a115906022804104f158fe1048508a6e300b40188166a6b7124422a4fd18e264d6a788c71f26e1393e7888f9f02e2393a78dcf1b1cb205f47e8563d9d4a3d1c0dc8fd2ac7706240c58fd09d0f58ec7b981a71d0d58ee0d1819f1d8958e676f8f05037239d2b1bd181276d58d610892bcac67182435a5631999658be65a8603198158b63098cc48897112c333562b90c61adaa1cc66b287158a6a9380ae926f24dc04a8280ac4f19ac30991e52c4b228435a56238cb6113ab10c3c3089d587e312961d8e5e1422b0dc409253b01b442a8486a5374a7494d8181030a3862b0cc5ff03de175ab0bc6011991585635582b4a57f198c33292beac2718246585611812a1152b07c27f2a7e0aca89ed13d113613fa95ec71b0d1a18242f292bd0e8507e630986f90cd61abc46f82bd11ae07e413d560d85be582e33e86ce90370944175821106560a4c8a8881a8f5b1b9c3d647cd84b61f32b04c3330e85581ea2a812902860c5ab02c69f059a19f4365827b0bfe07bcb01c6710dfa1722b00c68908ad1276251849cabff19ac309888d10c6479421686b2abfb432c1b255fb8d3a15a423955f98cfa57de12e827aabeb184caf9c7b311bd4a1610892852bb957c612586488d5f1a3c33588df0c261abaaf7c72d0f2d57b6301928aab8f230432995c6abd7096433e8666abd349f48b59372abcf1c0430995d2a35f19f48d753ab8d1250cc9d5827ea74f4e9c35a55e58056096c49b55e38c265782442c66b0c022214aee55e1872a574c9cc88dea5ab4b548c1522f894e48baaefc66d0dfe1c6446f861311ae2354469888d10c246fc2e4874305fa49f29b5d42922d24daaaeec6012515576e174837725d1574e19c871f0e85001e09b800690eb050443a53e781c24f9aa0bc63b282d25263828948a26308fc89853d18b7a4f42001c04d00053e762db8f9c96d719b45b555d18cda574a3eec0830fb954b61fd952c900308ac40054df8cba537a427c051109d53d632e94f4a80304e4a00543b8e4a50eaadcc7132ba1564e20695b8aafb1c64abe5537819254daa0dc5652b252bce2b28af2a7fb04c49fe533381ea4cca36dc7292835193e32786daa59f1c4496748b18d1e22c2ad9c40d2b6556ae09c95aaa42701549095561847e5582a7cc22529f125ce0208972a91b19f4a4653f7826e4fda9fcc24b27f1576609a9406a82708bca0953df84964f7a2eec55d0bb9575e2b19372a4a31c6c92855c1829257029d4c2452751173620f85ccaa73054ca9c55d5821a4e92a95c2432a551ff612287fca77b092c9de55238836548aaabc23f2aad4e5e112939698ff197463f51e58cd64792a7ec65d29f94ce633b93388dc3030437049978e42265a96fc70525bd183e388860e917b1c8445e48998ed22262445c0431115295e0548a5680b7012c02d460b8e66182a968c71325a11e860f187a0a8770e2ca1d915c96d72dac45855a385e2568aae9d2d51161574610292d1089250caae7c40d246d5736166935eab9742a44668774ab931cb48e455c7a1d60d7a8e8c39d23a157162ba9330ab87192c32693b2a403091c90055c189de049aaafc7110bb54ea620d955e8fbb1b9ca9784c509d60aea261c4c30de5017602e850c80074ea442780030fba048aadfc04d026a48faadec7050bad004600880b6ab771aac23855b9846e56de0a0923eab6b19f436655b382821cfc28955b1807e211491f800b80160f22ad7c0d9252156b63318476ab570c040855143a2860752ad4c0e1088a4eda404c65b101143c612490f0ab4f027433355a581ca12aaab3c0e12acd568e1778034a78b078c9e255a18cf6199aacfc53b2b3b058c01a5213828a484a906c2eb066248341af559b8e6a493a14fc29f2b3303643b95597a30e1ada9f5c4c7098a1c542fb42bb81064faa159c2bb0cc60acaacad061031a3ccaac9caf30fda236c87955878aca561aac8d1790e0e0efc37982f30069563e464888d0b9556360a28286ab1719aca1755898aea14caac3d37315e61fac46c55858dce1bbc18b5583805a00c40b38538ab0319ec12486c722ce113aabfc66d285155f637b945caaf7094445f55798d32122a9e5c12f2795) (ReplayFast.packedGroup 6 0x1a2490e89312d7a1574127864d04a247d4a7588d7111a316c16f827b04fe07bc10080ad18c6297c47285c91406180ca1b4c638d120b7c258827e98b71a245698a63059209ec0f785c9293a180c88f86a518c52bee9458aac95a31b3422785ff287d280e38a85c90b9617fc1e195b5099a127cb9744818a8e5c7c9b082df2e3e0dec1bc8a6f0d121bdc38f921d2d7a1574127825123ea09ec52988d711aa07bc32a888d10c216f424096bf14ed18763888bd507ae17fc96b84c48baf460c0ac96ba8a8f1c7c1c580170dee5b241de88df11aa218446b88630a7e14f4336868f2e3e0de41bd84812bfe1c7c37b971f06f60de400b838b2d9214fc46f88d510c20ef4240853d0d5a1cec485890f15561a24b5e824f04a2297c164827f04f602b410097190a021d0430494892ad62b42240ca7514de183c96d8bd4877b237c46a886115f6161ca224017a1860e2c38f82eb0ed2005c35688df11aa234c40a922b10c246fc59790ef0a8e0ce437d95e72ba60cb43a285ff0c3e187409a83bd2afe324c341871117aa175c8698c5b03de0f5418380ed29e648dc05f848109a612ac6f38f108a8f430c877854717262b340ad957b14062d1c37c96d31925280e86190ef0a8e2e4c50182eb0e3e0e2c00b88df11aa48ac59788d32196218446b888d2af60d945a3864d2da6324c35795f50c262bec8f294450b920cf419d80d3080a4e7444e4547a1de0bac38f838b002e237c46a922b165e235c431868f0dee574433696c906f614f42a38a73158a57fe43c8e0f849e5af2597c04f009a0cc243cc85d165e4aca2a3c6f72d92237c46a886111ae2234347871f0d5e57d457d91e5288a57fc069833d0676383c43c8546ae331c5426284c907a25cbab76d53f08e50ef646990cb2bb5005e00b971f06f60ef48778ac8ad331004918566f84f609fc0fd8035012a14e29d6c4c9099a14841ec43bd802e43bcb8f837906f61bdc38f873b14e60b7c33e83bd14ba1a7c12c96c104f609fc56281ef2cde235c44696030bfe534c36686552a4e4eb2b37c38b23ea28168cd85652dda2ada258c69f2492473420f80e10c8a16f4b8c43bd84a25b54abd88d302b246fc8ed8aa9229e14f4b5e4017a186005c8778ca081e316d4339973a802f1c7c1c590c321de19f4b4c88d5102a235c8f382df05d62b3400b8c9301e22d1c12c96c104f62e4c0f783390df60ddc18240f185d64ecc1bb8b9310ba17fc311928b1935005e38f838b218643bc33e969911ae223416f86f9002e476c2a781592d7a55ec127864d168e09ec32a81ef0b7a59bc2e440178ed20bac1c5867d2d3223542da88ab159a234c865922b11ae223416f8a051406316c3399701168e1a7c12c827f04f654fc0f782b70b96056c10483bd06ca0cc43d4825704aa03c42588016ad33466cb6a8c9b2d322d1aba2c15923b55a662de9698ae870944b5e574185be5cfe33e9266ae7b15a429d573b8ed21a5c1288876a8771becae9443b83f6579221ac68f07160bac337847f0d6617fc86983c3087610d432b943b02ee0d92b9cc8d321960e2caed4639840a18e4968568b84be4aca9cdd39b2d155cde1c588df11ae223446a871f05d61da42da86f90d5e57d457d91e51156034c19e833b09060ef48975735839611fc2a08592ae674794a2283c30a0213127ebcfd7031e061c71d4fd79fae060c72e54458df25112b98c41909995cbe087808aae5b0f0c266572b8df219cc2e45729869648bab93c67d275f0b7c13c8809275d5c9612c827aa75f09ec9d7960cae47158c8fa5721881a48fab8fc71f0dee5bc2b8ec47f15f55c6e3118ac6ae33549c5e5571782b214d28e9c69d23a55c5633e92488c575834365862b245d5bc6175838b2b8649f4b7896f2ae275c241db571184b20adab87c37716015c36a9f82b6ae171cdc3528508ae13020403f8356ae0f09ac1398666ae0b05dc721570395ca2d74b80c15b2af55bfe1d183b2adf70964b20867d0d3e4734924827b255e5beab7ec3a3075d5bee122922e8c530edc8a283b08917128436843ed8c521cdc34c83ed09155be616a83a2aaf71a5cabd56f79dfe061c78c544984ba5122b7ac73709f54e0619c9380ade7570c96a56f19182194c875915caddf056c966534f8b7a4d3ab76d6cd158d5bae2bb853aadd303f409556e78cfa1b2ab72c35f2dc745a43bc55d18d1e5742b1fc6a10e6658fab35c67b008e0104b3551ef8d5247bab70c66d0ee15b7e1239136adbb4c041d656db87de0f02b6cc2f502c60dbab6bc15103b55b561ca9682ada70b24b60560990c25822b68c68726c55af61c582eb0a6614e42ae81592d7a1e2aa46c24310125232b67c02f02cd5b362b9944b1955474e24991d2a4472264911928aad970acc11f8260ad931a3c5b556c78aee47cab62d3c50bb15b0e88182b4ad83096495956bf8c06580ab5ed0cd06c9512e39b83f528964f7427f56bb8ca60d928b2d16505315ae61089654ad6f18242f156b58e32473ab59c2df11295ac61c688aead5f16f431f8e00ad5b0254aa856ab8732460a8e6c2d523994ece1c7869704a24ecab54d5a702cd520e0ad83912906460a428c851090d5a9e0d38ec0ad4b0b7c1d956a38cc609fab50c67d04fd5a7e3499198ad3b09e43418206acff0de4b3f569b871a4daab4cc25922115a5e18e82b6ac0b0964b025695a0ba))))) (q (q (q (ReplayFast.packedGroup 6 0x48029cdc14b0bed0dd617a8374a6db1f440845363a43a16ec8db91390c1d4d861c2937e8caf098c88444378cae10da91dd60324761cf2991c69f04b20b34b86827e98c319ec63044d389a61d1a974c0ed29e54b6e16d948ca5af16ecb5752cf82fa58ea94fc4992bf5009e013936ca36f46dc96747138b761c4a930c7212d3d494602993f8a3f710849ef46798cf24d8a0f3c1e72a5547d637e946a8a331be428c51e580b256428b2c2c92e493f9e3118bd49c8304dca794e1f8c0632da707d6e312ed319e63391f29bf7387c7f38f05031639022a6c56b0a9932d61db86cf06925ca2633c69b21f60e7c16a9249239a1ccc23096ca98c70e7c16a83ae98c312843674c5b8cf61b24ac086ce974b15ac8674b9d82423dea5abc73320392d3e34d960c967f09041db4b398ad647ca328c0cf0ca12cd6304860317310d961c4836496030bac1c4819706c919fe33f966894070b7c4ebd2d1040a4acc40488a704be559cb06497785d60e2497448338d1a1aca3f0c38716051ede3098ad88e9308448b295ec8baf1cf443d95ec8adf0bac93045478ade4cc2258c25106bd120691d8770886b0814968868312620f3c4c983132b4612fc12f89370a710f161df83d883231f3c9e5415d8d3a11c2079c47f0cde1ada078c68f0d65005e0c88481002e430c1c5871f01e2237c8c191f52daa1a2c94f855f16ba16f459f867d273503c617580f30df21c7c078868911a6432c46b888d03221204861838b23b6153c0ac96bd2af60d84127864d14ce25544ab837703f22c045ae82df04fe09ec05681ef0402172450186030d322d5a079c0f1032210d424090c3169e5d14abd40f189620b7c33e82eb0e3e0e2c46a922b165e234c865886111ae22340c884350902005c86187690a8e16d437c88ab0bae574c3a18741067a0cec285850501e21f8437c972b0ce607bc01e85c704f609e41e2824f04be0d94057815d017e4c8a078c2eb14ce2acc9d9957b01e20e0c07984230f6e20ca2ebd0c3090206442eb87490fc35c0459a47498bae005c2ff82eb096219f416f88d321960e2c2a0869d2b6a126c3a4855d0a7605649db8365049e09fa3a4c5ff2b6a11e446c888323f5175e38f90c3002e120421a819111b2220c2a386030bfe12c416f88d714ce2b7c559957b01e21a640ac85d72b6a14ec29e84790aba15cc2c78505158112c63a490c305d61c7c1c588d524562cbc0c8848109625c0a3a4d0c3032210d4240854795ae5c045a744b18902005c861838b2e3a275cb9b4191802e5c8c1648259086a1204861838b0e760bac1ac88d3219612c42a381910d12476c2a7827f02b2025462d836108721d2431f909f031a059c07b8f348e9358bc0fc9644887316f4352911e8323151c38a84b105d61c7c1c588d524562cbc46c888311a61f84865886111ae218c42b888d086a120400b90c30e9210e4334867d12ee06443478b38832315041648cb50df25cac3a181ef066609e418981cb02b60284081819088730b2412c827f04f602840f7843918c21be42e4815b1bf510e62a085630396056c0c8859106ca040c280864d0cae10e426547498e9219f486180170bfe10d42408ba50c2618246579377173a31f25d2c7852186005c2bd85ff086a120465a8603283a4ddc6428b9d8396056cac347498bfe0b2412c84350902005c861838b04fe09ec5ce874892ef31844eb973718cd1d2612c878512ee07e43048749195d2e76a9f869f0d9a0adc0709103015e16f4a9349778af632d4301941d0e9316f4884454785d61c7c1c588d524562cbc46b888d0e920b2412c84350902005c8618547173a25dc2128689243a153c37c973704f65af45d5831d0c9a1a7c15b846115a112c6175871f071623549158b2f11ae22343a482c904b210d4240801721861cec53e892315ae12c45d297371566316c5724ba5ae3a5cac57281ef0cfa09ea258cad70e76184c2588ae48e93005cb9186fb067210d4240801721860e2c38f82eb11aa48ac430832b2ba61d1410485ff0a0a5ce45608ad72e16494456f44358d062bec6318ba511a6432c46a886111ae218c42b8481002e430c38f87112cd22c0442e820525a224c42ff83cf086a0944abd96bd02b212fc6558fd106260ccc1a587491c1e14144f744358d06299c59a8541086a4ebc5ae4e0fa5a2217420d95a3161e5a2a580cb012e0229f2631c481002e430c1c5871f11be460c8fa96d516ba4a7c2af862326ee2cfa5d2c6fb0672120400b90c30e3e235443087450a0a5ce45608a672d1a55ea57dc2590d0616ec88445d78cae5af22a3c2c904b2120400b90c307162e745c2971d175619f413d81ef0ac647d488488d70b7a22345d286032e551206b8f837906f61bdc00b838b0e3e0bac2a384810a7a318c70785d723ca192c33a8f1123062174b6988d70bfe188c52c91e715f5479629e856326a53c4633a86711555175e2eb8a6e9c1f2abc2ebc6750bad318e2a784808baf4d4c3b8855d118214ec85390eb0bad120637b801707161c7c17584810cea14fc8ad93531182157485390eb2306194cb8b836498b70b7c344825904f6080463144818902151cb8f837b0e3e316c55782df1e22383c9594f11ae3e0dec62d8547155e120438f873b09625d0c52c44b18cfa0b7c12c827b04fe08042584c5b8902151cb8f837b0dee005c3c2871f0e76) (q (ReplayFast.packedGroup 6 0x5724b928c9f194e19cc61286dd0ca61a4c3258c9917ca0bac392915d0c9e42a437e88cd11b63244864968718e51b7665393b11182429c36e9182a76319cc61294292e451e263c497290db24ec2b94d1830daa1e22b92cca717ca1a3c3368673184a0e2c392918311a646fcabf972397222b2c3398c2506f64952b44c38b116159ee336927ca83f1c94a0f5255a4fe1ddc648854512623162639c56518e50a4e1c3856f0422495414955d18cda4daa500c25914014eae1258356a3bf1c549e28219047a0c52652c573243920c67ba819f1d8d19ce3398c91106243dc65251d18d364742418c83117222b2c1be8be50dfe477c64f967b2ba24eaab3dc3972757404465351df8ce6477c64853918a8a19d45fa4a018d5247c24ffc689225519ce3398807a1863292339cbe52022329c1cb883117221c0450089ff0ce6058c0b2917915960df4ae893908ce72f948088ca7072e1c944038c590ce620c45c887010a7614e42ae853d26a540461ce917b0dde11a2403c83117221c0412e8acb28ca3294338837d100e329c5f2872520220db492083852d122d12808c8310b86097450089ff05e60bd49d580ab004e00d2403cacb10622e44a328ca506fa2f9434485c3073a45ec37786f128c64604b3d8c9f0d422d144038c990c7e18041089010ade70e5c96a5391a35e327a418d6d1097a20c46528c9f0cda4e4462c8689070a4e5412e8a0113fe05940b1917923024cfc1ce868b168a2f9465388b111ae479c4318879192257748958c98a7232b2cb688ca50a8a20c464f866f097a0e1412e8ca5267e0e745a28be5194e1a5cb6491a30dfa235c648886310f125be04a803490631a74500867d13fe25ba413c67127211b763928be48daf1b8c36e838f10624192325c6e30dae194c325882706bd571eae196f32b8e49f2b8fc715008a010c18c52b78e2a4ada284c5e7186e1422b8ec71505da5a3c4b744b1a2d212c2b86c39d0af144ce899821ea20f0974883570b9d7e3db40cf8fcc801308b4161880d0ff248fc00481f2ae0714f4433496f92de4e52b77c37b2ddd44d638e9134ab9b19f4ae641cd839a073c3d841e1845a07840f9544d8e3651324b7c96f097945868a89160a5bb072c96e4b07872e2c1ab80d0a723455aae34b96aaade31a742364bff987a005c5ff56e3802e2f42b6ac3ef08d953fea7f8886ad9703dc0b351d7827a07548eb83428c571a6433e96410c555afe00b8a90ad7b4cfc05456bb8e325ad49cc9444ad5f158c9b4569f8e462afab45d16b23550d8e1c68362aca7152c2275645871e46aab1dc37b159558be29d85990a715886589838b164957fe06f93b6a74746ac3c58653274532d633e82df196957ee32286d0abcf19f440486ceaba714f4b1046df86f6056c96a86df259957261c58be4ab230dec57155818d1e46aaab5d0fb16b520a60908828aa57180441954fb87e25102a4ec7252de14bb634f95a098730e7c9274c37882a091432446c38d86199a61ad1e70bc530ce3548796985723145694c218e3619b4304945890f719b4b2a887b0ee130662b490ce8f671c643d996b4981f18243008cb8977b148c5ddc7070eb92c26382869b0e5a2c225bbd6b508fe439a54ec6a708d926c604c918e8b2f1a3c2b287230f0d10d623683e988260fda0dfd0ef18422a740e5949d186e150c4d88c331776303c23f84351182232c3f288830b26165c2ae85610ac6140429d8c191872594c0ac87350af21a9c1f484fb070a044c07d81bf01624bb423944359776303c8778c21293a30dc4d88c330cda2a742a18bf5086a2dda5ddd0ef1842527461b89b118662a742a181cb0a9e4874a7d855d11a623648df88830e7a16446158b218a02183a4d8d49d186e26c42a78c0f0cea43bc6108a9d0a86072c34e8b21183215cc6558bbd1872158ca9585910b26140423c84730132059c07d84fb0e2e1cc461a8bbb0dee46ce1cb9352977b2c84ae28c1896431a744d8854f181e43bc6108a9d293a30dc2a181cb0ac22c8461c85772b9230d4987850517792c868778c210ac243bc610949d186e2a740e585431362153c607952b0b2611e4b0649b1a1de308454e949d186e150c0e589b1181e48748ed867b0aba428cb38857709261a7460c88d1012a30e4391847102ce2c84a0680f70b221ba48d949b19362219c61c49b1a1de308454e949d186e150c0e58563136230d4383952b0b22164c280847909921314851869d0a7242f423880f72a9302640b3552ba1de3084a4e8c370ac62a742a1887f237e453c36a8b20936343bc610949d186e158c54e85430dee1c6496989b0a93b517ca4e54fba1de30848518533183215dca1f8c38a93b30cc2a890ef18422a740e59465181e150423f8fe9211e4554ad2515f88be199a4dac2df2d4126c637b871921de30842b189b5136219d49879353118e47b443090a3183214142c8858f0e821d140e681cf034211ec11b84e109be1e8c25694fa961319dc3189545255a2c24364915f0eb526de9c493ca936704847c44435953a26cc4db8545229e1cf437b8c2b186a0d3421a548d883e5522a35cedb033e3e2aa1fc55f0e46473a590c87d25a6429c37b86fd0f0e30d4615868b0d2e551416a8b20a86f151484e53f9882e50529efc51709f51fde11287f6a75f04a40928731281d1c0e381877aa73b1064023805301b2) (ReplayFast.packedGroup 6 0x5d443ab85bd0b82092c10e85bb2eae0d341aa97592ea6107c93c975b18fe5d7c6e64c7f92b231fabafc5bb0b7a107c93c86c72ebb0a2c6d4575b8b7a1704125821d1b355d6637885bd193a2d245f482111b1a0e1c8bd8c28aeaf5d44332865d069a0e94a4b827aaeab092c37685bb0b7a1ba493c92192e5d5d4eba8834d292e1d5c332865d29260eac13d4c7f92b631fc4cd57518b7a16ec31f824b25f65d3e330960cae9b1084ba3526fa4de5d2e0be816b1a255d2612592faae8f092436e5743a8e609eab9cc6650cba0b7c13d57298b7616f41259728ae6f519c1ec572f8cc21974367572988361912b32c5c10b7e01dcb325725851a0712b91cd2d19f2067c6a2570d847e086a937d26f1a295bce21086dcadb308ec129568787fa53cab3cc08301021b72b2cc6ed0dd21d72b23c44107b158ee2de85bf09da0fda6c7cd730b8a363a8a4c73f2291587e28084caac2f15541ec4d639ac6355ab09d61719791de62dd85bd0ef157962109342ab931a443468b588ef32e7c3008ba6890312042e345119b82370c3b2857b0b66357c29e80d1027e1de428888c709a2591aadec2e906f20c12a5ad4b51be956e611f8252ab2316ec2de956d81060204321556b8b7a55ac3098601198d55ae2dd85bd2c2632eaa9ec6b11b51541600693f6a947180c96b545b8b7a16ec31f86ed0dd20edca25c75d08423d92a1bc0fb2a094cde37685bb0b7a1ba431f823f0eba10843215313a2c6179297dc41f0db949865758ad90c062b828c6c4fb09fa15741ed918ca4071074901518d9706463493052d99fd2425c2c6908ea4f7196c23951e18d061894ade51bd8b161624846516d8a2e1d628aec6750dee1824a27914ea27b18ec31e808aa1771bdc61050198d3a016402991e0999b39947da81711e55332e38d9018996718040df4c978d421cccb2c4c65a5b23fb25edc413083a11b257cc37d2cf5175e022953c832731940c985d722da333a2ebd0ef0aba19042b18ca083fb1a0c0fe95e4832732cc63285d721de064a3f1c05500b213fa0c9c1930aba158c90e8cab1592428c29e89fd02ca27ec0b191790fc62e3c1be8c570cea2be4a258c9695f32e3c37f82030d261c84b7947e38e2a0bb45ed934f0e62080ca0e8775072e1bdc8ce921d2695175e6328cb3032643bc2b2856318e1064e0c98ccb190d064e51f8a430aba32ac851816302ca14f457382032d9a330c0c9837d199a2eb493d83690736320c5af87310eea175c65b86832b722be20c9d0ef1956058c0b2855d02b2428c29e96cd19862b9c65181cb0406064c5d6933f16be08448098fd52602087a0c9d21d18d22b9c51f8ca30396080c17c939111961f8c0c9810321764bec3ba50bb8e62145ca8691e509ed3c86377913c999b0df425e8bac999715848778ca29967319461f90ef0ac6308a653d61f0d0618949e295bc98cb31948778c230ac23e8460d4c65873a3192641d17926f531962ae945098770e449b790cd20c92ff6057867d2a4d2ea602c956c96b7035c571d7090759223e1cb839916251dd65718ca7039632cc632921d0aee333485d8c830eea30ec5718f21111e32cc6328bfd16b64cfc1318ba922ba332c1be9312a2bb45cc375836c9e4332cc6328ca70a8651946654bfd999a3c840ac8bfc990733343ba8c3b1e4205641cd8b5b17fb2ff434b941b0ae6320a790ccb323b63192659c4250eea30ec653888f196612f45fe8ae30a8245eca1896d90dd6072c790915d0bba3f64829955128b6397c0c48f22a2bb1dd461d8ae3097a2ea4828837d217e332a790c775187645ec3778397072655ac6664e5da0a239740c48f209967430c5fe8385111e1dd461d825d084a329c66586750a7e0e74666933726a61bf437f8cb317521a0c9ca8205126d223e3ba8c3b194e158c2b08ccd2e1a320a3bac88f0aa21dd265fc23329451dd68518774911f32fc6668ca71996231457147758eea430c6654775911e234c8df9591194e1dd493f853f196646dc632488f997e33346538c830abe4574447482985d620a265fccbf16b615dc8de8cbf073e2d6a65fcfa1286e20ac9158c83203a1ccc5fe8cbf0422327aa1bcbfd113250660ac96eaa763051c9c15313999a223c8b58774994f329c3395255a452144a008c06d247e210c3e4801107c548362fe8f78a33350648cc42938d2a0a4a8cdc6970f1145761c58bfc994f15246534fe782b63f9a653c5690c82332c45e8ccd194e2b8c90e943718c942ee1cb8bfc9fcf0dec85d4ca78aca428c64148bd8ad6471a3bac777117a1dd264fc389262532660be8e5684d302f4948826898b306647654c258d4e11da45ec6ff17521bf4659867512623192447c88f17f9201e8cd918d117919ce339880697cb15dc3204b9188220fda5a2c7230aca1e3a565c121241919ce5658673184a0dec64c8b4518b215143bb88c121d62f925a2c64b17222d14b3c839f0dda11a25c8cc99159619cc612837b02b65a6c1b18b912152233492a4c998cea19b462c96b3193d3246390878e98e723043bb4be592ee2f9246dc5cb107a231c93f436384a20d8a36ec5bd0b761912325c64b0cea31643388c9112622e442dd9725193e1b7432a8b448dbb19cc612837905d2192c3388c910cea3164b928c9f194e4ecc3908fe71931192e3398c252c76192a327d7011181192e6538673184a))) (q (ReplayFast.packedGroup 6 0x16ec2de8779056a0b545fa863e99670ca469949a7999218141c285bd0b82269c1108dcd162d269e0f88605070a1bb433086650cba1ba415a87790eb61b2c65946058c0a340c6cf86ed0dd207c43ad875d0842269c2dd86650cba16f41db81531b5635243214dab8cc2197436780e5282d367e68186050cc2199432e8cb30d961b3c97d8d49848a09ea681c605199307c466482df17e9332616f8cb38b7a2fec2dd8bf3294630125fac6ed0b7616f4374944b0eb52e7e2de85c1047608725a8ccb31ab928d669781ab19f525fe02185c10b7e026407b803492f707c4376865d0dd217fc924875b1c3d1de62de85c1047e0872302cbf5146a2d446de81f10de21ba43bc8d350c0a4ccc18b460599921de469a8b03173e367c30280cf1abe05149c9812501f632aa302c1f11b56332458187791a6a2e7c6cf82330c0a2034161460583e236ac5818b9f1b3e08cc9998d1d027225fc4bd85bb10421f3c302923f068e371c1fc873b0dba042404280eb02492e7e2dd8b9f03e20ea416a945b29222eb2302c97b173e181491f4779999207c46d586f10b7616f42e086e9009a0c940998d8b043a088415891012206088c11f8d031b3e0c546e380c512f62e7c3bc860517bd33260f885bd0b820be46648d8b043a08841589103010a340c6ba92591a6a06ac2fb8d48999307c46d582f90b7617041928d35199204940428143040e5372664c2f903e236ac2dd85bd0b8216fc07a80fb29ba525c1038dc7011217846df8cab07ed2d465a88bf50de25324664924124b731145d98b7d06f629fa622d25b06fa0ddc622525b95da0de45524cc996ca2c0c1be8a6896a32fd40f886f10dd20c546648b5096b334c46a085e11a6d2d462de86e903e21bc418a910303de0c5cb8f86610cca19742e085bf299208045a8827f29be0dcc5ac82b70126043401a4b5996ca2ca41bd8a6896a353242dd85bd057a0b2416f8b5116ca2d7ca5386712b922d62664c5bd22061984332805312b6330e16482b69967522c6ac4b59ac4a580a51ac5bd299233245fa8b59196616f40f88dab0de228d451b86610cca16ec32e85c10b7e1ba4164827b04fe440c6c582b7064a024c69a8035266603ec18b8207010a32ac0944cb38b7a1bc49208cc3037d2fd62de85c1050a08846cd8cb317ea08442de828518fe07c433286f10cba1ba43be83b706e6332435f8ae124b6367c1468d02a4b707c437885bd0dd20df45d383150402537a659cbf5050a07c437686650de216f43748cb318fe084492d83a906e62b84a76956b29761d6c16f945aa9db36ac6ae817f29da475468d556b8b7a2b84378866506e607c4374832506722e9c973933323aa34d4697818319ad32ce2de85c118612fd665985bd0b820a141108bf51b35496e378917a996719742de86e9196608443be8dc9199216f4661c37b15c132ce2de85c1050a30c61108d9a97eb06fc1088b2883e307c470081f10cc2199432e8c3119662fd419986650de216f415e83a506da0b7c6618c01187e34fe3948695070e206a659cbf51a7e05540f886610de219743748cb3048e496c1a6968f1c3e1b2492482e3083a256c045525b848e34fc0aa835724b60b245af525b8cba34fc0f886610d924924171925b083a256c87a4cb38cba07c43308665186316ec2e086cb1c3e0d4c1a6820704f52fd6ab5834d0ef217042dd8353040e1ba432e877d17ea199437885bd041a0e941b68dc906f232cc6184dcd9b365d746e654a78b7616f45ac8b5f0c022d4269fc1f10dda1ba43ac94a71a7d52ee6638c0504222d8aa53c1f10cba198416f86ca9a7f387c7004d279ada349c67793fd1a7d52463008dc6a903373c6e94d8d9b1a359270fd56b0b7616f43ba8e1f19854e869d0840d0816377a9d0d3a11bdd4c3620083ff1bdd47c62dd85bf2921373e6f285e11b2536366ac85e11add32c66588e009af319c437e958f0e7935ce2de85c128f532f62de85bf0ae60fda65bcdcf0b8a35ea658cd9b0bc2377263fc9a7146e08444ad4bf58b7616f4b0949679c0237442e28d848fc3491c2aa94a683e307c4ba8834d292e0836332865d04f507c68f894812b22092c4b391672ea20d34a4b8d790b7616f493c92bb083e0fe463f857b0eae1cec2e0821d0bfe1994378865d0dd20e941d5836d0efa32dc1068d951b2636446b98d8d1ab2362c028813f01a20b24193851103e22d941c38c448a231f845be41f186f20df461881f124610c9e6038b7106f22f0a106c6e90cba1df4378866506da16ec2de804f041a2fcc5fd8c0716e22f0c33586fd05d20de46bb8dbf044a1442106c6e90cba1df42dd85bd17ea32c465e8b9f041a19b437f832697eb1ba432e877d17ea1c0437e8bb297eb19ac374865d0efa2fd4106832697eb1bc4332836d0b7a33245d381bf06f236f4164838716b10c9e02785b30a7a1ba432e877d0af61a341088729261a0c9c2f18dd31baa35ec6b28891027e03448df923117ea1fda986c2c916c90c9e10886f10cca0db419382c916520de45814327809e36f41938510996f1ba432e877d0b7616f46618a41196e30045d6930d199e30fc38083790ce2362c6df820d0a2147c6ba8865d23e252ecbac835505c6505abacc6612eaf014cba9c05908e147c663f865d24cd31febab866118fe19942de85c1049608748f854bb8b7616f420f94ba98ff) (q (ReplayFast.packedGroup 6 0x144cbb894ef293207242d994a8aee325fcbb98dd719ce5dc46825773899e13649c18cd71a7a33dcbb8c1852a015dbe6e885bb0b7e1974bb5845507b2103c20d83f92e6e02dca4c8ddf19d237946e9813f0072032402897712ede1882bb8c237046236c4a658d7caedf133c26c94791a715dae374976b09915db6bb68d5102d23492bb6c16f0302344a6f0cde103023482bb5cdd11a6e198429c897f2ea64752a25c055289548162048487240a14324cec5bb0b7a1b74321873b0d5a2672bb0d1d50a7156de6698cd712fe56dabafc0cf01923382986d30d1baa10346ed5617827e04c469d55b7832e3362a84c4d90c413646028804f1b2154062189572a9eb04fc09e8db2a99f00f401c8cdca95f0344a805411807600f468b4dad9bde54246ed4cb39b1232cc6d653ad950a005c54b52538b7a494ca5789a70c262e82362c4492a7d02de05b86c51ae1486612591368d8b3744a08976d24325d7c36252199ba25044bb686c50cc237442cc85bb0b7e15541ec840f08d9316e2dd85bf0836585a362c5bb0b7e316c8aa95b70d8a0f6262dd7611a1e16a4a67866100a6035c9d6953f2432024c62d80bd05924ac433086652c8e54f43ba949f074e53d415a553daa7a38029d6c65d0dd216ec2df84552ed64eb2bb6cdd128225d8437491f1099234dc687976b92fe37dc67981791aa91b1632e80e50d8950466e894112ec35d84bb3c5a72ad55d8625984b92e6e198432e85bd08aa5c7c2ce8515217a11b2b8fc0dd29d950466e897610b7e16ec374941123e2106c1ec80e50dda16f4b8f875d092618fab8fc5bb0b7e106c1ec824b2e520d34b8f54118b7616fc20d83d9008e1bb42de86e928221d7493c90192ea95d86bb39760a95f16f4a579252991b32343395769881e585abb3cd0f08c2374420b85bb0b7e48741ec57618cc21974bb057638d9252daba8d75129115d7e2dd85bf22aa153c1ec55b9844e0a34405517191ee248400b88f0892b35d447541918b3e516a05bc4951ba202dc8b88d652b7216ec2df840f07b216f485e8059016219843748473292a13c4697819128ce4754baf8d448323109432e8cdb08aa55cc25f87bf03223452adccd65081e1ba48f884591ada06e4697963b266613228b8cdd10b7619742df9171082e47c40728d372b720f628b8c0b11ba2011c33085bb0b7a5d8c20d917100b242f4239856d26021914baa92a0aec702c4330976308e15d963e080a2aec7198432e8473292a5d8636492b1296d02de24a8dd12ec202dc6f485bb0b7e105c1ec8d3701ca47c432e95b9a6b656da974c12f25d156dea6781daab2718fc93c875c9ecb198423847c78b7616f47b247bb87fe56da05bc5bb0b7a16fc6b3841723e234dc1ec8cdb084a00e404780c1014a1efc3dd87c7016e0a14ac995b91ab20a346ad8f658d8e3d92ac9c7cf107e012c6b784012b2635a425c8d15279634bcbb18d5d027208dc91f57639ae635bc20083db1b1a0f9c2679454ab27100402586e90a02564c2648d5d2996355c11895bf266634babb0c3db0162198423c8470ae6f16ec2df86e907b2106426444f78d5a190a24acdd1092a13dc6a297370a715d7e05886610b7a42f423984f10ef15cde25f8d1502e6357a27bc4951ba25cdc29c84bf09ed5d763308796aeb3527c3ba92b99c0254f46f444f79ba202c402386ed0de216ec2df86e909ee4ae403a975889ef02c429c93932eb612cc37685bb0b7e13dc2cc91552eb15d6e8f880470cc21bc42de8059217a027c23984bf09e20402bacd1db07b15d46330865d0d91533e02385bb0b7e021c042807100fe054ca6783d8ae6f125429d8dd10b7616fc29c8599089245541ec54cfae325c7a90cc0dd008e1bb433085bb0cba16f420d94cf2432052c0ed913b24f22ef431f571f8dd20f44264814b00360442b23cd371bd158963ae94118cc216ec32e85bd0c7e5d1c3674d378b7616fc20b9646892b125429980b11ba219848f8847289031bf4338848089ab5044b1284d509ae34dab12cdd509b634eab09c145270553762dd85bf012a112497a955292df015407d896e892b12546e885bb0b7e1ba4a6e841723e20f6426484412b1e572668a8d6b0316336aac7c59b2ad70394a76c15303b5537624a8dd11ae216ec2df86e929ba0f64a768531099153b632e84b30b3a054c22a94df81ba076a90cc0e30dda1ba41249747243201c40ed83ab177953763748083010e1064a8a84c8a99f16ec2df86e908365cda24ac0b11ba2011c33085bb0cba16fc07b84bf092a533c8bc961107b2103c23854cf81621984ba951718cc245c224ac5bb0b7e105c1ec8441097e124424a94a719b635aca5dc18f1abd529e0a581daa9471bb402a805909f94d1e0299346a923053ca45c41d0a5d516e0a59158991b16ec2de8c8ca89703d48bc4e1f8cba387aa0bc5bb0b7a533a99bc58b030a2aa2880c34d0bed387e374877a92ff014c4bf4dcd8b7a16fc5c84dbd81ae076a4b7c5c10b7e01044b7425384760a8c1294dbb8122032c0514dab8fde446cad54d9f846a0c426a4c2a72521340e125875725f53326027822b0f5d30c637886e9062e538a51ac6ed0dd24cdc3ad49a78c0618043ba4779946a065c0cc8cf68c0b1bf444241f183e236ec4d38605064216f42e08779186125ee35a91872cf51de6302838503e225ec70086610cca) (ReplayFast.packedGroup 6 0x5d42093c2311ba247c49d084a30d8a16fc2dd8005084a12fc50a83d9010e020c43980b7027e5374a9f80af005228b401d8a190c42352c26784d9024e34b2516cd13033233d250acdd123e202dca57953f29a900161188dd123e24e8425186070d8a00124f9c16b2a99271e01d803d0072533c66a48739ae63642002c0b7027e37448f885bb10e62854514848710b648a42898ddd107e0c4400283e30c0627cc2aa89c69453133c05b813f1ba247c46e9805109b234e40a393831a9a286425f8d20943305a450c4a159ba247c405b89a7817e52bca6a80932aa521ce09f850d10da212c43980d1019e52bc6e98da107ce094c6e748738a1a21cc902884f1ba51b166e8823123e202dc2dd85bd0b7e103c85e83d9099e12fc21284490aaa269ca6a86c4934f08c46e885bb0b7e103c1ec8449097e47c405b8ded0b1a52fc50a8ce88d8b04fc286920510be33a4690803902fa241c0364607816e04fc6e8823123e216ec2de85bf1bca531c0688607081e42f41ec84cf084a4812303c0b7027e374411891f1298e181c6788de501a24e846ed805100721ebc88d84a3097e188469484cf1b5a4fdc0a380eb024d181e6ed8051016e374411891f11bca0344a63813f274212fc694803b0d89128e6e8823123e24e8405b85bb0b7e53d45148607094637bc6f28cf1298e034425f84491a520f6401d840f1bb60144362c6210f5e36b488d896f27ea354a251cdd1046228a430380b729ea47c49d085bb0b7e12fc2518db31b62338c68d858d01a2112401d83d9081e36bc02886210f5e136488d8d3327ea25bc6a344a39ba208c48f884bf094628a430386ed0dd21d7c05b94f527421b141188dd1097e47c405b89a71bbe348c67580d129ba297c3d7950322364fd24d3c2311ba212fc8f880b703921cfc4d3858d297e33a422494dd2a7e52f4a8194af143303bca7949a78462374425f91f1016e297c33980d1295e1554a9f8ce889471bb4374875f0cc216ec32e85bd007650446918c310e7e1b3425146c59ba208c451486070dda1ba43af91f10cc216ec32e85bd00961b1439f8a19145a1b244d346c599d61b146844a5f846202dc6e887af00da446c42f95b31a4633ac9fa94dd1a9d28a6332865d0b7a17045148237045653146c44a29844616f42e08db9045208746cc46078c0e02dc0648dd1046247c49d08a2914be12fc0038d2894bf02dc6e8817d097e34a2514c231016e374452f8a2902fa12fc68d4a299ba208c48f88a5f0c0e02dc06480390dda1ba43af94f5274228a4ab48dae94bf181c05b86ed0dd21d7ca7a8dd1046247c49d08a5f14c212fc6914a61816e032401c8dd10b7616fc39f86732ed212fc90580511a3d297e30380b7019200e437686e90ebe53d46e8823123e24e840be8a2914be1cfc48f923094bf297c6ea4a298b7616fc20783d90aaa534a303c0b729ea374411891f1274216f46f694c70c0e52fc5148db3046e297c6ea90bd09e24ff469d4a5f846e02dc0be80c90072014418887af0f7e446c9e093f6945302dc6e8823123e2531c30394bf1bda53d49d0858d1b6208dc48bc531122d285605b8dd10b7a42f427893fd1a71245e05b817d1ba208c48f88ded01920284a8189171ba6119cbad491781de0144a7946079ba212fc118c231016e181c0c294ee8c0f5dac67944a39452269c50a42318462374420b84a30b761bb42de86e92b26374420b85bb0b7e124c1ec44a3a93216ec2df8dd10462105c1ec976b016e16f42e086070102039c06d84a3043a298452f4607816e526409f85bb0b7e3744118841707b21094374976b0dda16f42e086072ebe2d6410e8d7304461d7c48b9259294242f498694a5190149663748b590b7a170410e808524b213225acc60729321ba46e88231082e13242dd85bf07b25dac05b86ed14c2338452f891700a602c43af95b7226e0d3c27a4a619b0e02dcbb5975f293204fc2dd85bf1ba208c420b83d9084a1ba426485bd26b5181ea4c976b0b7616f45cf8a6100aa0164a518913121e24045ac8dad09b2181ca548ce694c32e7ca4c86e91ba208c420b84c90b7616fc1ec976b016e011c3768a612952245cb6f875ea9532e7c05b9499027e16ec2df8dd10462105c1ec84250dd213242de80c926b74ccca5090bd261a364464044a38b7616f407384a50946369c6d2858928ed29862dd85c10446360cb8c8206922f33c4676858929121284a6949118b7619742de849326b651da486c5bb0b7e105c1ec85bd009624344888d0d0c02124c48b4a5f8cca198415e82b70b7616f46788ced19a6337c2c4828d14be298452e86010942298aa4cc6e9099202dca548d09033e5262a54c6e9099202dc4bf94a91a9d54ee1259166a953065ca4cd3331a7508c6bb580b70392197422a976f046237ac67584310b664cda118c0b72ede37442dd85bf0cba5dac22a83d907f2526409f82310a1a48a43f894a92a7633960c2818719c954ee67694ef83063712a54c0d103a908c605b976f1ba216ec2df865d2ed611541ec840f08360fe404480872e6e133c11894791b5908c632e84550dda1ba4a5482370462533ca77875f1b6a06142189417156153be2de85c1299608746c154cf99ba532c67154a9899e53bca4c85bb0b8252a401c94cf2996081c67182f90e7e21d2a77d53b294952a609f80d1293247643d78873243e)))) (q (q (ReplayFast.packedGroup 6 0x1ee409b8231034636da118c7cf0fb6042419c8122813f374400284b309725cdc20c80470cba128c22a80e70f8e243469482311a3e027c11b822b1a3644a468c42318946374400284b9121a1974259973708aa02dc22e84491221027e05b890d1ba2001425c89f31a3604f42518cd5019200e420c865d09665cdc22a87c71a52027c11880512d3127ce05b84a31ba2001425c890d19aa032401c84190cba12ccb9b84550f8e34a40738231084a011c9ce920119ea015402480592ae6344468f87bf02624f62486c09f1ba2001420c865d096612e4b9b84a308aa1f1c05b86f10b7a1ba448680c9018633c4669845d04a64e746738cdf18620c6467185e119ba0c045c684a10a46494a486c231121a02dc09b809f2285244604f8dd1000a106432e84b309725cdc25184550f8e16f485e963b0926124428b8c8d1a81243604f865d1ba2001425984b92e6e128c22a82311222374400284190cba12cc25c9737094611543e38231084a02dc0238cf1134e55cc6a98d0d00a61184a1b86c59bf2068c6a0409f8946374400284b309725cdc21280b70f72027c67680c913e6375c362890d1aa127ce6e880050966128c32e84b92e6e115420c845d292a58ec6858df3037234f2362c0b71ba2001425984a3013e33b406484190cba12e4b9b84550f8e37d43dc8137007608c421284010d8a342cab987bf243e0c4466482371b2e35cc6da46c59ba2001425984190cba12e4b9b84a308aa1f1c04f8df519da1ee405b804700a6094ca1b8d97284634f204fcdd1000a106432e84b309725cdc25184550f8e02dc0e480470afe027c029845d04a64e746188d830d8a1184a1b8df91bb2100469346c59ba2001420c865d096612e4b9b84a308aa1f1c04f8253273a30c46c1845d1b221ee405b81371ba2001420c865d096612e4b9b84a308aa1f1c7008cf31aaa377406486c4813f02dc3dc84a31ba2001425984b92e6e10945149495142a027c6698cf9134f0324486d3f5271227ca04fcdd10cba001425984b92e6e128c22a823108321f1c05b890d0f7204dc0738425008e030c4d380550292027c04580eb0446041ca7987d10f8255cc678840119cd28a605b857f1bf928563dc8dd1000a106432e84b309725cdc25184550f8e039c05b8047292a54944d38cd31a1a341467b840127fa08dc1158d01225233f24d3c7b91ba2001420c865d096612e4b9b84a308aa1f1c1188425016e030c4d395730f7e1f3c9e58d42934f52946788ce719ae1004974822b173e337a3dccdd1000a12e469546c588022862251c0df1ba234dc0028419008e1984251939d2ea64802251c0b7094604dc6e88005097209c4a088231096635d408587d10fa6209436287b9134e162c2c28d811b6a37cc11794951bae01444e3c3fd23b1269eb238dd0933b10048ec47b981be374469b87b9016d241e15380bc8d8b374400284a3046202dc09b8271097235d408587d3104a037c69b86c50f73018c06894af1b62024c12983431b260c8405e82a71b951b166e88005094608c405b813704e212e46ba855b8216446caa144a39ba2001425c82712822037c69b82310966106405b80471a4a34842c580d1094601540a4963b2402022c68f8d1b044601441fe813d2461128e05b8dd1000a12e469b8d2101a212cc692858b04e2345c1188d11094635d468d8b9f045e346419291d6894702dc6e8800509724e74224c19f19e908c66e88005096612e405b82311a4a061c68e42319ba2001425980b7030205fc6e240679ba2001425984b92eda02da002c0b71ba216ec2df823123e2001420d83d9097e109422480670492156c251899d1a4605f4675455b9ba208c48f88005083616ec05b81c9292616fc2ad8c5b0bfe14f436240679ba2001420d823123e216ec2de80672e5e49e2362cac509022b32033cdd1046247c4002841b00cd128e674817d1a41019e37686e92c490016251800500ce37bc1158d731b29019e00284a30f72019a093cd8704e2360a033c005024e08ac36284a31ba208c48f880b7120e364c2c68066920f35cc251406780ce018c6b98d1919be360ca3982f92ab5049e362800500ce018c2518dd1046247c405b94c71a52049ca3982f91b8e05fc483955919e1245e06c8d48920f128c00287b9824e09c46b98d868d8b001425194cb024f35cc6c140059ba208c425f80051a4602dca7b84a3024e21cc6e8823123e2377c06893a11432353c36294dd19d51b1600280b71ba208c48f893a129ee348c6ef80d10946049c439803b0f5e446c9fe93f71a76181e0759174824f049c05b8dd1046247c40028ddf01a2128c19993a10b7616fc20783d9097e1554212844929ee348c2438ceb138e05f442d8907247d049e6e8823123e202dc0e49492800b374411891f1016e269c05b80050b1a128c6e8823123e24e843628873027e16ec2df812700761ebc036911b1086217c30383d9010628a450c850f2a061cec3dc93b719d11ee66e9817d27ee4ff408580151a720be41f287b92901181e6e8823123e202dc2c68ded027e112448b8ce8824f02dc0028dd1046247c425f94be800b128c6e8823123e24e8436288730c0e02dc09f83330b7616fc002842507b212fc50a8127138e18842678a2d28aa52e2516c873027e0ccc4e3920b0c42021c50c84cf1aaa28b40be8ce709b24e0c66b4a2d8e76) (q (ReplayFast.packedGroup 6 0x2a02003c1df000e004c2cf85a50a65004e0ef80bf29da001c37481df000a0f0ca2d84ca800f001c00980bf000a0f0c32e844f276e14e2009c01303be02fc00283c30dd2132c032c15300bb168c0ed401383be001c02e865d000a0f0c05f8013005202bc227814b00c715540ed401382961bc437480130222018c138831480bb077c003805d00260eac031d4e119fe031c6d0405da996077c00380bf0cca00a41d58b54802701042e085bf268d001e679805d0892004c06580071ab602fca538061800a0f0c37484ca802708c422494a11b9a33cc0608007017e00141e185bb0b7a027c0538013173e0eac6978cfb1ad235bc6ac8d8d1aca0ca426c8d6118ee0a9c6b19291299649bc55d4013814e33cc06080070026094c1d58cfa8027029c118809f089252846e6800700c201940318005016e0eac6b48d591b1a35941dd84d907ca1f7c4298013042d02de0538007075634ba053c231013e1124a508dcd000e02fc5cf8491014e1bb4374875f09463572053cb9f0dda027c374875f29423734053949f0b7616f45f78bf717ba02dc6d644a38b7a35a46b78d8d0e7e2fda053cc310dda027c374875f29423734a4f8bdd014e1352248cb9f16a212446a183251b3512465cf83a9196508c61188cf28893017405f94ed03bf001c6b8405d99e6032c06080cd000e00141e1865d0b7a01740ef82310b4e37342d0859b1a5e33ec6ad8d651ad635b404f825309b610cc6c68457189508c60668de883bf37a437685a70b3633ec22e84fe80bb1bb402e856d09f5017667980cb0182001c00283c30dd2077c1188491094601742248d2e894700142de8d691a12368c2cf85a5013e094c26a8deb273e10cc6254491800a0f0c32e84570b4a35c202ec57b01960304003806100ca00142488cfb1ab6359404f8253077613646c6805d07c9124600283c30dd211262d284c48463077c67980cd000e19846b382130b3211b2109c00507861ba426241df99e60304066800507861ba46e68d391a0e119c6f181af1a9a25fc265410b82965452053c14b0b3e076a003c0c90186029ca6a8cd3000e335c23081a319dd001e06480a7000e535404f8cf10186334c1298cdf08ba339c2f081df00a650dc08541df800a16ec2de8045141a171466e410b8192029c0618cd329aa3364230819d19dd029e00380d1017e029ca5780530126094c6e08d930216077c6a689070336372a0efc2711afa4754a7c8d2082170344053800704e235f4a5782531b26077c0298041012645e4075806100c602fc3fa87fb0fa208c469c821302160c946e583a51b6108c66e0804112de512ca6b8d2106060412085c063017e0ca410940a78186343c05395a908c214ca05bc005078632dc2f08d8e814f024ca6d8538813f107c3e3406787760f82003c0cf1b51001603380b7000e15fc6e88005097212cc04f947f2e6e1ee42128cf3134e029c3df87cf279637f46a195251aa9029e05b8dd1000a12cc25c9737084a1ee40538cf2813f374400284b31bee374469b8007016e162c6f440679ba200142598df6800f02dc3dc81370076027c6e88005096612e4b9b8425000e34dcbaf947f021608c422487ef0fe2019c6708d9f19cd112605b8dd1000a12e425980071a6e51fc04f975f0f7204dc0ea42318216001c6e88005096612e4b9b85bd217a124c24885171919042e05b8dd1000a12e425980071a6e51fc04f975f0f7204dc11884492a8602dc6e88005097212cca3f809f2ebe1ee409b9737084a446c033810b19c60be4180949719b9112605b8dd1000a12e425980071a6e51fc04f975f0f7204dcb9b842519e2019caa14231800a001c6818e0080cf487c88d95050149001e04f8dd1000a12cc25c97370cba1154224890d10e6001c6f28da70d8a08cc6dc400790e6027c0338007046e08d46ce406790e6374400285bd081610042518dd30fe2016485e85170461001e03384490f72001c05b4067921a112432e8dd1000a12cc25c973708aa02dc3dc81370076027c21280671bc206044b7840b1b4a52d469e8235091a013451148738cc2197404f890d0d9a11246e88005096612e4b9b8455016e1ee409b803b084a16f448889f3145a1b142058c8d142a14540c090bd296a21cc90446c58f72374400284b3016e37d4362818100a20ff45144a2d813e16f42e08223043a361a514c0b70f7204dc50c92e91aa625bc6a04a159222198432e809f121a1b34a4446c59ba2001420c80b71bb65254b1d86c493e7244400286610cba027c48686cd1ba212cc25c80b71bc252246f249119bd216f46e880050a2e42f432e85230cc2027c48686cd2a7a27f456480b70f7204dc01d809f1ba20014259804703024efc6d28dd7046a37fa486c0051ba224343ab9728921b11246e88005096602dc3dc8137007610642dd85bd122218fc3218517146a088c12290bd1b2227cc48681811b6a36046cb8dd706020ff43fb490d816e1ee409b81d5000e1fbc1fe911b121927ce3dc8dd1000a12cc25c80b71bc236c46be8dab0945244604f972e921b1ee46e88005096602dc6eb8d7b1b5e0604ad544a3889202dc3dc81371ba2001425984b91bc20752224c09f016e03440678da084631f3c32e8dd1000a12cc25c973708aa02dc3dc81370832011c33085bd217a5254b1d84cf0a2a11cc339809322f203ac08394b3016e) (ReplayFast.packedGroup 6 0x4b1c4ae429384a20a4a251cad108fb184c3018a24806f11f485c80370b8a25c434394eb04ba26ec25183771239128e325847d217200dc34394eb04ba26ec1c784db142e33d43ba866b0cc6093cb2082bd0b8a25c434b8767115e1c5c390882d264a28aa01bc47d006e1a1c67c40378b8a128c46e803689471c6467a864b137225b43b38377122900de23e84db0e3217143258037094619fc4b2876706ee242a251c07b19ea01f423e84db0e76192438c864b0d2e010c37c866b0c261abc35a93a7071e228c4af883d094617222e2d6d108fb00dc021804508fa338c4d089bd002e4974523447d806e25e401b85c5148e1bec67a8a390c960114023893f143a1a0c4a0847c8b8b171402180450e0221dc7854701806e33d46598a1d0e0228e433588dd0b8a192c34b8041008a268439291a30ece235c4de888d10c60a242e586b71c8a10bc4ec4877914a17143258037008a0bfc43b83a513420e547fc48a591ba17140228ff08b8b237445280370086011492f803719ea28e44528cb3143a19ac0218047120a227c65b85c51e4e0c0c82b48a5806e291c01b8cf51472192c4a18a1d114a1aba4a1ccf5006e28e43258045008e1a0c968842708fa25e437a89418bfe57844d0493f8df600dcaf189a0920b00dc3259701134122961ca89a090ef010c0228ff306063c5a3b3c2e92765192e27f8037134e2552251c2fd094510ae1bc81d285130104022825d2865074e1c78cf6806f13fc0e980371182429c144893f23462612144c54f114900de0e988a50a7a43bc01b866d00f201dc022807b00fa5b8439e86f70dfe0a2421590d724222594485926d280a26ba215c04713924b444b04289808a274c86b8a1683a7011c32581d305122324987915b189633ac9688a16851301dc03e90ef006e1ab421284ab0082192c23f81d31cca011c83a842b008a3fec6f3868f120a19b43b384ff10c621dc35986b70bfe1714aaf8a17128e0a2446f41d38c9600dc3478905287e13fc02180472a1a074a482c47f0cda235c43186b711bb0af4b20464b914a14f487787850086011c46e864b2a1a24144a088d3237e4e4439e896325a227d24a0d0ef13c21c8c01b8565239d237687784ff1286229429e80370dee5b8446090a723462622452c043008e4a0c8778a2283a725048d18986806f33d401b896d0dfe229487789fb22b6230485381d28fef1c8c67441d389fe25348d18994806f1c5451a8cf5006e1dd437b87190e2a13fc4a68697114a1e14022804713f6456c51688c10bfe429caaf87871422157c53040378e2a0be427f8cf5129a237445286750086010401b801d008a011c03d950d043226544f491a311a623648df8883146a133426589fb122a14f4280855f0b221ddc925817f0306074c0e8847b1c261fdc70a49ab8e46157ca2e48a589fe01040228cdd139e59ac49f896113560e3c45249ab9452272433884ff127e0104022936b114b22944d549cf99ba01144e7896d21ae1a24508867119f613fc4a68395132933ee27f894d26d626e467cc25d29d5337667a8cdc99ef09448cd4cf5808201144534cdd808601144ca8313069a3372677c7192d5533ae37b86ff12e133a62af878699c7010c0228ce18e2a435266ec715008601040228cdd002e435445389b899bb010402288a70ee9335e8e78cd3a2d65b825b5c68f072e2daa664d0eb214e158c1c893a2996f1a3c35a4cb38e0e011c0229224990301349744c778e5e316e313875898971bf48ad4c218a021d625cfc2b90cb20aca51ac54914692e362a484c6860b0ce4173830496b301349134a2d8e32010c02386f7261e231c4308a2c96a311fca274ad18c122832530c5ff0c26180c4f493772839297e2ae921c946b010c02384cc945b587c3a04a29808a011c3888677084d269e02180470e1a269a511c0790086011c03e84c7214614ba50ac54924e527ce282871d0e89269e2a884cc92df1b9c26549118cd219c4336966914212436336877690e706cc0d58f4e90a73ab40d78e828fbf010c023871509991f1e37384cc8f733e449c68f488e171584a2b46c59c2e3bf40b58ef08cff26bc26d89bc8b5b26844bc8339148d13fe164964089f719b48ce44db8e1619fa249d2212ae50f1620783c488931ac42058bde84a712ec3794231ad7e2ba2053d0ef15321124552856309fe029c2248aa50e0e077e550871903be1e2a053c0a7153e1a748778a990dea235c469888d237e456c54a87110cfa0b7c2498a9b0ce21cf429e8ad0814f1124552870715421c5453686f504a606fc30480a70e0e2a8412981bf0c121124552868f21de2a641188a970dea428c29e870d154619b461087710b02513a129c449154a43bc54c856304622a5c9bb85ff08922a943838aa10e2a29b437a80a7814e1eca118d0ef1532094c282823084a7112455290ef1532157c26d8a9f0e0e2a84b5d825289b708c43888a9b09b613ec27fc70d154513ee8778a9908922a942af84fa89b7112455287230e2a29b437a84db118d13ee338869d08922a948778a990dea1ba439e915b0a7a2a5433e82df2816124c52b8ad1251e4da226dc861014e1d12251c3011e3912462bb921c88931b9c80e42538e222a6a118c707154102de309868f0ce21c6405b91ce842f15242d641df872e2a0205bc8d72afa1ecc44690aa814f0ce45404013a876))) (q (q (ReplayFast.packedGroup 6 0x16402984710d4656ec038806f00e601d4381877b13c625144fc889311ae234c4468863237e2384503866d2dc2251c90886010b9232dc0f782bd1011251e4848545235a2712470c9e31126235c8f388e1258227da470d5dd13151dee38180b500b2014c23789590aba23845c188d711a622348df89470ef6113c1e1958b28ca46b450f477b80a601644ac80b508de1c0c470855d1706235c44688d3237e251c46c88830f02276c3bd8926928f456cb70854311f619b422783c3285e254a470c0b50e06428c02c805308e21a8c4f3943f11a646fc8618a332dc21e0e2a189128e0702d402c805308de11c4351855d0dea1b5438189f9239e23644418783146645cc4e6877b12251e0e37e8955141e46b44e647038db202d4851805900a656ec38189e3128a224c1cc88d524564d5c4c547038daa02d4851805900a611bc2ae91cf11b2220c381878313861dec48047838dea428c8b989ef0dfa46b44f2477b88fe15044a347038daa0164029846f0aba02d48e788d911061bd44ac807100de23840ed87030f0611fc4a385410ef6249a3c1c6f50f06276a381c05900aa255447d81cb0a861c0a4aac47f0a7e251a470c6d500b2014c237855d016a473c46c88830dea45cc2ae807100de076c29c815911c2249c37e8953a35a243a470c05900aa072cac387030a86268a381cfdd1e9a13642c843df9f123b640cf8fe887bb249c47d930f1241083e28b8746816b428c50580b514a2255450597570d56083c351807100de015c0ed8c7f1f81083e0e5892e816b0164029975712b202d44ef844f0d461a74107870313e228dc5218a0b00e201cc03a8a4d216a14bc30485052129083e107975700a601644ac80b513be113c3518a370d3a290c505807100de01cc03a85870b160f7452690b50a5e18240ed8fe287bb016402989590e05083ebab805300b2256405a89df089e1a74351870313e228dc5218a0b00e201cc03a8a4d216a14bc3048505211502d6bab86a3146e1a7452186ab12b62384505847f214627c44a9805900ae012402980551f02406c83e8ed30232047c107820b07ba0f7c05a910e92b3196c23849558a8624ba4a9c541125d253651d873d1425251e02980551f023b4c0cf8592928715148a744fd80b2015428b873109f9250609f813d0e8924fe0d281a11d1d24ee00e82672b3924e688186272e2924ce2358666925705cca6c43198e2a0c6248ec4e92611051e0a38125025213cca07491588d65662488c1771b75242e0499550920b007487a48e3803a52320fac227009a04d420681f517bd23768aa852e915f3954737873f1ccd2296335866d17e121deab394db098d206e39892448fbf0bb4a34479b810602043234767a1f256023a3c70709911c0638e850528891ae6430922b0e3e0ce4a1d832b0bfe58fa33fc28f051a4052325ceb91d660a2c76445db8296171687781da8b5b16b4654854115d916b629f8545159d13fe398870722d9136e164935d05661e8440443159e3e05f472d41e58e2a0c5203ec01d0dde1f8cb6d803480f71c54178831a80f3098c15a40778d0e09e413f804783ca081a022c01d01164804124875a8083007407390f124021d6a01bc01d00aa48e200fc03f085e100c897401d803e007417287152d1d007603e801d0b8a01dc37e8671006e13fc0208959251a0944b72837b1255010603c801f0e2a5a3c3778041008a59041d287970087196c3318280803b01f400e85c50e7a01da00ec01f0bb626042d689bb0e3e13fc49d8037138201e4199807b003a08642e280770dfa1c5402180471192231c8f388612bda06fcb2185ff2c3e1d1a03ec64b003d01e600f804500860c4a03bc5db003e011c03b92d1135d01de00f803709fe01e403b804300820074022804700f601f433f92d11442590410c898d0626229c15e838706660d34af88a112c861a4426d8a0c8cff007c27f804725a2251a325c53d0fbd176e671801e8b8b590400f89a7008e4b442e282df1471171646e89a7143a1ab403d807d0b5a19244d384ff12aa1a4401b8a4f003e007403d8ce3137a08644d08251070e590c9428a308b5b007c021804524b90a2676e90730522409210dc6ff2dc1007e01b84ff003e256414489c1134e293c10d8cf5094628fa144c03719ea007c51f89a7149e19b410d86ff09fe256434888dd0b5a282414489dd22b611fcacb45ad806e33d400f8a3f09fe2564348821b00f201dc03d807d142a292c12e94eb134a1a0c9bc8a20803f237400f44a38cda5a6a23ec66d05270e1c9b5401f843633d427f85ad003e11f44a6839d132a26e41bc829316ae289223ed0070b5a19b400f838504361bfc27f807900ee01ec03e847d09460e7449c893b05ce0de4966815b11c5128e33683850dfe4dac34884ff003a01ec1ce821913020ce438f9635274e06fc2ff964288fb0e1427f895326d60e744dd401f808a011c23486e70e5a01f467a807b0e66191c2ed801f0af20fdc2d6891104361bfc353857710ce14f4236877108f22324463886310c2128c3ba8995142211f4a1d44a389fe1adc35c86910946254a2d6c5c5134e401c2d645c5934e33d451c8577134e13fc4aa86910d4e1e6c1c2839d134226f426d91211461136e394881a8437086c01b901d12f9086e67a896d09fe24cc01b897d003a01ec03e87330e5a086c4b489710c8e) (ReplayFast.packedGroup 6 0x2a046c98aa52bae235c4318a5706562a6c6cc8a9f1b3e17fc3118d67037d367e176832b10ba2a6a6cccd990bfe21726cccb4112622a52195ca5705da2a046c98aa52bae234c8df82f10e7a3664195809d02cd0cae1768c331502364c55287252bae235c8f388d524560cac0df88d3237e312c54a86a31b3d0cae37782e50dd6084494595ed065617fc9408aa09b3f1bc488e4d9d8de2502a6ccc53f23b62a526c9c6ef2039364620b84aa9b1f0d341d84d838e462a12619cd8318660e446c4c389152530ce6c18d87070a1bbc6194d87871a0e2452a4d8385da1bbc5408393072e295c87d8aa49b033fa40c78e429a033fa40ba8f088a5b1824a2642e19a02129c254852d120a0b841da4d7d82a203944714d7b8b7646426b6d0eb214e0bac1c5941e9acf4cbc8d1401d80a600726b2c13301da0bfc084485b801e028a42cc41727d900062168403019a121c42d8859108a487c00095329ac71bac2624d61877655026aec237007604e41884d5b807653426a9c18f2a01353e02c8415243135360f182a52e0d08fe9e2823f18fd352e10183390ee921ce0cc88729a93576c8668b449a5300ac6944d4783d6087269dc387152534e604484aa97b31c94390872317b12f4e1c3838f17a534de7e690470b1a4112699c0d701b20ed2696c6a308e134a601482f69a4f17fc5a04d2580ae08fc0454d23a1ce5602690c0d9076533e6a8683c51035266e4cd8e3b1f9e062477f499b933605fc67c4215842a424268fc39514ad34661c88d189a3b1cc49ef4d1b9f463ed43588fbc9a332fa41c48c289a2f16142c1908c9a270e5c1cc8aee9a232c2c6148be9070e2d22585cb0b163a0e545db4b0b871e0e2c5854bc3871a0e645e14d0f96520e5c5824d0d8e4a0caa685d6cd037d3426294808a9a0f2ed41738b72855f0abc3334d0587322bc2681c47f21f1326637f837929392cb62b195809337326478c452b83b2075c4cd8a210a56169c369499b83b2075c4cd8a21094e2cb2680c4a9094e24143b086c7076933fe7c193931fc1178e9c98f7a89a31c748b1886126ce178c268874099fb1a54b424cfb8df220f443085c90e8607bc19981e4980330045e9847f17d133e677f81831c3133de19c871f0e8933d610c823d047e1d6a675d62b11ad33a604392ea99c70914125831899bb126c16b80b919a7256436748338cde11fc41942cb81720b2cb884cb599a650fa659d7310991324628b85150ce52d4e349868f16a51446288838b072a2bc2641c247048609e263fc1e505de0862612c0ed29b12ea6070826f16b7549cab7435f86f20d7a244c0d10e8a1d044a084889093553c2178848961f16ec38286f2889308d42244b098dde26bc5ea874b0c1d2be685185732b525bb2568c26307360ae2530c693192129460a087b0847308e4b2b4a4f883e12aa2f7c5ef220529361e7810d0069292e1e08034948f1a9c8c54a438d3a583251fc72d0eb928ee318885c94730d3c89b4a37812a059a51ac5650242467c5154a3185ce47a2516c2bd231128ae2b290f286c70dec1b14a298d0609749ca8205126224da512c2ff2801007600e920294470074baa4a21803a44f250fc01d1905287600e8ba8942f007458446d3803a1b4a50ac01d1969284600e9718941f0074b37449d803a1272506c01d245d282e00e921294130074ad14a07803a567a500c01d240127f600e91e4933700744cd49fb803a4efa4fac01d2869252600e894893e3007475d42cf803a0b3a4f7c01d161d14b600e852c93d700748ff49e9803a45e24f0c01d222900d600e80348117007404549dd826a54222e2c01d0cfa50d200cc71507520e9c2e2930b130a0c4c37782f10e121d6c0a982450c7619f44ee801902cd277600e806f01ba4dc4a1a45c581ee052c4ee81670b8a59948d749df80720b1a4eec3a9012a19f407b89db84fe097c12e816693b358841ca838f177d274eb96800493a35a2cb3d477d8e1e1df24e7c01d083a455a4e4d009036e06947a849c7826a13649024829871220a24e0c0d916b518ae16f862a8e931a543a446518cde1942470c0f711c1224e0288892937b0e4c9ab493992724f1246ec15311b91eee02887ba937710c499b49b98ace471a4d7c71126c5269e33e93229277027449d49a58dfe56f24d0c14503b526560a29514931b1bfc57c46d78d2e1b5a43dc6f710f5254e37c8952820b04bc082492b81de24aa033c3fb00cd262e17681e4920f036448349898aee30924c3c39f1401251e1cf8946930b1c54973431b8e2a0c6a4c0c04d1f1525f616f95f892f31c548fa45198e2a14624b8c2592c1d25b6ad39124877b1c641de4969859a5bea4b2c65f257d258e346928492c31c54b03495f899e4f5a18bc715062d257637f967e92b71be4a1c49558e3257ca4a9c7192be9254637d95e2929b00fca96494784b247ba4a2c01d0842092490d410581da0412470c14b0bee4cfc0b348b78e2a544a449c0d1138d1dee3bd8fdb1fd606f4757477b8ef641c40d28eda8ef706a40d38ecc86bf46fc86582e9285219341af464f8c9e453a381c37b12ed02d6029805908de15744ac80b5214611c4add869d0d461c0c4fe895113d650741cc88b711aa234c91591bf0ef6437451d436382b60d8a3bdc3990ef6224c36c93570405224e3b5894d22b646b44e8477b8a862462381c0b52146)) (q (ReplayFast.packedGroup 6 0x6e47575095855e1dca849c0cb019a40d218ac3151fa9411682686b120893e7e20e85a11f3d423601883d8a11319b43378ab2a10708bc1148feea103060c0bf8e20a0fb04dc0988eec90e704dc09e8f1690a7214c4398fbb9e8a068c7dd50779f723cc40b88e6a95ef28a457b898a906320c47ea507594120c6a813c68108a937366e68feca037061c78f500d831a3f52805c0c301923832781c6831e054026b1b8a36a0070bcc01a4fe3a52211c27c0cfcd1ea20c947e24e3183d20862680c16902fe3eb233fcec31a3619fc0b48f808ef31de4b914101820238c47f141019a023e5a049c053281a024c08044538d123bec2598452a00305c40b98e5a9fff1a2413f4ffb826204f47b64ff39f1a3d9c3588f829fe31ac48394ea986520c948204e9b9ef63d841908f6c9d170d340f24dd19d523a2c0cc8dd09d173a6c0cb8e8a9f6b3b547da81ab1f05351e6a38d811fa93f8e82f816d1f71011606f80449fbb3f047cb8f51035a3f6a7e3ce531cde1ac47324fc19f823ecc0d08f449f83066c9654fa980ea01c42974f2b9e563c4a7cfcce90a5d3cae79a86b11e553d2e84790390d62427a6f6cded1e963a840cf8f449e9706640cb8e9081b303640224ea99e963aa40d58f929f033c4c3588f349c27384c7d14ef19de23f2a33fcd1b1d8605a4795462f8c5e022a325c67f0c963e048164ef19e2605a47d14ec3a2263f2a72ccec302da3a72718c181030e05bc7784bdba8e23c1a54ec6a71b3e02f40168bdb07d22a72717cf4d036e3aaa6a3cd471c5e39640b58fa89a8f05b40c38e308633440c6a383189cf73ba47aa4e0b9c1639ea6ccc65d089d115e32e8456949736645254f81852240027b4c4192ca5040637881009ecb282418b4f5582aa0d5a71ecf01031238f2362c6c524d1386e0bf81831c352f061bb837d17813ba604493ee99ab49bc66d974b19aa05a466c4e2f830a05bc7174bf797ee2ee2718c1831c6138ae715817d1dd13d4e5398acd06f22a6279fcae915420de453d4a9d8d4e505454e467f8cfe192a79dd4951ec93c9e13c8e3f1c713c6e09e91469e0700ac10342818cba199414044278e2216ec25c8e39084d3bf613682750ccd38fe32e866504fd38e60a79141278e094a70ed021015d385e32d96a29c23385c71c8e3f1c22063c7814e179c2e060c0bf81871c39385e78d8181030a385a71fc18d259e38fa71cce39259e3bf278ec6ad2962521a783c14f22151aa630586a92d853bee34484549c1705f40c08e0a995f19ac37c931f28892e5e35482b684ef09dcab84b358d5a2cd43098b96981f303cb168cae943304dc50c4ed38dfe59ea740d11727923a026f7cdef1da536ce111821f1b653bae1fb8a9c9bdf033c6f74ed39bde034c0658e3c97ef18043098bf69d77104c8a64eb98b1607526d0c4e50bcd274e37489d293d30c8c194900a8f7336843dc4101820227a2759c5bf24c5367e35384728f731ee46cf8e93036e3cda73bce771e013a3e0cb81a103463ec2740c5c10de539de77d86b11e0d398e17f8de09ca339447a983031ed1394617f83011ea9391634891609c3338647cf81b71e7538de75e8fa303563d9a70cc1b103563d8a70acfcb1d7a067c7b34e139f96065c7b34d1793923b347ed819f1ef5085668b82149bd7106c1e293429b8f08dc6e349159bd63f823cbd0fb0f321e5c32d89149093100c4244dff8fa21f04aaa4da19b3e36840d281a11d012c5e1c48b169bf308041a483129be737cc8498401210137ce20583fd211137be6f780c901a239426f7ce37019a3f1a6f6cf971d5e06ac7a84deb9daa067c7c1455b826e156a6f3c4210a5d378e2c5903492f719b437b897a9bc304e49ff834685874d541614dd98882548a6eac3fd2105374e02c840f011537460cf8f3e9b9f03b409149dd809a27726e6cf8d033e3b724cec1a7033e3baa41ac0511339208e06d8d90801700fc1a3881f104620d400591d89b970ac49e24dc7881a53a26e2c28b051e39da6e0d3e9290a10742654dbb89e204aa6dcc6830e0a434a6dbc4d913cd36d638a830d0de536ce6d98db5046a089c8064db59b663ffc11590269b6708a411b8233200536c68078227205136be0f191449b570bfc1bf423184622a8a6d4c1491439369e11b96609b4b08ec10c4a358e4628d26d1cd4b14f12c1e17a8f20916b0e6458346c58d8a060c45a433d867a0cb409a87448d8b49943624da19e7a3e440cf8e989b3f367c0d8819b035a3a0a6cfc7b90332065c744487390a621cc0cb819d1d1d214e6cf887310a5367e7498f3703723e524dbc9b7014536766ce8d9f1cd610b47314d9f885e10c483b4d9da0ea3994219908e9b2708bc1198ff09643005c573428385da0a0cb688aa285070bb414190ef15310cae1a68bbc85070bb46c98aa5150230cc37786eb2bae235c4698863237e2c8454f8283152a4c3c29f8b4108fe2a842ff834d0ebe140428b8d230abe2a5a141c2ed06562a6c5408d93154a575c5908a9f0cda235c43188f70de21bbc3758bd50d02435c1eb85ff061a0c2412280f1196e132c23c82bd08a60a0c1db432b85da2a046c98aa52bae234c8df832b1896367454a4b2186560bb45408d93154a575c46991bf11aa218439286f116422a6c6258655152936661e68034964319dc92485ff0c622a8437b930f0e822c8454a432b85da) (ReplayFast.packedGroup 6 0x157400d90f1015e402470e860f13e21a24895940b0d1611941e1917b14960e1494085f7010a087c0f681ef250646f45c58ca9194632545a48be90c0a32725c5cbd911a646fc649927f171626346474c939942326c8c48601192546f68de8ca906fa2e528dec18717b2235c44691bd0eda0df43b785cb171546f68de8c74a5072b345398a5d15922b1c5438ac50dfe2212940c7470ce63e7c5678ac903f22b12878c07f05ba17dc3a397129487025400d8a3726e203dc43b84c709921c44940940b14863e7c8788ac8a5034bd49db527398462e3c9b58b42862308dc188526f901211c2936cc33062d49a652b8a6924cb005c52a4f4f9f2a06b47a7526388be492e8c0925ca4430d2c045519f871e4192023c2df0cfa229c13f8c83008d006e00d85389b030e5c1c88a809a73021c1ab401b80363e6a44acd810306061c735401b912a006c925857f08be4604674925d1a72384444593eb10b209e269cc01b24c6492c0b18165112a006c2bf933d08be489422c9181225a467c92e8d39074a0da46418a1f04f21b049104fe99f3e3fa40bf8f30a4c70d342fd8746a44b361c912524b912a006c925857f08c24ec468b519fa33e41ba925c57f08be4dc41d1911f232633a4a4793eaa48b4eb455f522594ae0e649124ceba81a0264b658e10976749149254aef8d1e33acac0401b80360ec2193c3271782498c1c78aee96fb31145be837b1765498e5e08b668037006c7cd525f946e276a73bc18d030e39da92ccc4b155d123e9828a7915ca0de454f401ba4b21a242bf83b708be25b407382d9091e03ec07b81570035497607093b6a4b3225467483b710b24faa5eccbd90f0d2fde1cb839117ed492e9938202a48b0e5c10148b588fe22d25e1c393178541ee200907a962f2c5c68752399a2614445b84dc78282371a917cbd90f1534e667497091a720d5a913c2c904b209e46bd9696a44b0e4c5495221ad8a1ce244ad1af1129486e1c8839914ad485e1748c3a8e131c24377930aa427311453f52118d8e0eda7f1c3d9078a020c7f15209982a5b8c6354e4b9546392c5745201a42e4802901c6f726f948061cc8b26a3ff197c15b51ef83fa47bc01a51f18df21d0a44ac2df0cfa1a7429c93712d5203dc26384c90e2222548f851f594ce5c3c59351f1a1b6523c36651ef8e220f3c26251e5878a4fe28ebc3c52b06059ca47809912b146f6ac38be6a13b1bfc4e850978a8231427cdcf9b25b115fe2bf909698ab1c1c2624351958a151462a434f86a20d3a51cca210eb1129651c9246893f129424f808a84b7096c01a50979fd2425c2c1909ca33f41ac2c48fdaa33703dcb544f9ba37a3f942c38fe08aff15fc7f58589213115fe2be857f1fc90b5e16b8c269e9b2b345548a7315322b3c52e867508553c3675681b71e9d3aae64692d696432c843ba4e6d9e6639b40be8fea9c5738ac7a64b21953e2c845464e0b9c163aaa74ac4470d9d307e64a8c1f002e2f82725d6bf15d90b5e16b8ca897c7328c611801717c5381e5678bd3950e005c54c428f97a6392c145828f1c0d392e7258e0897a72f4c0b88dc59b8a0a2c1478e949b8b3a641468f9a97a73714786828d1cf12cde59b8bd3182d464673f828d1e1d462e34c9086a3132f9c64d8d67168d421e8b895faa047421c85085e120453d060d881b71e8145fe8bf81a1033e3b228bfcf77034a3a328bcce91051a3d828b9c69d08ed45c6210841d0da1101e002840707f6376a858c7190df6575c19c90b085af005c5f342d185a20b5c045516d8a864c6a3d3c5430b221e9c98d434f869e022a8b5c02b2d9d036602980d8a2c319b40e942a986463c5a14ec29d0552199a8aec1b31d4d0e561c483951a1d455e2dd85bd0d5a3c7496b514da5460a2c1478eb4a28f06ec0de8e90a2873dec8a190709d433c9473081711f653a167428ea1035a06c47484ea19d4206dc7a24e859d9a3dec0d58fb29c3338647424cf583d633d2718c84b07c90ab61568e30a15705c468d500da01a42aa8a1c1b903763b32806d00d28d53b668378f89036e3b6289ec6f72311274634789d089270ff42494e879d0e58f2110d30304412be657c8caa99bb1a7c66e4f3b825e501a76fcf3b1dbd373e0978dcea25f052ca6f4eb78d224c920fac03d03e9010620e8040801300f400446df87221b7a4bcc71b12f1007e066801e89270334249444981a6112205bc6fb016d3a5e346915c9d0b3adc74281ad1d2d44a67e28f61033e3ad2892c3990722343a7f8cff120cd33b60b7816b19d93b7e33084729c47388c0c58edea23b38140c58e749ebb0c8c1908f5c9c970a347254dff819a37fa88acf2502ea3eca889cf4b1e56062c7e348a191421722887c711284d27664ec910f18860e1c602510f93b22d8a65bd171125d16fe8c2917f196d10d62df85bd0cc210d215ac65b0cbe0ad2878cacd0cda43c2110d3c504420bbc0f250fb86d20e8a87cc03b250d43d6a1286b6a1e32b3c52e8acd153210ac53950dd805607a45aa4fbb9f763e5c7a881af1fd5435606d92909f773eec0cb819d1f15434e25a8532a0370d341db500d834e068c7484f9f9f3e406c7844f9f830240326cfcc2706ee2e4a54ec491200e1ab454e8f9f10cd2a762bb9121200e47cc6cf86ad0b5e0aec54e4d9f8d4e54e46cf80d7017a00b421a45af8a9216ba855cf511fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a64f48f5d1ed5380e0c281811c052d967a68b6496b703845ad4ee589ea3472288c42f24090c9e4ec8511064d344603095268a230ce428847a184b21e8413e4be986462d62275c4eb0de51e6e5f485f10f351e869ae87a105653006043811082fb05f47a34b37966e3444600847f187e0e1c5af4e3d9f9e3e9c0b48f188c5f18b43174e1b9c3638f2713d0df22f505f6772817d1c4d43760f190dca1bf079cafb4f9389062042780d4c921bd3bd6780816d02fe3bd2780cf9302e63c028afc4090c41437e12e86871c2e199a260c4c121bd1136136844ca1e33c5c7d281711ca9435e86b8faca1bf052c88550d7a0023c7a866c4112b49425e2a1909697a3150c2a08bd09a07157c681943e99ef141467b4fd78bfe3f5a855c6fb19ed427638c86f719ad3d367a68b26a09f2f54a2391aca01347d41be837b15e13fc6280875e914319ac4504db98c6e0f546dc4fe980660fda7f1c6f70dfe2e227ebcbd5181d3f46112920a9caf1bdcb7044558cf61152724ce491cad3ec62fd8d249f5f0f0cac542b98d4a0ae2571c2dd15c532be0f78613195d3e7e7ea8e5b02d63eb2735ce6b20be06247984f719cc241bc0c58f24981f303cb1843eb8d460fac316965c9ea71bdc3a04f4f93de406a7a6cb15002e2d827a1c7192d053d0615e96e69e6f08148f048ab8e5e0caa35cc8d3237e04b22dcc2e70d710c7eb27831f09a112b62dc84ad11553c4674b81be9d971bbc3ae44d7a0ba3dd426b90609d7707bc86b4e9fa5a212fc7e84e9d8bfe359a746c209130d393e34c87389c5f1bdc8e5938a9c0f462c3674deb829e3aea6e9c72b05d622aa6dad4d71abd367e34f82cd2c15252678f8fd502d23eb2161c23305850f5e1eb894888e3396c238905e9b2343348cf4d63a0325332692cf9f1fd2417a68cd013278a3fd2675ca872af62a62654d21d276e14ea5c7c37d171d065646580a1032932767f8902e98af3cac8558fc697cf151462b428f851e393a5a3cbe7168e3f6264dcb491f2206ec79b4c95811e56e2649c03b25c224aa63ac2290466401262cd00b01823aba613c2df2dcd2fa620a95171a492dd671f8db504f11ef63de8ec91eee06ac7d747bd9e823a740d68e8c842b08543de4911a3260964a3a4215842a2dd23dec2151fc918d606582330f7918ce31a863301151ef63de891097cf2d1c7a74bd9898e105c97940479c2e55140234bb7a0ce161c8374b95854e0e8a5c9cb93033631625c9cfb1034a3a7a5a3cb471d1e3d0c0d48f3c949f19b49a5475381ce1b1c527474d8ea61d343794b8b8cbe198c3664b759fd616047f04b49835e06d47a44b478336065c7bc4b0ba0e206847c542e38d3a0b54171929108e52bbe4ce8e7c9377084c00d4965a5de00d249bc25d1369236e7658f79033e3f6200dc5332186006a28cc8d510c2235c446973283db184c28c401b8a7207b44b2940d08d617f400d89bb235e45bc49b8e1111b612f448b827911160eda46dc09921e2236c4f8c2c9017926ee04c816719d603fc07b8ab7150e381c09086731ee24c2c34549658bfa07b41ef4937959a2b3c5438ac9158a1bf45b54887a2fe38bcb36476d8dfa4d4a345cf531b3e3d4c1bd837d16e9130e1bd916083db07b429c4471830a3f521e5c6f72bd10d4668c8c29072e2eda186c43f22bd07b60f681590aba006c238830d02c609742fe91c5137612f41c28a2904ba4cfc1768715098a1324087835105b20b741d28a1122ce262c0f789f086a31c5426484c504f2385c13f888703de08049e28669078a0d446f585d90dfa1a2c261854518b90c36238871503da006c26484c5021e1db416c82dd13de28448b383d5082e0f2c38a84c9021e13143b682d905ba374c16f82c9270603dc0ac855d23ae25947f189370d4607bc186830f13e226ec688868b06a215147eb86fd18ae274462e49f1870a1d8433990c72d2a061c5668acf1e222b1437b84c28edb03dc13c8e17040a0c3c1d6896d0d12475a238c1ed00361db412e85fd238a236c2388efb08be4602238c15913760b24ad782d904ba058c0b291ef06a227c4595836d006a081c3758d6323f2010c42c847093e30af41c283a5106219c444a8acf156e29cc56495df0e4616fc86f8672937731d45668ca919422f9c34781212836061c0c28e2691b709748e2816304f2385c4ed918122de0c7446d89f107360ad246dc4c70bf60eda3b6c1ed00362bbc16f82c9057a05642ae88db2b5e26ec3448efb08f2117c3b696a901f620c24ddc3a3161617dc6748d11168e3f3c72b89bb209d2d1e7eb8f52961738447a64aef8aba006c13c8e172dfe57ac12c9193244e09fc18e8ceb056a2b345678f5314e62b241c2909c8edb1dbc3b68b0b15de49ca521c1211fe5130e1e184c30b961c5ca7f49f1878a290c2388fe313e24a42521d48f1b2227c60198081040d236e63a8c27172632a45a38723242d1db6614837917291a2e5678a8728ee29746b38ac683db07b4a06855d003627c40b184bd267e09745148385238a498c38a8095098a1a2c1e18887078a1db44ac926f225607bc52183510ce21bf446d48878e2a1a249778a0e8edb0f0c1e2895924de44ac0f78a430eda1dbc1a885cb110e429c91785ad18b9290e6498ca893e307b438a8095099204340b3468b81be0b64302ca11015d07b6521926304ba47140b1809502b2) (q (ReplayFast.packedGroup 6 0x17d4afc415d935e14c4a06869d1ac6492c0ae89ba98af33b404a80970e2a14c40b39371205a008c1788f65099232cc0aa8c569b6339d40c48e0499db33b471a4d51881a56fa4fbc67313ee180c4fc415d9bd60572676c53108e11b7603a80730db933666768d51030a33626bcc69b098134b683c84c898eb4ce426046c3a0ce163483546bd8d7a1b0a62bd1390a5d2e66099813d1ea12cde98382028f0319dc33d93cf291e1b42227c6630cbe466a04bc0972992113c2dd85bd1b924b5c929837d181d113e330973905be525cb73409780362cdc04b912f09ea50346f6444b98ea36c204bc44b012e2cdc00d90e1281a09741b986eb089e370433f9155260203741d489a118ae1e047da4b8f9d7e0a3480747818bba38dc68d8f2b0d6205cc831444fa35e025a225c53900372cdc00d96ad0d12112c2988780889714c404b8b3700365ab412e8d2d1c161a24a06844f0896025c59b94df02a62e3c3be96ad0d12113c1e1825d260245549cd91b5221e315c8bd8e21075209ec0f78b990d463f5a5ccc54306fa3d2c6bc8b98971f2cdc04b825d29be054c80a930122aa4e6c33991b518ae45ecb4a83a9171e3d2c754c18d1e552e3e5c78ca09c43427c0c68f349c17117c2234d2d812e2cdc00d825d2d5a25f4ad0869905be5ab469691eb204134b6a6f81532736481200dcb37012e503400d839d07624bfc0a38d16803726bc2fb93190a6201c42b9801a9a033bb40cf8e7e82d733cc6b8816b1aa92cde59b80971a5a4c047cf814b022200bc6df4b379a022cdc04b90e126020ea404b8b371c07500c6dfce1704f245bc1034d7ba8c60e7469cc6ef22f534b659b8e349a032cdc3624ccda986336c6af81891a292edea3f95c8966f14c47108471912a11c23d0c7a123c22d624a4ce0b1c06447245ac25f2341154e80b8ea91ef50c9e4a68dbe812f0c9c27a809705ba529c16488b529e2154c6f648b5864e025c16e94a70aa638d22f9c4b50a71154e193809705ba529c16f80f70bee4c6481693710a62059c04382130aa602742f98f9b0d1611c22f9c4ab061a58022a9d4650be50c9e04b83270d0e038c4d0894901260ea474243278aee2cdc5f480970592252434383ab0752455419385532b4a3a8466688b51eed0c9e04b868705920eac4a490f107523a8419390d6966f0b7c04b49498aee025c5ec82c90d0e038c04a80bd05be09b413885310efe53b41d583a9260245548408efd08be315c8de8bb70ece1df682f905d0b0e416a343c9af0cff25246808fb91e1117a68c586c4812f025c2f490150cfe17ec8ed8b368cff15dc04b8d052e1226bc2f483b302020e8c12c8d2d27d219fc8728687015e09ec01582430ef919fe6968949260a19fc57d8d389a5b096433e97432bd53416043808906ad26be2988d248bd3025c97b85e88ecf2df468290088bd338d404b85fb17b1025e2bb80968ba33f1c0c78f4a89831b449f886ce812f26bc8ee89af012e0edc8aa9301039213042ae83af070a1d9c2e880dd134253b40498d7b0c8e34b42f4864923260e8a6bdd2091e56346c0b991ee98af191c3248d2d0bd235ea2e8d1552602435c13c930518ae19242e887fd0ae6483c265476782ea14f423c93e921ae2df434587672609375606b8e84935f025c1db84c10a6245ac4d780dd2d5a53b46ea877f22aa4c0488782070c9246f4900854324123cac0c692752d2a2eba904c775260a5a52900d05f1e964c126eac9af076e0374a768095098221da5dbcbb720d52f662988be8935f14c42608be8812f26bc5ec83b7012e3752836cec11ede06ac7d34dd58cfa37541d74097a60214e4a6d867d0056025c8d0827b0b76081a5eccbd9075d34161c7920106fa34125ecd5cd074526be1db8bd9098228dc07f80dd29da5ab48aa9301135e4814836960aa40b025443b51f5a41231ba87bc6cf20db1b4434c864497b30edc2608bd90a6219f48aa93012c16437c368869904fa4ea432285d109992f661db958f0a6213049b8967117b137568e683a2997b102c2048dd489831304386d39b076d17ce38692c12591130627a83b722aa052ca53915901ae14e483685730296044401886ab2b7632f41fb84c10be65c42836c3a31d0941a627a8deca05b03dc51b4f9f81c6529a71ace351f3d3dde8788f771d41405606e96d69fef1cd4bae96929e0753f413c8911017a3c0c3b94ec9a1ba086259bd24700523b2245ac351116a2cda7bbcd4b04060e245bc4d118052491c6884ec9ae1202ba5edc71925321d12325c4bb17b507d6325902d202a3fdc8368f771d9241a406281f480ef43dc03b51efa0b640ac35890629a73092c69c8648a3c341047cbc329201d38d671a97051f2d38d60b681831c6939ae8f0903e9c434e6c5f4ce6b23de063c0c68e2082eb05d45f4817b031a3be28f7ce5b03163c7a0bacfad1e3e05d482f51eba7521b428f0cfcd02fe3c5a8ebd5a92015420696b8d7524a5340668081731f2d402e18a90811c8606247844c59a016316472151bd8ce61a2cb4a4fb982da3be25f4cf311f7205cc82f47a182662fa202fc05f0f4146b67898fcb030240e28cfd14d205e40141488ebca31714c470851899d52405a8bfc5f722c301fc65450df8cbe495a828c69d24f61b3a7b5c581206d113606f844d2c513d762f8970c9e9b47ac8284f4789ce3c1a78cc18b1e31) (ReplayFast.packedGroup 6 0x11b20b5c4b500c10116030854903e2052c8ac806102d612d402241f18de2018422285490082198432e86cb1ae212d46fe8e011be2160c646416b80c211148ea853a80c307c4030816b07560a020f8c16b04e219940f886610cba1b242e041f180c205ac2a4804122aa5d1a0b5c4450a9205ac02086ed0cc219743ca86cb03e237f47008563191905ae03085490082125498092fa80c317cc3bc8ccd0ec605ac030841d050330c414048e39bfa35c42c18df08b0b1b242c247798a9211142f9866505be16123b1c0412e9a0182332c0e10cc91ba602096788be711142a486610cba1ba42f987630d96370471f4763808216ec2de863f2e924842378c0410a9211142f992fb048a02041068665888a32a22f9c6610cba1b3c2c2c0411d5637f46f485851ae117067008041000a0f0c37885bb0b7a259c18d8763173511162e0877929c615240208097088a0eac2f986651f3e35d23bcc5c1088a15241d586f11f3e0c5a332d4e3000a0f0c2dd896714e9111621a85c10ef217cc22284b50cca09c402085bd22ae527c56e87752b9a5b645328d9b04222a3a222c4350be617043bc94cb008200141e185bb22ae0b7c22244358a6210d23bcc7790b821bc44718973062e53f24b9c5c10ef2018420ec0e70839238e2a486e905be37023bcc5490b821de42f9816a8ef301043788097199a09c418d4665808200141e185bb293e259c56a441d883a280200ec155003917ce2de85bb0b82010416f863e8b831704332814b0be519962e086650cba0edca65827a8b8301842e081530be738fc06e95148b8317cc2e0853119b117ce03080410b7616f42109529076d170602086610cba1b2ca5b4495808219842dd865d0b7a1b3c31f44359ae237240b68d5482d70104330865d2ec50116332865d008a532c13e4045808219842dd865d0b7a1b3c31f975880830114020843502d6014c76f80458dd21bb43ae816b00e2008c022834d28e623ac088876282d705ac02097672cb201040b580e5092a10744824495808205440b580e511c64ac20b5c49500821bb437485c10ef212542f985c10dda198432e86e90eb61b3cac8816a8be7125402086ed0dd217042f98779928a1d6a2f9c4950082168c2e081530dda198432e86e90eb61b3cac881da8b8301041d587570cc219743648045000a0f0c2dd92b915a60d34a398966892b1ba4376875d0426125437686e90eb2010451180832dad1256020859900821bb4374875914464aec330846c82d701040a981db008203662ce8532808317cc02086f101b207941388665136a2fd206cc0d900e2008c08885f329c6010406c8045092903660b585290be61bb437480410eb605ac21089ea808317cc2e085bd28f6091c0b5875702aa011437686e901b2039c0208a1d12e503660b585f302aa1bb4374877901b23b7a4b9c5bd1962244a3bcc52702d5168620e85a127d91d8e6e48d2b060636122f9c3b7069a19743329742888b259c569420d8cca197413e416bacb201840a691010a7201840b5820d29961bb4332865d0dd21d6404f827c841b536c014834d248d05ae030820d299605ac022828123aa1114a608908841b08340308225a9960a02106c06102d6524c29c86ed0dd21d643bc85ff2996053402285bb0b7a14f4a648acd158a242456386fd14722b243468a2d041905aeb2c816b0dda16ec32e85bd0dd21d6490a809f24ce49e20b5c6e90dda1d743b1816b0af60d34a65873b000a00fc2de85c109ea001c2f9947b19aa08946b48d571fa23562112c0450e76001401f81d524621fc491492351afe08946ca47798cc2197406f89ae8be7585c68a416b800a100c2028dde808b05ac02281531a5e4d94697816b008a5c7c71f44359a5e55aa022c16b008a10d425a8470886b1bc421a901b04e23a2a21ac16b0be60116666804519b256a44e9404582d61bb437480450eb610d43bc834d19d91de621a86ed0dd201143ad834d0ef110d60b5851712e610d40b5497382d6145c5db86ed0dd201143ad816b12e614c44e949739dbe5154049404582d6011428b8434808b05ac0228973096a32cc4bf8ede99db12d4a3e49738ef205ac00283c3096a04346cc89730a711de60b585f3a95617ca022cbb702d6274c294854f02d6108437686610cba1ba4a66953f008a1b3cac893b7015e00a4a88877893bb09140f2416b8dda1ba43ae8d310dda1ba43ae806102d60d342fd44458a62084a0b5d65902d614e4030814d0dda1ba43ac844529265324a658d2f000a00fc33086650de219746b9834d09ea491c688800700460dcc676868b01be27bc6af8dc31a6a35dc6c58d4f07f2539411289dc888b111407094cd11c534c6698808300de039451192b09a6334bc37686e92dae1d72697c5230a92084a4f5c9eb17e91d8e00283c30ec534566b481351a5d3356027804d1a612ede5db853119a933b633086650cba1b3cac88b5499b336d4a6b8d4502e63452659ccd919b635ac0bc8d4498af0e9c1b649af8d9e564216dc07500de12aa0aec15d012e1c5416d9333028e261216dc15d26660b6c33f860581f628da16dc2db26661b1216dc531266638420aec57702ba025c9ca82da8beb03842228bfc85b733b4a06815d0f7257ac1d1415d812e1c5462b82ed19da057489c8531012a1314ab380b50bea037c16d86048beb33b462b89af076e))) (q (ReplayFast.packedGroup 6 0x29a452a801714ca26e452d812101520e8c2b28391285a18344e883791ef6294c9c98d8e9a7b49945324ce785de339a63fd3c518fd34ee1a68cb29a6b453481742e185c22b0c38e8aea8d731ae42de4d3191aa4dca12dc25f04b534be6978f051cea06cc7774d2f9a5e39f40cc8ef69a5f069c0ce8e72887f10fc3334d2b8dee516268fd0df056d0fa6239846f0d460fa268ac23d2c2934461d88917076d33366668fba99e743ac1b14cf1938e403262fcc5f14d234ec5524c5f8d9a2a041c78a54968f41c47ed81a31ef52c5e5e18b16844b19d43388c5e813f2d1c112809e853b0a74367494d8cfa2532676d6d50069339e0fd81e499cb1c7c9c04cdf828e1d7236ec6dd1529336e8eb867e99b35baca288fa1224247cc1ce929119820fdc4c44cd5ad02227a666d291201933069b8853a99670b7c1db4cb1a14e16f42cb8a849337218c07848b5a1aa40320bec99b02fa39b2002c005116917d600285f48d77001435d46bd800a1af200dc00500352d6e0028b5a99370014b33444f800a113a0aec00502b913ae00284ea889b0014226464b800a192a646c0051e8d1d36002874c861b00141864c31800a4bb25fec00523892fd600296a8853b001414e4bd3800a3a525e6c0052c512f2e00290948f2f00143cb4277800a09da5dbc0051c712ea6002964c973700147834265800a0992157c005055d2e4e0028d4c969300145d44147800a051a499c0051265195e002865695df0014b834a39800a5a4a129c00504a528c60028bfc853f001414f4a2d800a4eba511c0052341287e00291b88cab001432a4a01800a569a4fdc005281527e6002910893ef0014ad049ed800a57aa4f5c005235d279e002918093cb0014a3849e3800a54624eac0052a61274e00293cc855700141554309800a0c2214bc005052d2736002937a93970014a0749c7800a50324d7c00527cd25fe002911e8ea300143a84973800a44c225bc005096d111e00284468ee700143b94971800a39a24b6c0052281259e0029138929b001489648e3800a2f2a434c00512d9199e00286668de7001437940f18cda03c23f1c00510d11e0e1bd8e0e8ef30d241a58a0c8ec70ce451846f181a6586a376c21122511a4e347869319811ba63c38b830e462aea36fc66d0cea2aba36eca83002e2ac2366c38b1a3d1b2638c8725151d199636a96e08cc3064c5c1417d837605f2140c28113351976b0682df12fa1a648f545f384223d822e0c37b0dbe1b5436c94828b7b0e5c45845bb952e0de453845858cee1b32115c78b26d24be41154157821e055a26acbcd002e304218fc6f72dc2231c43087650d1a182418f887a883b1c6c20e4495800a053491e874c88af0014a38910a888b2bbcb1c4435a32a02a2219c7851b024cfc912441d8d1a5ada203c09928110a061408e6c86cb1e14892433d8c2648ea193c2351021027e5a3809f19363a3c79e4281835206f414042e18e325a7a140cdb11d4908ae3918b3c844b06a464d4213842608940da81a9037a3a4a112c21317263e540d88eac8427084c112915d1f2108960ce81a71d31084e5c98fd8841b1a5c8c191a31b0501f68d882f300f907c66c48aa483a31bac765416b8a560b82093d6e912c1027e0ce8b4880c30bac1b2404b85da287a008c04b0021017638f833c8093031c4e34045856a25c2020c17f1b5500060c58000807f0e446a4400580ba00fc0028153013e456201fd74f008a387c01f8061013e01042dd85bd1c0252246468543181d00fe04f805d000a1ba4a76400797a619ca002c045008216f404f816b00ae016436e80051ad636344fc94c90f0628ca002c16b008216ec2de8049000a243c4908603122500160b5805700821b7400283c3008a027c1098fa9099e00fc02485bd0b7627dc0f88457024e109402a800700b2061c0e8832683e301bc02c8057004200142de81f1015e15042198cdf19ce1784489404982d6015400380410dba016402b8045000a0f0c6a08ddb026201242128457024e2532024c16b0082027c02282131f52133c01f86dd00de008400280af19e2339421988fa807f010436e8059080e0154003805700920114002803f1a7a365c6eb8df5026208ac1dd85e11c621e8a0b5c045000a0f0c0b58457041a01144e9416b808a01840b589d3000a08341408cdb086652ec1124281808a01840b589d3041a00146728225086633ca106c0452ec105ae020805d008a274c04f816b214652420b5c05d00c2027c1068d6f02d60172106c045000a05ac4fd8de5085a162c554416b85020914020974d041a01042de85bb02d618fa140c0412de50896a0b8041156107c602085bb0b7a27544e68603139505ae0228539000a0f0c6cc8661276e037c37495b4813f01148764061808a37da02ec213008b0114038806100de01740b540618aa201142a48061013d05ae02294a300821b7402c805700aa16f46f88d43196236dc6ee409f80821b7402c805700aa1bb42dd85bd0fc63ea426a89ed13c627944f386032a0e3632030c435008a14f402085bb0b7a249c490890f1226018437b873d0e36180c28091ca80c3528c02086dd00b201542dd85bd1202248448789130c0636b2022c04500c215247cf809f02d60184222854900820a04332822503e10a06330865d0b0907c6a4f88e30ce5027e02284450082198404f9747082a) (q (ReplayFast.packedGroup 6 0x354c3df88352062100cad888491b260ee426287dd176d20d601c81371f9606cc7b3804d036e43bc8829029026640d406090391aa61efc6d3903d0862063c05084b9206e161c41a8aa908964fec9f18972933340e409b8fcb03663d9c097818508b240d24c1c285278925d6a6d8005005230024b5c4b9206124f620a8f5d0be23fa2220d4850d3a1102488c13f2e4106ce0a281b3206a43bc8ac488985fe40aa0d9d58d1f464ccc7898145039243bc8158911111240a409c892b0f96212c0929393005e133c0d984f109d240cc81b805107fe4c040ed80bf19260f9caae844a83670514ac68fa321de40ec0d98dbd1d7924461d7902f205656347d1814521de04949c980fd06de24443798ff7028e13bc1a88f6b20752446817835b26663c4c0b980a6916f29cc2b18a7e90a309e470b8910906b030401c92331aa517ae3f8833f24a913ce11b8834890f04ec28640a582f20292156c4310316121cb318106830b062c9dd9574817706e40d78ebd1f461afc05d88e0829357043794137839205247b38e131c2a068c81d8137138e394c0c284f2826f07240a48e151ece068c81d8461206a0ab44b58137116e40e46f185eb03aa394c3f9843110a122de0a48f670392384c0d18531207517ae0a481c9138e3852156c3fd08ce40ca0a4c149207606747d180fb22ea07241db41498392052499991ad0a623bc20a4c149206e17ac7d182ad0b1213ce2989038855b052481b8983099e13c481993331e2600ec27983ff00a204dc156862089e70344061903508c23af2156c149130613cc4ba8223127a40a422582371b26078c81e88b7024a1d7404395611f920ab433385cf2c9209dcb50493d92ea45d22f5c149130613c481984f3099e25d40cc819b1d7a40bc8ba85eb127a40dc1ff80511332073c50c4999a06e0ffc4c8c0ef246d17ae8148223089608dc6c981e3043a0ac481e85eb2881260e0958975829240dc0e4802901d603d407d8ef11f4606640cd8ebd205e25ac2308467206a40cc2c6805112ea51540948f13206e01fc05e82b1089654824bad037081203d478980eb099e48da0a4c91d029125ae0688461206905260a4903b033a0a1c7d14137826204dc7b3893da6663c4a220c0e1088228c2002d4db27d219f4002491581da4f54180936c9187153cb56454b82420b9c36d44a1839224542c69676892b07640eb808a868b24f425084950e960d14295893d092a1d2c37786e70042008c2a5962f02ce13248bd80192735125629188c3127a1c1c5de849528cd258e02a8dec927b122c250854b0a461d841d585b2900b3ad41928e909007048467244119396226a073c577074a0ea435396eb1a2211cc23b80e7082233623a4c53d2b111bb6950872d153a2eea350d1210d423682226d3331bd908ee11d8c7e84eb09d422645e5873e0e741d4805500a6015c64b85e5037e24f437689828bcb0e941cf839d07520e145bf85e50e9242e44d1837b11e11d2664b85e5133e2644029805500ea32cc4cc91270c1237322f2cc9700ea0af42f2880306f20dec21482510e9228bc4ba8cb30eea449c4b1885d14351d2616f805700a6015403a91270e921bb44b5474984a2015c42e8805144e284c10886030e923f0c0cc9222900b008c01080531e3a059c6324803900a200c8618956900b430c519480384a20bac39482110d2a2b2c40288032456432c198906500ae014c58045e585d6325c02b80532172179451989570e52084434a825115962014401922b21960cc48328b01960206ac75145e586f610a41bd872d04a22f1439482110d2a2b2c40291630bca17fc59d4bc5992e244a5bfc0550752014c4184acb87620edc1c2926a954f01549554a69a2ea596a411c9cb025511b623b882308d9299e54e933494731c5451c4a658e621bca4e1c5490b651b9637b87190dc91db6877876c8b5715242d5476d8eda270a234c72d08d1270e5bf89c318a640446048b7f154e311c8618c5122da230487587031789270e8618c51154e311c532916d1182429c9b98bc48edb2a9c62390c3212e31444e18c5314ca231460484bd14520e145e28c490e4a19c43b649c3954e311c861909718a2270c5e2920718120decae589769387430c62886f70dfa313c62489c3266929962b18c4694c7158c1c8837919920d7c46088d32191270e4e18a17153a313252ed5c31ada31ca52ccb832839295e398897094ab15d432048a9ad8e02a2269d1e71172225c40e88910df60ce467284d31151294e44b86db0f561c9e0d582988c1b09443938211159505ae2ff8c26815334f452b80a914a60de4a2140a99a86298c2148a6914ae1834054816b14ca42e453396e11182429c6a0416b885249a2054c16b14ba1c5429e90bf14ce14fc52c91db02b21a246a18a63085229a434780a914ae239452a8017117e2994127834d0746342413f83ad015a40b4a7684c89a130b6416e8a110a4e34226a1cd3d085229a40548a5728be299c1bc8a5305be295400b8a65069a5bf269ec42914d2295c69e842914d2295c30690b914ce527452a4d41ad122952213c60f084e443a214cfa10851296e0ed8dec8853295c6c38a5502d6297452d8561024210a49848b9d1f161e4480e442982d6297452d9007085229920b5c8bd0152295c4728a6914aa0e8c00b8a651a82298c295816b0bab15242ea4d4194ae) (ReplayFast.packedGroup 6 0x15e2a3805684a7094c18b405780ae014c02a900c80af112c02b42d58e72279202bc05700b20b542a185452032271216ac2d50a62014c02a83de80ef068c753405780ae358c49b4057877a0164011802100ee26fc4ab82df02ce056c02b83a3192e1a6c5198c27134617fc911405780ae014c02a87c880ef19e4010802500e643043bf82df0e1e579ca6d80768c1b1a3c87a45958abe1e14a1f8a5889fb19aca9544758b2a42b4b5743dda1ce1e1a1dec259059a1a7c95742898a0a34aa08ac13302290986304828880eb1a7c68f405980b2430c493405980e201bc029805500b223c430680591226015403a91c3120101d623a805991ca23ac478839b015215a4130892f0e4a016448c868f12260e148d588d3237e2354430866d0ed6242403a892107ba1bdc90183bd0a7a1874487407580b22464130892f0d1e244c1c291ab11ae218c336805700a6015427e8901024201d429880b508f245e435b407580e201bc0ed890900b22464029805500ea476c47d84ab08fe3742475c07100de008c010805300aa059c52d80230042059c02980551bda23941c28261125e016448c868f11ee244c8d588d306be23ac03980750b3a0ea41d38cb707464d043b096c10c852396472891384c224bc2ae85630aca242423a890091cb2394130892f11e20e5c83848e584c224bc038806f00a6015423e81c903b63a140ac85671202561c478447d80a6015468b405980b211f431ac07100de014c02a860d83b6403223ac515154d016602c805308ea11f623e854780e201bc22581da88fb014c02a8ded08962424298805300aa406447d853f07bd112e029929e85ab014c4b1426188fa246464b891300e201bc02b80230042014c02a88f104c202a410882d5070a039c1ce81670896076c894444b91ee325c489821112321a6c037805700aa151c6308901146218340908e251eb23ce431a844a85ab325c489847d123223c413080a9042249dc8d4959b0ad62404490807100ae01d4484852f0a0a407a130c69b192e014c03982d5073e098223ec05708fa261c472447d88fa248464b89130c1201cc35680750c8e015c4788211204911f623e8a4711ed11f664b891321fa02a44788211210a01c40378057070e11f480b88eb01ce076c80d4acb8e9a4eaa53dc39b07521afc70b847287df1ca467e4267995605940b185730d3a19dc33386571276099c1f78ced21aa45ca517c731161d289e07f900302cd286eb3e906094331c64a1e88de88970bac69f844b23d111b685e846c9113222496849b78d2a26da509c6f915ad273638a8a090de5272e344866692db1c5412f896d04b526de39482112331267e14189cc92db25b47b2499390ba4b444c98349216926662a180a893071a6c4fb493393761e969cd87468f1b24cc3c68baf0f4a4292499c78d0aa22eba3c6d0ef14f624cc57f86730f1a2dec04b91f3118a2ec2499c9330eea19b4339878d16f629eca028cf3118124ce4998bb10ce61e345bd88c514f524ce3c68b7b0d3647045b68b8913062bfc8be8932930747cc04b8a7a92671e345bd838905d64194415922b203a26f43998ba28d530bac3928c3a89830e7c4a38259059224cc354827a87eb035c071849b0d3a020404184c107ea334a4b9c6ab15a125ae7e68fa5033a412a470c60917ee2fea1b2c365162d1b0e3618fda91130f3c12d4877813624ca424c0d7294d20d61cb8a868fbb214c9998d2e8dc33e547d5817f03063bdc71993330dc11f266e28e188dc3271c4294411882213bc98444b1896249f2249d0fd18720b5463191f3012e05743998349069645548ac8d78889717fc7a042ad85da3a2a0d9ca17236d062e0a29333024a0bc418b4137875e42cc910411f8dce131208ac229064a2d6205dc9c71c69000e09b8fcb03663d9c87780031c6e3e8c0d6902f074e40a409981af2076035c02694a729da271c230902b1e2640dc729903521260bfc01d8dc7081240f4649844b1b260ac40f192c4800704dc7e581b31ece000c81d81b91d7a271c05d8e531e2604540c4902a822b04dc7e581b31ece000c81d81b91d7a02ec78980ed037640bc1d390290d7e0ac4802832508962224a004003826e3f2c0d98f670fba40cc00185312072045475e805301ae271c23080990d7e394c81a909311c20ff42188f13025e062c15693e11902161c8188223206e054caa341158a6240e409b8fcb21de40ac08a818d031e3c4c8978e52822b14c481c87dd206604dc7e590ef022a3c4c89781911ca640d41fe84312a02124c3df8587108a40dc6b0896a822b04dc7e581b31ece14c481c87dd206643bc08181152d5a047c06e94ed084a40d481b85870091047e04a958f10ed045609b8fcb03663d9c729808f018226da001c7dd206604dc7e581b31ece43bc00a811501da047408f8f13225e529c0c88e53017e035c81a8ebd07fa552c0db8003107e441422587c920521b844c18d928fbb04dc7e581b31ece43bc2338ebd0a6240e43ee800d002a03b4789912f032240ac7299035106a063c42490308fbb04dc7e581b31ece119c75e81b7205e016487790390fba394c06e912f2d5a02541d394ed26023c4c81490372056063417f8877142240d42c38a728fbb40e409b8fcb03663d9c2338ebd036e43bc04780c1220a40ac814818f0266266478994a703224e6c81a87150862)))) (q (q (ReplayFast.packedGroup 6 0x5824463447d841a2af405b8ac308560a4c34d88fd158216ec38a867d184e0b7c4b1960d14061f3420983b707660d2ca94841d02521ccc5d48dec88271c5434d88f1241e03946319301294e191418b91b50a9e104a215c293016e2b0c1068abd0d3623f4560927701ce10ac2dd901b266a53b4072960c88572a5c05b8ac321fa02a412888fd1582083455e847d157219c437e9277070a1cb41498ab7150a0bac34d96e50a7e1db433d91db0e0e2ea2149c0b7117a2b0a106c8fd1582083455f80b715860a4c214839f0aee219c305853d15763a3443d4293816e2b0c2bb829322422aea149c0b7158615dc1068abf152e182454290e32445083647e8ac10cda02dc5618a9d152e0834054933514e20a4c542420da1fa2b0a05bc87d016e2af454b8ac1041a491421589cf14e110ae16f834d1a760ebc00c91da841b2b0405b8abd0eda08344f680a8841b083455c86fd0cea02dc55e8a97071e10ac538867d05be4eb455f8d3b22a614ac55d898f156d083633a80b7157a2a5c10686312489083633b820d249202a2106c42b10ba29c205bc6b7156e02dc2ab8ac0816f083405b80a9152e19b42dd81d2816f083453880b7157e2a5c85c8ac1139f326454240b7a75a1cec99f8a710736283456082c9141e136c4288a09016e273ca9f4a0f87364cfc2ae82c910a2136c4e08ca8941b1adc2ab8ab694134cfc53886f70f660ce454248fd97ca23f24fad1a7009508363c289f5157e0b8454293ad267e0bb451480a90d9a2ae4106866b03d927d654289f515723cdc42e96d3157617fc6b380a893eb2a1485c8ac10dfa27d499f82ad015207bc44286b7157622ac55b49f5869a21f456086fd152e2a14b44838b2d92235c29e888d0d6e2adc5de85231156047c7d78aba91ff4b441028879079e1eb447d46b7a1862b0435b88ff0ed9273ea368ab891ff153c33685630d1e476c0ac89fb01525abc46b91e710c6413c55c88ff152e1aa454248ff93ce2a1435195dd157523f6561887da75a42e455f46b78ac623f447f8cb10cdf14fc84e847f0cde1a3c43e889f0b1e164c35b86b3081a04fc0678235270d267e411930926664f92209c6ef28820f142658413241d161631885849333267c53648818506299243fc62b093602e466e85f91a3d1e9e0ac81c903323f040cd8ecd261211843614087a8f24c2409581290992131c018808725e1187604e91da825b02a43d3861d025a5b44593461da1de2c7430e8561163504b643f90ef163a150c096861d25ba2c6a43fd0ef163a150c09686f70f4e187458d888110fe21848df91350e7a17fc42e8b1e8f4f187458d812d21de2c742828af1015215840e589990f4e2c9a4ccd0ef015204b439d86408c3b1874593899914aa2ca24ccc61d164e517c4cc861d0aae2c9a4cccb231a162c74096899911ae158cb5a49998c3a2c9c0968609163a218c5a094651631187630e8ca5163118768778b1d025a1874591853f08fe3a5c685461d95ea1874ae28b288c3b04b438c86f7139e23544698861237e4c3c58c854f0c3a26624e7d6cd037e158c5c1412da1de2c9485c8b27200e2ca458e89f51646273c59688d3237e04b2503d009015127d65928b1d0d3a42e459390071652158c582937311a646fc4f78b1f18965acc58c49ef85be55124e7d0071a1d266658f89990e7904b609680a8811705940454949929206f46fd49cd82e63f4a123cd91048d190604b8640938b3e440b98efe85971aac16549bf8ac6452a4ddc9a304b644aa4d1c6a329f525b612f866692cb2cd43c64963984e107cb06441d81b62f2a105c721071e5a0c46b886323ce19b421586f70c12005c20e96552c6628644aa820b05820ffc5284957830e561a4a2c35f102d24ee91587e89267157c89a9399170524be397875a924f42ec54549218812103483f465f8cc6197c06d877292330e6c99f89138592243e26d89c710a1091e34b964481bf097438a910713163384a1980df048e015429092a8921314f430e45198e2a1312013d1db02ca009c48242678e2a1462010c02104cd24160108a269113008444449018042273247dc02112d923de0108932836700840d944958042125209bc021026d096e010825a8ef300843bc48f1804235f2317c0210c5d23ae0108f4e87af00841eb4633804218ca472c02112c9129601084a4869f00841a747c9804226ea24fc021093d0b4601082d08f7300847b24793804241d23c8c021149514ae010852a8f0f0084526477f804254ea3b5c02112751c3e01089ce8b8b00842e246d38042558a33cc021128918d601092188c570084510404b8042012a2f2c0212e39151e010862a893b0084369447d8042285a225c02114290f7e0108a10877b008450742db80421272167c021141902d60108a088117008450340738042546a038c02113e901be010916680b300841674057804227ba02ac021226d00d6010803480a70084045402580422412011ccdb1a490086011805300ae0ef43c88793089601bc010802500e6279c4f280af1b7d014e038806f07be076c23e40238896015c038805900de0f7c0ed802300a601542f292070f7204442a38d2480af01c403783df03b6014c02a80b508960f7c1de805708be279c16d40b5816a37b42a3c5310779112e038806f07be076c011802100a601540b38dec87bf15a41ded0ef0c69) (q (ReplayFast.packedGroup 6 0x33c6dd90590f7650aa2e4c4610b7706bc830426d81a2033c061905b20563b1ca9f868904da278a2dbd03f045208cc11b901320562e4c83144ff80a2016c279c46720b1134e1ff840520b20efc82b44139bfe4ee2198c349167e079218fc3bb07f60f220f4c3bf08b61734aab81e90ccd0926124806e860f3c8c77381b91cf10c068298f6f03723b020c0d6f7030206347e7423f847e0c040d181a71c52271c744430191b6271c72f423f9fb23d2471d81b9138e3a9a0b6c9c502da05fc77940b3a2ea0eda010c0b315320cc40548251000e0c7c180802115920c1c54380612152233411f86730dee1d24b70423f860e02cc54c833101520944003811d150e018441691e7063e1cd438a834d266a1d6c11f85ff0d424a2c5634331800e43a418fc307156e001c0598a9900422b24180857710ce14f454383310ce61bdc18f96e1158e230439990eb25c60d7644c80a886630474003802114ce2b22183d419000f04740108ac9159e1a3c00380a9060e2a1c19884d3156d0cc65678a87060e02cc54c802115921a3c45f9689060219b4127811d11ae218c43c8ac511a646fca10873c860f2a1c00380a9023a0c1cb698ac4860f00845648acf01662a64b4488d3237e056418081d3a15e1cf2003c02115922b3c347811d01662a64180866d050a074c1c78307156e2d1446a922b06620d745438007137a13cc5634331959e02cc675430781662a64567968d2af62a1a08ec0b31532047418380a8823b29cc1808021159202cc861868b023a3b4c46491e7073e43f44c38673041259548fb8ac6823b0c0453986ff0166430c3458a99023a2b3a183ca73060200842518ac8823b527454340b3950e00845648301023a2b3c3478725060e12f453986ff05ce45ec87086eb0dde0564198853d016614cc2b9855d156e1ba498b839713a20484a0d88d5039248ac3e4832d17360bfc773433186020084564811d159e0c1c25e8a730dfe2dac54340b38a7a0c1c18080211592047456784bd14e645ec37786eb1656438437f80b3150e50c429986a30ae624142ae916f28c22adc47b839707e227445cd965d27a6104a183ca87023a2b3c392802115921a3c0598301070a460c46991bf060e29cc10d853d07360cc4397897121f614e2216c707004e1bca198c02115920474567830714e60e6c054868f150e1c941c2918305ce235491580b3158e08444de8331156e044c398851723190c1e08e8acf00422b243478a870e4a0e148c188d3237e235c431888d060219b45148ac50dfa1cf41838ac728ee54acac586b50b9210b415e81ef220e2aa2183c2ed016605ae3978970823b291c059ca870ce61c7c1808021159219b405982ed267e481c25e8a2901522b3c1c28ac50d2207b48c140b384ba0c0433986f700422b245438a73067202cc0549635158e04748888ace823b0084564867306720c0437b9635158e25445628683225502ce1cd8912804327b40548021159e02cc5ab8ac6816702cc54c8021159e2a1c34d811d23822ada08ec2eb07121a6c090816b0db502ce0108d7b159d00862db88350ce613fc54c802114e602cc50292f881670c0437b88d5102a48ac430897d150e07bc173833919ca50ec8558307023a0484ae7402189fe2a6499f80a9150e468c46991bf00420c0433986f70f0a02cc29e854f229e2aa2010c785150e468c176867306022b1c4bc8ac50e26008439c45b789fe16dc54c44ff86b2001c39d839106b21e1418084ff156e1594391878b11ae234c446835f14e628ec1a682df158a0ebcb0283a289ff19cc398870719224a8427f8c7706aa17fc5638a2d1f3916de2db855d0aca1f8c55b45b7950e1c9439d864d01521a5c2db936f0b76235c46a86e305ca0b9c8f391ed14ae25c45398ab70e5e0d340908a3509c62b1c11089611eb60ffc4cb88748c9b19f450f45bb872e1c942db936f11aa48ac3d48d0d262a2ada2dbc20904224934563456f8ae61f8a279c0a90f0a0e4c3978715099e048427983a310463dea279c72f13c9134e0908a2b11b21fac2b28397038e02c446a922b267e1aac54c8c9f117e08241278cc281672a1c39289030ce6001c37b933f0fbe14e405486cd156e056434b91a30aca561c09088d511b207248f688610fd61f244a081c70a0202cc5ed84e10e82075427987f280b3016412c86891ffe09ec056820100a511f6430883d0e2a5cca215c8c911ae19948e74301a1862b32082c68d274d01a622f8274801f013411783011ab6041403487d1001e5d92214ce2d1c1a067c7214413899e04842fe8e511dc60bf47704293869a148c5de88ab0aaa1c243b087ad023e043cab6824500dd06ce34d8765041a19f461382930dee06cc54382eb0712104c562867110ce14f4b728c6704a202a2209c4130e3a17fc501862314e62b1c4f684d3251602a2209c5b50b6e5c6c56241b38dee1c7434d8c270bfe141471787410a7e22cc86591bf24fa49fc32691e3150606cc544429388260a4c33944138dfe1bf43c68a0315a90a4e209927f22b60a4c56a4413951e2304875856f13da10a2149c1b31561083654b80b7158623f4560820d157a0a4c215847d156e2afc542869b184e17fc2098a7128760ce445991bf10264c3c93f89a50eda3aec55c44138d36309c2ff960d12c60b7c33e8abf150a1c7c37b8a030f9a2ae4209927f076e) (ReplayFast.packedGroup 6 0x416c0668153009a061476380d708ce41641fe8d6129e6415c111841900a5100e6de8ec681a3037c82d8051106201447ba800b1e3e3f54068828501da04bc0268315020e1f4488d81a1101e1fbc82a81d5054e0ac40019013044e390424182c4862b002c4e3831487ef00eca7991d9012e1f44ab242af8dd2417a0bcc53120bd04d60288f7508c21afc2319061055e04c60dd905481bf55ac048cfd500a23dd441881a308c24182005c1310016416c07285da8093418c00fc5f92025002e0058fad0262007c06b8ec700a206ac7ba401f803e04c40a584b5009216740ed4049801614d200fc01f00a23dd40058fad0262042c2dd401fa0ba10240288f75026a002c7d684790262052c026905f0efa007c72d803902f210c4066954d0f7e1f14914923f10aa088c24680530a1a144c26c861f20b21054831401f80163eb40288f75138e06ac763400b82624e6c07b8715012212dc00594a70b3a007c72d80952d5a40b447281fb01bd007e00580f7026212dc9cd84071d8e031ca53859d20ba10240288f75026a15ec048905f0e2a052c02680390862012482c801f081e131200fc05304464a72005c131096e024482f939b0e2a0be400f80511eea020c05f80e301ae03740018ec71cb600e421883f70972167482b88dd08061cec1a6903f026608cc00543f788f201447ba804d20ba1df409a8409009241648fc83f7084a4a7225bc13120c203dc9cd80511eea06e476380d7080d029606e8ca8812312d402880910a62135a048c13121de12fc82b912f1cb610bc00f854f0ed9007e098814b00a23dd426784ed20ae007c82e813501224e6c38a84c51186396c1dd905b019a02942bd8510814b04c40a5809109da007c9cd8715098a0eec82d88c31cb601447ba905d026a415c26781db01ae3b1c052853120c10eee2d29158814b03042c08510812301447ba8fad0b763eb42769057003e417420280511eea04d42678131014a15ec28684b710de396c90f8090814b02947d6401f89da415c27784e520b20eec25d896709ce14540288f75191a2edc1858ff5207e04cc117813100a23dd40268191225e416c00f8e5a89df145409884ef01de3b1a277d06100a259ca276c4bf2145029609880511eea06aca5380d71d8d0246048859f0b32416c82f8431019a029225bc13101ba159ca534131896e01447ba8fd5026213b2212c235044e418c2f89012826304c429884248263417c2128fd500a204c42c5905b08c220c2098c471004210940288f751faa04c42bd81b10a92417c25b8e5b08e213bc25c859b20ae416c20195372a8513be2d9846109d113b60cb8fac89d3014441844b780a2271c418442580a23dd47ea81a320c109b64e3900a836303241368e5a81d71784809405180a23f5407590612cfa06747d691771a210146999805103623c7c4e3842480db40047d6405180da416c075906100b63b1c0638051037a4152028c05120ba3c7c09d803b00da416c20480eb20c216049c984cf074e0ea481f800304661882212d001084906c60289393099e4174036905b081203ac83085811e3e56344c88fac827f117482c406d80da03944d0406d884a03ac2d2971680a34c2428a814522b203ac98484ed20b2416c1fe958d00a213bc267889b266603f478f803b027e0ea400180d3096e415c0338843074e40fc18f813900d904fe8308fad036a4152077c0d729d903ae48e80eb01de396c06080cd0e110476230905a81df03ac2f584e9023a05140d885b7138e167c76380c720b503ae82e80eb1cb64ccc2f58fad1e3e03bc09f903f028213a427f905900a20ffca798233045e40ac1388ff489ff17ac7d680ef023a037409f903f028213a40a284670d42016ca798223046e278483140eb827e40fc82e81410bd613a408e81450c0e416427886a12aee51e40758f1f09fe0c7ca794607827e40fc82e814107fe00e4028860723b21f442f58fad27724ccc78f4607827e0c7a2f5d58d023916de01091590ef913a608e93331e3e3eb40ba9001036303744ca413f827e3b1c08e83a720aa06c4212d58d1f5904fe08e80d7138e26544d093331cb6417c2cf859d1e3e416c82e84310276104c2b696131f59047608e85fd1faa04fc48e8607256904fe08e9455084a4164233842520b213a482e86a11faa0474389868700b651e409f44e9884a4164a928fad1faa06642338ec6884b247408e947920ba0ffc7ea8051023a1c4c3439455027f3c7c09f905c863f40fc1178424827f3f5401d813f246240fc7ea813f03aa17ac2ad411d9faa1c4c34384cf09d213c482e9059027e01441ff93331e3e00ec08e87491cb60c7c9f98620884b16dc7fa431fa0ba0ffc0288fd5027e15ec95a858920be193423087531d8e109421e957320ae1efc422831e8c9b4ad4230864c8ea740fc78f803b20ba1d4c8319695046e4e1a3a4c4e920ba13c482c8fd50e261a1c3a492b50b12118482f8ec72b5206647d64749a0ba0ffc7ea813f099e21c2374c5311f5904762748fd5023a4ad48bb86079f5a0664374411d8d0e133c27484f120b241741ff9333028e1c5430385490239181e78f8fd520ba417c2c48607246d1c4e06880c30e13416c374c4611d8d1a1e99986868d9b1cec17c80968d431024332c45920b519367638fd5207e06644188a1b1f5a03eca88905d1faa000c04780390466))) (q (ReplayFast.packedGroup 6 0xb7c1e1855705920af425f823b26660144054806704062a243489627151d019e74d83932311014699982c9075608ec2d487610752000403680510ad6019a028c00105920eac1d4856b0ec202440c7817b115e5ab40284091a0de427c59b89e911c101b616483ab04761a8c2ec406780ce27642a94069864a405a033cc0306f62efa028cfb71f4a1cfc7de40499a3605ec7a5401f938e007a011c4630839007e83b8d4701ae14dca53400f82e25942005c00f000206c47ea4001801e0004005801f1d8e031c06080c520b6396c81580230b3e01a422084c68047037c00fc9c7001e396c065902b019a416c0288f7508c241841d48130801f000482e800f00ce416c2c09061081215ec0288f7500163c7c076812f009a008c26784d90a0a4164024810702120be404b806d207e1d84048801f21f101b6007800100ce4ad42bd80511eea002c78f80ed025e0124083905d20b61604830806d0ef902460008333045208cc3b0901320560b2449e4049800241740288f750046136482c800f00ce416c2c090610812002c78f812f007601343e891d9009240fc48a8229046608dc7fa90132056418c0f18f5d08ca09cc14d8666809301447ba804d00163c7c01d812f00024174033905b08121f448ec802309b24164267800f256a0eac0018235044e0122011c00120ba003c033905b0b02418420492b500463b1c2bd80511eea002c78f80ed025e013407580910f961f543eb885f1b9e143c0db833b271d02460288f75009a002c78f812f01da000482e800f0af6019c82d84090b02418407592b500463b1c083810905f2025c39d850f10da1f5c6e781b7066a4e3a033c02300a2000482e8f750122416426c800b1e3e034441880e52cea003c2bd80ed025e0134075809320ae019c426884b223621b408381090d9a143a075c03b270e1cec1fb40918046014404840d18046000482e805107fe4164048c4592ce9008e007800120ba008c830858120b602441ff813e8123000482e800f004641842c0905b0afa417c2c18fd500a2135c2bd8f7508ba118c82c84f901220f9c1f080670bbe0ee482b843d08da523c2e48677026a3eb2048c00100a2008c26b905d1eea002c78f80ed025e00ec026884d1096446c43681070212143c048903f067e1e8a049c41702f1008e000905d0046102408e4023801e0004233905908c2416c95a877d0a62035c000905d00a23dd426c800b1e3e04bc01d804d1f5a024c72d8023030a022420d80ef20c602f401580d10f46212c10c80eb07cd0346068831e830b002c78f80511eea05e4076812f009a05c4a79417984460c7c0a8805281df0a140288f7500163c7c076812f0076013420d9063089240ac1d582a705460c7c3d09054804701447ba800b1e3e04bc82b842f0825003e000905d00a23dd401184d709b241640778467001d03be000905d00a23dd426c90590d42135a007c00f0046133c000805109ae13a4763905d1eea136482c800b1e3e04bc077903f122a3fd40d58fad0a622fa4b56868904de44ac46840ef80a203bc7ba4023801e01447ba802301223b1c41880ef836e03ba048c00b062a271c04880d717d21664b6b406da02a14c4036409180a202447ba4023801e008c000905d00a23dd40058f1f025e00ec0268621207e000482e80511eea002c78f812f0a1a21b443787d72236373c19a95d88047000482e80511eea002c78f80ed025e1024202840d07fe134c82d905720c6416401188f1207e05e409187d92236061493a8f3a830b548c6ec843d17d105e60288f75064a07a48094091a0c20e9c098400f801e0242077c3a720a90246000905d00a23dd40058f1f01da04bc91b81070812101420683ff09a61f2c82d905720c641642e687d708b6373c0f4901306520c9482a903f083a23c4418400f800241740288f7500163c7c076804d09ae136482c800f2a421992007c0511eea002c78f80ed025e041c3ea885f0002417426c905909ae133c03585130e76003c7ea8091207e5a5411982292056404c49e879b05361af2048c2230122418c068c235075640aa048c15100a23dd40058f1f01da04bc478841520b6119c0398ec71cb606ac0c282ae801f0724000905d00a23dd426c905909ae119c418400181a200047ea81b10af601447ba800b1e3e04bc01d804d1062065c0d083151f5a415448b8003001e48c40008fd500a23dd4048905b0346418441883fd09e5003e113822d2026372c7fa400181a215ec0288f7500163c7c097803b009a054c2d3859d0b46416c830905f2cea06bc0dd80d71f5a415435f89c7122e0ac472d8be90006404c06684310002089c94e905707fa102c82c906324a2175c81f800f1fe9007e192801e81a3034483080511eea03bc0d18fd481df03bc06880df80a259d2068c0df20b601447ba800b1e3e03b409780d1035a100c0a986bf29be3b1c72d818502f1100e0d680d101be416c0288f7500163c7c076812f00763f5441895af062a000c233810720b21f444498227045a34620d6c0511eea3eb40d681971fa906b67d680d101be416c0288f7500163c7c076812f009a06ac0d68ec720aa53c41d483a71cb640042338003207e033482c82332d0d03460288f7501a2054c20c8fad0356100a20cc0d102a6002ca6f8e5b0a62417c5f480511eea002c78f80ed025e041c3e8884701be) (q (ReplayFast.packedGroup 6 0x6bc1118a710abe23a447380870e320894282853d0dee4b4c2c78591045a09269b98a6a845b1bdc46a88d310c246fc987848884475b3453b90ef004206bc043817914fe153c537930f1182429c1114225a1de008404381af0dee05e453f8719044a428cb66853d14ee335cb7090bb0c1223242c0899a844b43bc0108087035e1bdc39d817914fe29c4282855f196a5aec29f8a75236e29ba0d7ca7d0aae15440d7945f14f106be0bc8a7f0042428c538855f010e1414b5d92c114e9021e3c68087217229f2043c17914fe08948518a710e4615940438a790b2e235c46a88d311b2429c42b8863245646fc44190ef004206bc537847f0a7e456c2c786d90a0608b20d7c2250f1a021c53c90ef0a6614e4383817914fe428c538859711ae223433681af035a29d447b9319099a0f0cac585c714ee17fc39786a32cba274c2168459146e114a043d0ef2d66008411290a314e229bc29f8a6b010e26ca112c78d02f229fc29e90b914fa089434e85490042153c5378675047629c4391855f05be55145358a750dfa46ca11dc7070ae61cc46558a570a2e3b9468e8cf913a618c45344225a1de1e3485c8a7d14f205e453f853d0042153c537847f044a235c46a88d311b2429c42b8863245646fc4418b4122b61b5436c8563045a10342c7422d82f229fc5a0868f01e608d423f88e711d2158c33785930ca23c6c535839726fd0896010817914fe50fc53896cd14ee088e45b8b8283d3195405441b19a5224120c6c72f085905e65358b57115229dc0d88a790f0a401c1c9878d031a18240bc8a6c83633e84538928914d61e3409090ef004214142bb96eb0ac23e2ca8e9098835f1bf437b8a750f1a06b61eb85290c1d063653f818d222229da0c6ca6b14fe1e34861839d14fa1bdc0c696350666024a0c6c39d1a7210d20c2c69d0ee506061a682df076e024c00c852b25120a141d1898505da052c1b9915921bd05e617582510d2a08449458a53244503b60768a2482e31bac67a416d8ed2374a0a2c16d1c7904fe0c08f4c808f0d340234139803e396209ac46b053d04c637d8304823b1be466540fd8066268a075c0d70215037e1ff892081a31a6c61340c18cda0892049c3af00020ec2048c25b077901462c28c74808f0b7c023402f900a3afa00dc5270a52014a000c3a9003647dc017805101c60eac8aa930100022a2c0488b2b074205c4054821d04d22a3c16f8203224e0982000c01b00a20eac1d4800125fa05c409a80968003024c0718051294e006c1d583a900020c4c18b82710dde2fa429887988003006c000802f17ca2f045b7837b16cd024e00d80510752038c0ed814501821b9c04940c18752006c1b8809100a20eac07181db294e030408e809728a103061d4801b028a0eac18b86ef0125024600d805107520eac07181db028a529c000802f17ca0244084926d01a1006e86180c1026a0ea4595801b01d60004017805107560b248708da527364894068d04101a20bfc79240c1803603ac017805107560ea406082c905f2000411d836501a3038c8208f7b202e04cc1148343103e446c61294a71e49030600d8001005e042200dc0eb0002014407183ab0752529c00d82c906ca037c79280d10d7e063406091430a6203f200dd0c301c60144a5380eb000200bc1d583a9130a0b248bd90e104d204c400d91430272301c1be8b7082730e6458a837d1a2504d61d484bc82132a045358379152103f683792391e620bfc82440ef8f6e2baa017c02f029601449b24091875247dc16490fe805f0eac1d480fd005e2cac034855305923692034d58d01dd00be16490c301fa0eac1d490410016042407e8091075204d4017901700d208449c99197037d00be9e28da51ff200bc0ee92e528263dec9da8d64826b024408480fd07520bac09a8179027208249e28da51ff200bc0ee92e51ef604fc3e887fb282504e617f8139202e01a411482112b1a4e4c7d9892b0fa620941a38017232e2e9a0bcd1f721fe01a42bc9392827f0bfc15e892b184a41941bd882d05be39145d5413581fa0eac1d48134821303f41d583a90212430c0058a07026b08ec0c58068821303f41d583a9208103f607183ab075204241648135001604fcac692e5005203f405e836f201e3e9475f835b052204b209fc3a9075604241648135027d05c697f811d8e5a047451f413f9f2e3db209acda521fe2cac8fb8395162d04c60e886eb0dde047633c875a82130b24048810905fe002a084c32106460eac1d48107130a2cac6898da507262c0c1b8958d1ec1041e1c483930259024604880eb80a2038c4d0409187523c9477683ab055101b61cc8393180901a60348f7a80a30ea4028806d2736075c08880e3059200a405e84f51d0901b645e82d9092a04241e883d50756041c588806d0aae014416483a9057a0b7c2a48001091e02445f496ad01d50246048951f1e7e1abc909410985b212542908b8c820f0b6424a852103ae038c1248b8c80db0b641d484950a4201b48bd40ef86de0bd497240eb8ece037e7d981731e49034673081891e49033618083070312397c70481b91c510306138831281271e5c74240918152361c1c98a8080a3152404880510a310246071806501b101460eb83ab00ae1484028831700db15248da405181c6075c12483ab00ae14843b08417081e0f441d484bd10ba) (ReplayFast.packedGroup 6 0x4015821d01ba5ab4a6f82b905b601243bf848a80930e9c015821d2d5a537c06e806305720b6c344855900924e6c000824500e60b3c2ce806f07a6389c8b586050ad6081c8b2821906ca07d40058ea9091d0b6e3449652859f1a247b485a8857300ac10e94df2d5a091416d421d843a0004129421d809200ac9cd83a705720874ac682cf26920c7c066c36501990c7e167831d80020292167c2b9048a00ac9cd83a700020b3c18f806906390c7e2cf9158863b4dc4298911303622b2a167c02b2b1a091410e939b074e000485c82cf040609e470b93c52bde39240348bb30a623c6472e42cf891e01a65958dbe809300ac4e3821d0d7d00ae03489c700d2091403983a7000200ac0248809063d0ad62aa9622809300041d3804905660ad487082cf0015012603480dd00920914039800121ba0d5c316947a859f1d9c69a9008805701a406e80490efe23c41228073202a0ae431b8549040e00ac70e42b9848a0d5a024c2b500d20ae4122901500020b3c06e9015074e4384005848f063a1f84024431fabde341218ec48f1e5605cc68d42cf81ba0eec16d80af005204440ba42b980d2405400082b90da2122c16782432e4d0ae603490150a564eaa034c069056a0e9c00080f9001609e442893c520120ae406b919e80d30ae406b824506ae087415a83a70002002c18e80691d090c7680482791c2e4f14af78767051d0ae61228357043a0ad41d3800100a60ae418e800b1c2e4384af787671d410c769238db928dd0ae60008278848b0ae415a82448573002c11e9301048602041d38c8300025ab4a9a89c70ab2097412c831c848b0d4c11e83a700020ae4870824529e2002c18ed19f20110ae66418356856b42e41ab85572601094e70b96e711e25832122c3a70002090c11e82b522c9087600083a710a1079e10c865915a1062600083a71656086410e82630572035c1f5805282d7433cb5640a5814a0116299804b02d6011412e96a1289209e425981890b460edc641874f27a61d5474041898a76012ca24827903120da49e481e72db906260b580450a760974b508fff0a4e0db44b8874f076e569453d416b83120974a24827903ce0db41d3825d289209e40c481e706e605ac2d582151116402c0104189808a09140c483b6848b09e459584bd22f636fc122965a831305ac022825d03a229ec1b9416b808a05ac3b08279289209740c481e718ad06260b580450ec209e4a2482af008a06240f3825d06e645dc10b92430f91062612e944904f2079c1b980452d423ffc70b854923ca012c2fd896f12e105aea248279048a107c12e96a10c86011402593c902d5012e022901b008a0d3417687150096094c3ae404b808a434413c834d04020974b5094490e5e43bc8aa864321a61d82022c04b0312261412e80450dde0dcc1b683b7029614cc1dd8a7a8313097402286ef06e6012c3868188862b433423b418984ba011437783732482012c1db86bf2d423ffc70b818908ee471c866418984ba0114377837300960edc13c9449063a490435f8003063e002c19282af2d423ffc70b818906024cb48e388dd12dd062613c9449063a0974b508fff1e020c8c18a8fc703123caa192c25d008a09e4a24831d2d42385c12287fd186e57944b7431f9caa403c18f8305992a3afa022c9e5008a012c12e944904f21c34a018373040e1bac0428456808b09e4a248e1704ba5a840258985063a142431f8045209a0c1418fc00b1caa062478b404584f2512412e804b130a0c747ff804500962614a248f0104ba3ffcb5082af04f20c7470b8509062a0c7c191c7750406352c5d694ad1742359c57e431f8096261413c94491c2e0974b50831d0a123c0418f8c0f12ca0c861be800a863f012c4c282792892385c12e96a1063a142431f800b1cde062479a4315810e0c1402283151b4501161cd8044862b48940548307151e2bac6b38adc860f0ce45488a932bbe2a22182cf1d29361dd2025c25d289209e40f3836d06e645dc1d39241060a012cb848ccc860b09e4a248e1704ba3ffcb5082af1906079c1b9888b060a45dc39c8307078a13e42598532860f0abc13c94491c2e09747ff96a11906079c1b6837311160c1439c9241074e45dc66697092db607ec045430583ce49049e2850906021cdc4b7815526ea176450e87c70a920aea180c7fd078a1762025c71513a6403404c804a85634a4486a80831dd50abe70b91a4834758e44ce8e710346111207cc5fb248e03e41b741698dc21f740b489cc855315240ae42a385be0ed214fc6dd15690a6e4c2829185fe021a13dc0f7205a276a0a6c14b00024e6ca6f96ad014a16740bc411f8a56270c25484a700490156295827b0a4614f41a285b30952129c08f87070cee4ab4a87805527c9047e1a78707099205344ea84a5211a047a13dcbbd0a4614f49f28b110c7a0a44167814b04f60eda148c52b0ba909ee29e8523177a4f9458886c70baa038c0a5862a84c3034c0658e6484b718042df424996121a04213422d8e32099cb5a42258b16561a111d43b152506be1c582eb0e4a29720bcc71525de1c540bc825b021a13220bcc68904f609fc10080ad07bd021e04381af0dee43bc010822514f2088c8518a7102f223544698861237e44d498785ff23a629ba0bcc17914fe43bc0108223214629c42af8248844705e453f90ef0042))))) (q (q (q (ReplayFast.packedGroup 6 0xfda277c6d1155e290c54144eda94e03662d180d889d300ac007406b80d60bfc731850b0ab501de0dc80768223458408844e7829e1c3a029c42102aa014a272c3eb05d616c226bc2ed13e90d168618344860f430c18344d3a1861d9a084d0c30211131e8618a12897f430c72544b7a1862ffa259d0c30d2512a6861925a894f430c8fa4231a18608c2252d0c32111123e8619008891b430c5e8448ba1862d92244d0c316f90b5e86182d68907430c3454477a18616b2235d0c31889119e8618a4488c7430c524445da186248a22dd0c315d1115e8618cb888a7430c6354449a1863222223d0c3188111168618ca08883430c548443da1862b0221ad0c3154510c68618ade885f430c5594427a1862b92212d0c3124910768618baa8833430c5764415a1863312209d0c31805103e8618b608813430c6684405a1863212201d0c316b90fde8618c6e87e3430c66743eba18630f21f0d0c317090f5e8618c148427430c63e41b5a1862b5a0cdc40b081a41ea04fc19b0426027c65581268337066c1eb81a9036a3e3a1ebcfcf033a3e9a109c213013e0f849a483d687c3084c4e383e107cf0b2442843e18426271c04f93330d8a044c1f08d210426027c13480bd005234a452b812a87c3430c0549225010e2704134925b02123cfc672922d1e85066e8298fab03363f4a1ebc579024e04aca2a8ae3005227c41d643d5a186001c725853f053d0f4e0a5912f26ca5a8207cc14b01f10f461098a3705010f16292852100ad0f0693e88c1214e165c2de8bdc877b153c12443b98d3e18ac16886ca87630fc401a43afa206269a1d5c34b17ea14ea1d4c6ef0e9e0c5a1d0c96709910ac680e85770e660ac21cac82f024215840ad81cb126903f639780fc86e30e8c04941ad8a9e06b2186c5430946021c2a1853f0a7a0d64541853912621a2490e815902ae157418682e505e2091c5fa86a715250c3690e855d0a720d644338a93045a2a3c985902d089e58041868efa86df150c3bb425b8e42096a082c71b02090a7634f829c86b71a3c66a86b2820b1824082434f82b2561a098c861102a50ecb0c81308697274c29d434597fe333a1a1c34316163faa1a1c1bb03523d4210bd58d27ba085a19fc5ff0c26217414b433586be205c6724329879a00d2191c44724b905260aa87571bcd03d607a8148801b0034a15431b872e0e445da40b3a5ca02ca187c7191146227c43090a70e8215f4b5a4303a3e60ac67d086a72dd6330415882d588e62e444c4414587460512132c6ab04c90a5e0458bed02ae517c5f8415782ae022c4f58bec8117094c5f0808b17e60c0c8f98b0d061e2f5c54e8561052e42641ce850517720b545f7430f81163e845f942d5a1724cd416a4303811615dc5f942d597e22294b4d8b68852f094c5f0808b17e61ab48fb8beb052e2fbc31f8609213614147d08bd6852f022c2348bf284a7022c5f9856b28a2022c5f9854d17e20e740abcbb900160dec544408b81161a3c38a8a89052e2fc445285c117720bb40ab86f717de295c5eb90ef04a615945f088d90396150c44185911a0643441568501179204340fd91a70a9e239214bd0b917de2a242ab8be10ac65ad446c88830d0a5cd45e4408b95120a5c5f08b6901162fc485c86408117158c347866d0dfe0df4a2e89ab0e42022c5eb429796d20a5c46991bf1512430c4c68bf0852f165c4dc8bd682af055c46090a7267e2c34129829717c214746778bee852f4cfcb578b0c84a72f5c877943f17c1055eb70854321de2f820a8c55f0a0a2dda045d6cd17d502260a1808b01120b7c86f81510696055a044c1430116270c04482ed05be1b4404090df06e6094c14b87df0f9214c40a182ed0e2a1bcc2f696f0852f050c0458d3b05da0b7c86f83730da21c54322841b082a13149d293330de61ce429884f884a7050c16f86d10cee4a54319408982860b7c86f839d227d0206044808104a6338a045c2ed02860b7c368808b029e12d469d87150a66259c8778de684a7014c31a89dc81170b7c8b88d3b05da050c86f83730da21c5418b831b19c6055402982530576259c2759469210e4ea40ff83c10115068e0bf81a284a7050c16f90df23a21454176831702aa34ec2a382d4847b14c4806418986960d24029414385da09741b9814312fa26d410080e1093e4eda0a1c34b01260624131865f06d60d2c4c28143029637b20c4c34b130a052c14b83b682a30bb41b991770286261209dc46108ba13e207cc14f0f91032e06e8bcc801f00040ec83a7001e48940f880cb074e00040a88263064634540c48356801f002c1d381d90002003c065808701f23c941818ff904860ca403440cb96564c7417680a904d2477c8cf400f82a200040ec83a7047a0d2424a83f9069a0be4001857b06660ca41298e6104f22c84065830f040a3c9409d93c310de14848358335067e3dec1438fb329ce4e24007433f8242143219aca93151e254c544413b827604bc8358f7b0a364c22194c9c709b602a4764919e847b0ca44e384db0152467c11e8ec88653214413c8e17190602a49e28f03233d0c9679283031ff107c66c081f08647098cb0a431f8566467c05440bb817637b216dc62b0da10b3e4e38dec8573295c39687c8848b4ccc080402b82a200aa10ec9e5198224020fac5871ccd018e11980d32a41012632d91fe8057) (q (ReplayFast.packedGroup 6 0x2c7a881871f1105ee25e9395074e1afc4c593c522f1012e02580a529e20edc9ca9177201905be1c986730396150c0b7800b06fa1e3438a939514520bb40ac8cbb0e7a232446091e70fca0704aee82ef269e331a0b7c54303960e4c34888b12d920dbc46a88d90dea1b6437f86fd0d6248ac3f5878d1ace0abc51482ed05de4d3c656413982ae041c036839300f6097420488b111ae23648f38883032a28a422b95dd082a04e433985632e6a27fc229413980f606549ca815905f201b4083839302ae102445888d90fd623548f6922b0e4a118c23382c1057e1a4415e817b02de0c842b3813905de1b8c090941b09c628d40e383ff051a3c6c1974321a72a012ca788217842e40320cac157081201ec15e90ef032905be2b289b905dd04e61c9855d0ace152417781210f520a340e381c502b205bc09c417b839202940eb85670a9204a400582ef0242506c0bd8f88832b19cc04b80a5137d055e808807a80db01ec0839011082601b460283210f1a4e54514816302ae135c37e87172d06234c8df873d1286150c5e78c190ce501ee083807b13b20e8c0ca83290826130c602432982b609443488061117e42a420488cd06f6128c486927f0f1a151465d893118d906562238c43177e0ca445888d91106158c2a1973520de153c008407b857a065414c88bd0ce6150c1e0840f11821cf403d440f832a22f433981cb020e0a645df83930fca3e84177941903810f060ca836386421e32157c39302421584b9287a885330dec0054195820e1a44223841304a20e340ad8061105e1fac14c8673039606540e0c1210ac2070214cc25100c220ac91582eb071a0a6414687a903290a661288061105a45441c682990422105489092a50aba20a417741959f420bba083c40f057a041c1b188bd240e0e7433980970f1a43841578543039645b41be81590329041e589840f025a0dec3368977020e0bac85496ef119a1bfc37e890d0f1a2d342a28931166501ee617868325664b4410289310876097c444878700f50dd61d2800280db223c0368b6286c72d8c20786b916250bbe55f832905de098c59e42ef88920bbc46090eb06c6307485396af07810bbe224854306ea30741c682ef12ba1e321bac44906ea45b43c643758892150c1ba436f8ac64c42131c36f04c60f068088c8a84c70f04131836e87830e6c1b7426384c61aac22489e7097a1db43c68fe30cea0df45fe83c10ee90dbe60e848d0ce627ec3b68bdd089219d41bd8703215223341b7448d983a123459c8c8a891b11244628329a1de19ca02cc6890f9a1484292921d23b601642cd96ff2ca658440b18328878b0f141ef43758e7a28a463d42ef8892150c1bd873d270a31ec498876c816b0bc417780b5077e1e420cdd17706ea45d206fccbd0336037c8454451916a3eea1ebc3b30d7e467a1c3c121024e3dea19dca9d0a0a158484c431b873a45ea133d1db0a9e10b44b889cb2b06097c482422384462baa112c1812d7906c630081b081eb106430080f50d5625fc55a81b19066461c62540f58c021a34549834d08321bf40548885251608440f78891112e262c74590cb0f562a9462f82e504a2226439386da81c72a4c5528aeb05d60e1c23e882b2642419202acbb500230f5c07a8c170e4a038c60686fd002243bc605868f0ce201540df96cd0eda50fc4d58267152901561eb80f5182e1c940718c0d0dfa00448778c0b0d1e1ab42ef860100aa1db42ca8cb511ae14f4431853909fa05641124055899e428c29e873d090223243ce8c348023015460981b1050a00448778c0a802303d460b839707ae038c60686710dfa1c944d495d70ac6235446c920323da21843f5853d214614e43b681590a0a44d40908af3023a186430d81c709c2030c4a08010836303d460b839707ae015460980e3181a1bf4392812d0746468c46b88d523ce2184af681bf01260ccc3a185ff26ee1db4a2a8b9c80ab304407a8c1700aa575c9b98c0b0aba126429585ae80ab038c60683d711a646fc39e805508a2302a071c0e3182606c4608869d13dd06c619d90ef0636038c6098705091a1db43988a2f19563acc0d8448d981606fc07a8c170d5a0c6c683859511aa48ac57d89bd02590cee0718c130d462bec653431b81c6304c79b80f5182e0cac0df41318dee1c94b648a1912aa0d6c2df833b0261038e071885d0bfe0c6c07a8c1707ae1bdc39289a9135a0cacb6981bf025a188c608866d2d9228644aa835b0b7e0afc098c1410b0e1bc2071c0f5182e0f5c37b872516e604c4608866d0d1e0c6c07192d4863703d418d8c16826304c4ba08c0a82631a0c5b98711097204c446a848c89732dcc07183d6891b03d4aeb8c1686575b4c42e8e9d0259099e1eb86fd06fa2dcc46991bf2dc214f4195826718250fde388813086571cbc1eb832b1e6e302c60685430e7903d607a900718260fdc3b685050ac215ec2bb8bb5024214ec54a85fd03963e1446e870a88a3150c54a43f787ee401c60943f7ab8a3044ac4853d0aea1cd41eb86f72dc223248f38bb525c604b4b5c8d0a81eb22f460540e386fa2a52041c4ed0106052c07181d90a5d038e27680dd0976038c79384ed0e961bbc25d80f50a4612d425c80e301ca1cb406e81c90a72056436884511b3a1db427783f71e963e24090820287ef0fdc5e3958718b90fde2a1848d2b0e) (ReplayFast.packedGroup 6 0x4c0d980cf1ef503c614282b0819f0de40938086816f17fc300885d0369017602e89ed008f4a2416f83a30766024c80a8046814f06040f4405d8a46047c5de4059899e04842f140138416004c5528059153e01749448aa080bb004c552817b00ba1584282871d00b22a7c0098aa5086a19d4987853f119634ac44185ff0aee14ec2c7847905c61b4202ec013030e2a9202cc013154a029c2bb8059041a1cd465586f3069645ac14182f680b3004c552857700b22a84267833a80b3004c8038aa48027004c550843500ba2a5498788c1214e158c0ef801380ba004c0538059041a220411d405980261a7405b88c1214e01643c2855f03e21e2a05bc43500ba2a540098c4b13de2a6a02ed6b30025016600980a70e2e1c8c390820d037e145c62d4013953e004c02c8aa080270174009805480bb10d405b847f0a7e3c4202cc059153601740df87210d1e10d433680a7035a2a54067820d0a2e1cc43ac89990bfe1bfc0fe40cf886a14fc23f868f0cda23d4479855f287e32d4681842b07ba183446a86d90dfe07240678863057a48ac04380f1069a371c1d693611501017602c8a9b0d1e10d405392df0e5e189454a937708fe14fc106855f0e4630841ee4059886a1bf402c81bf2d9a1a8c397820d04ce32d429f8a9480b310d40d8860100aa27ec0548d671501004e38c84350dee047446a88d310c246fc009927f2716242454d40138e32047407c805902a2004c8ed80ff00b9004e38c811d01f22a7c02c8151010e0b7c46991bf11aa2184085801282a3029c21a828312622a6c4bc934f037d03e646991bf086a1bdcb3d810501f20a0c043411d823a2a7c52f96b4823b1cec32a854f243a428c2ae921b0455004e54d8bd50bfe004a085c689014e10d439e853d23b6487413d83a081f310d4082866d010e24c40f68a9a80bb1a240438105153e0b7c92f4059953e10d437b820d0a0a15ec38c87850e7646dc2a78655153602a434b87f711aa21843a2811d066606fc34c89f700b2021c855810880b30a0c0f2831704ee080407c849f27f500260048007020a021c2aa805905ba0b641e240598aaa05e42aa921d0b3a0162004cba5000f1cec0ab800721de0f52003c15702a21bdc39d96e1032a2a4c463886124562a9417581f100ba1c7c46491e7053e0414043800901520e8cb5c80072d9a0e1c10640098dee1cecb7088c710c212940438715050a0b24b698ad901de12048f89445067a33ec23e83c3078e000c199850103de002437784cb16ea0edc8b280bf2a7e042c89785a524f5065646090a70d1e1c646c0918282af055c0a886f7094a04140438a83067e06541cf80a90d2207f4105d0ef004107f65a8915a832b22f42bc8021041a14fc38e828882af041404390ef0042055c0c3cfa10419055e2678121153a049c96141518e7612fc3538105010e054410292d10d0607f41e7896d0f0e1e4a0a8c105070620dc3fc873b097e110438f842f094a021c0da84c70c2605443778571004211fc0ab8431030e228c35986910aee4b8c054418780422184380816fad9a08320abc47f0d1a20cc45088a3272e4c4a0a8c1b50c261c7c38a8cfb114643bc8868021106610c2003c00715c10416082815706f206fc0b7846b030e2a5405bc1512d9a02da0a8d0ef004214fc0a8418782ae0de408281bf02de11ac39d96cd087246dc90d95df153505be37d816f02f7124402a416f8e6615c4b668021041a456c282847f0a7e15848914157820a10c421a8157070a05bc235839f088202a42dc825110565064030416f8e7608c20abc10508621cec8fb84be820b0be40c382f90bbe041403c846b0df64af410489870152084408441058df619b408281952c9e22cc8df97030ee104160b7837911ea23cc33682f90df611ac0bd8187257a041414582bd015209640ab419585f2061e19c810882f719b43b2871b0c121a3437d817a82df0de447a88f30cda1d9438d86090d1a1bec1c2816f08d605ee46f880709f616fc1ad895514322354113858701a60d0417d84d122bd05be1c2839f15021d8c0544157a57a0824b0a4079886218240b780a902ae10d4304933f07361aac32b80870cd201e445c943b088101e68f388632caa58cc10482bd00f105be6b3844082af005c220400786b219b434787190dee005c39d87850d5a23b44778a8b0c12055c0b786b50b7e44f44bd830f0212001c619899319f6094a0b7c6f710c2593c19987190c123d4c0a0868f22c6592c1ff9655045219b4105881101a60d6c0b0c3850125055e46a839111bd04e6b698f3710ba02a474e8ada820f0d7c4698379274645a4864406d918243ac464885702c2478c4058436809701b4025878d0152116c54786ff020e43bc339853f0c9e40445754107857a09740368ab11ffe53c44f386892bee4f140f7804b0f1a116c37f80a9151e041c29e824915aa22143518adc820f2a3c22d8b6b15d60e7418f404b80da2a3c15e806d009602a425e8385240e2bac45888d3237e235c8f38a2904ba041c339845b15aa57746258add13fe2ac2083d20715d60b0425e8385272a056451482f906b222c446a88d311b248ac8df87eb0e4a15742bd845b15aa49fc1bf87ff0fde041cac3856d05dd041e0ea8117027a071c146832e80db04e41b1807b02ae041c036813902de0af402585670a920bbc093812102f6))) (q (ReplayFast.packedGroup 6 0x1a0c036c3f71525019e07880470832004c043957f118e2184111806381e2011c54990ef008e03c400983890242018c033807115ce01b480d9351012501b602380f100421064336812100260e2439582eb010e12a437f835f2afe128c40b80a9259a1ea419682c902b2476c1148003156a11dc23f806c80e3004c1c4812100ce018c078867d0546022c1d140678e56004c17580f1008e1064199834d065a251404340638242004c1c4804701e2133c9c98063069a0e9c2548f6e80c7019c877930122aa000402380f1002601c489786d30a72001426793930392048449680031e8a3db467f8eed12be057c0314071a2aa00040e481210042011c07884cf0126385c1d189ed12fe2b9c55a95a508fe33fa033c0010392048400983890e560bac8778021008e03c40ac937122d607043f487e72456432c3d4832d06c222641048333095202a401a8029013202540248070808f031c0338441014e011c0da96d310ba3cdc06780a8808f029c17c80670882004c02384272d1223643f588d52456235c43191e707160bac212845d018e1cec391866b015610c412d80b709fa577446782bd044e22b406980a904120ff440882590d560adc08d80b1065a159478d81c48157019c0098441008e109cb4488d5014e48ac46b8863018e1a8c4558021015602a464f820908725874693842e8157029c06380670026110402384272d12235445580210abe1a8c39785df0cd616d41a6871505f247b446b886307160bac212845d0e460a1412893b32e7603f475b838311f60af415f82c1106e20fc055842f1682108c2ff86150ebe48fc1f1850102361382055c6891ffe1f340558034814f021c03384410026029c054957b02b2476c06240cf9d3a10c2062c01300ce110404380a7015255ec02384272d1223643f588d710c62354347842f2456110487781590152004c17580f1099e008429d80f307461e9c15740a780ce11040098047084e5a2446c87eb11aa48ac46b88630d1e0e2c175842508ba1c8c14282c904b21aac2b28121193e0cb4104897f13f20cdc024842f0d0602c4a9f81b5038a071c0e481590a765cf423080211bde2d040798615064d011e063867d05be5cfc023808b84b227e2033c72301e2004c033808b010e042417486ff03e2571a045c067018e004c06280a7151a24c404582930dfa008465a89fb061a02a2062c0c7069a019c39180f11506033c33a8a8d0d1e07c48c288d711a6218c8df90ef11fe0084625808a806b00d408687b880cf031c0098c99010e0e2c39180670d1203148c288d32196476c2a78159113202a4164935f22ca05e405682010035031606380131932021c03380a7027203141498020818b004c1c587230abe1e2c46990cb23b605644fd835c80cf031c0098c99010e0d341c58723019e1b7c03388ab1e6e1cbc010855f0f16234c8df80c524b22b4a062c38b05d61c8c2af878b11aa48ac59788d3237e235c431888d1932021c38a87690d1e031447c8aab0b6a1bf439e84ad02da14f4257853902b222fc12b82550f3e1fd442080f90b7e0784b0140f98c2a185c1e4889d0b9503163478b4108fe14fc2ff8ff107b9019e06380131932021c062822101520d3407884cf024e0e8c03340c58026326404382c9050a031c1a6838b05d61cec39184cf024e15949b9812111aa236491587eb193e0cb41148de10242133c00183b71dda072404181c512be03140a082c2819f060407c9727075e02a2063c0cf020e03c406383a30231033e009810701520e3c3918697230603c425f80c711ae454412884cf057a0b7c0008295164202c43368789019e0e8c2b2856911b50466049800f0765031e01080c70abe1c8c009810701520e3c34b918311a603c426784bf07462c841af8087024e3dec0908a8f061a4272063c0210e46004c08380a9071e1a5c8c188d90fd6235491588d301e2133c35682df023a0d7c04381270746031c00985050a0e140c547891f12360bac090832d1ec632fc15740c78026041c054838f0e461a5c8c188d3023a0d7c010855f11b21fac46a886123da094408f88bf048e1b5c54788ed11de1b6426f84dd1ea61d1408c8401046e07343d88475018e070a08fc013020e02a41c787230d2e460c469811d06be021c0ac8a03020e03c400980a9071e1c8c34b918311a6047401091bf023e074c56a411fa61e476c14f410781e212fc6c082590e4603c400981570042157c3c5810711aa234c043922b237e5b4c08f8b2102a2005c56a873d13f60f5208fc02104b20b2407880130d3e5a844e397110412327c547930f023d055e6c080130aca041c04381570d3e25a40eb844a82af004c6c08565020e021cb6987230f16234c8df825901e22c840a8801715aa1cf429e90ec82a32a3c14b86e503f21a24003411f98620a7a03cc07908b5047607884be82171be4301893281f31cbc02e40f1899e004c07880f9021643f453380a9010e0e34ae884408217042c45e8020821703e422080f901e2042c1cf8a8f0a0a15dc433860b0a7a249a085c0f101f2004c05484a3010e19b4547830d0e3a141419f8d2a81f30ac41cf88bd0042158409080130712133c2bb920d2dd503c6078842713da0ac2078c0f1015227b410180f101520e7c45e80210ac243f426780130712048407c8775066a021c09385771ef103e61cf88bd21fa) (q (ReplayFast.packedGroup 6 0x2c0738ccd026a016c748808f01461efc3e1921f10761fbc0ea857b011a078c7b08229247e0fe402b83a306b20104776814f0942117c027408d807a09cc1358667000204245cc8f51022200f41388e2d019209cc16e82c9199a04d4748808f0146487c3f781d50f8620ec3df805b0072002c073808d247e0fe402b83a306b20104776814f08be1282046c23704523e341528f60809f0fe422c84ab1efe10fc1fd8f7c808736bc7c0403d8222042400583a500020b6416f811906b2262c021805b009e023409e80c3007a029c1488f0a814f4ccc0cf8f56807b002c01e82fd045e0dfc41b88210ff248fc1a3811d03ee4e5c1fc873b0c3207742e186490c524092046c00b1d620bf41bf88370ff204749cb81dd0c523ad2027c00b1f7e0bf41bf88370ff204749cb81dd0c523f12021c11904ba0e944c5835905be0b7416481110212002c0738001122e02f408f8373014e010c014808d22de013c08d8fbf0192391a027d083025e04cc7df8f991c8e3fbc01c804f027a1bbc3758197033a3d5c7fe87af08c25ba444d812519be13c4b2480de82670bf41bf883710721fe43e0939701463932097d21f0ffe028c1bf82fd1c8d047617e822f03e5046e17e808682330b2407383a2822300040888e35023e113433f4111822215a408889170002085a088c0010222402c69295ff0a624872088c91701ce0e9400081110232046c29884710f9209c44c5931882374ccc8064119a66603dc48b800b000228dc11e88948223000448b811100162254999823c82230e94138809501ee059c4c581112542025a084c3a5000204247359333023904261d281191caa00047e6811d0212047c75f81991f4a549408d411f854e53c208dc3a5208e00047e6811b0212047448b8ebf0a62030c824858903aa1fc491480fb0bfa4ccc6dd84cf1e2e410c1ff848682330e940008fcd02320474084891d1a6e411c2c4904908c23afc0cc85311f4904267e6904b12d6069c084411d9eda3f34b858197122e3e9208cc3a500023f34064811b03aa1fbc90f8118823721cc9998ffa8233539c0518fa5011e042648b8ebe820f053c02b40fd9a023c22033c0671d5d03e639e86fd2ba6562a011c443004503d6ac2821c81e31b14004409f813e034ead783b2818b3dcc82981a11fa502feac092f90ee902e614393dd19d2085202fc2ff1e56352a019c08301b20004007815300be00244c280c522b2076c8aa9301017e035c06e80b9073636fc05480090e0e4c2401982f30ea21bcc9e88db32a5e087c6f9800322f232048c840b980be002406c815303b6035c98091550002034c17993d1063e02e410f40d380be03640a981db01ae0024980800103ce000418f40c581b2237202fc0d9018a15dc069815303b6017c07882cb074503c60a980d903b6035c02f80c50aee034c98480dd010600041598e850a620d947b8405f81b203142bb80d311ba1c1c0a981db260245548ac800f01e2017c10c821f03d64f42078c0d7074656ec88c85f9125d034e06c80c502a6076c06e808317b2003c041898501b203c2062c0d911ba054c0ed930122b2031406b846f24f6000479780b90e0e003c041898501ba0fa4239803301fa0efc33180d3222e09f2069d4492ad9031606c815303b6035c8ac853b26e20fa2029c133025e3c5200dd0711db606dc7c5400f8036168c2ce81d9117a13a400781890a36020c0ba816b17d1006eab5805311ba03d4069815326ca014c04183a7069a0d4c077801b01ae021c18f9225278a031207ac3a708d2014c46e40d380a623741a6815326ca0e9c07c4053820e1c5407a815326ca014c1d3810902323e845e180d282334adc995930307ad034e0a9936500061b448339073193a1044069840b046a080c7bd804d26ca000c08b94df13be3982084c0030e2a1b447d0810920ce41cc64e841101a6102c11a82031296253c7bd811717bd042638a8365265644fc176896709d61afcad64107805603d40a99365074e53b406b97090eaa1d3c18f817114c903e680a885081eb054c6de83a709b501ce02a837b094d014e125842102a601cc3ab81490cf2014c8fd83570e6e0c2413c40538496014c3ab83f5029103ce377874f057103c6a019301000236fa077c34d0055038e4f28e4f0bc9033e33e8089028624dc9ca86cf0cba0ad4b5640c7812613a41d940c5864a002a05cc2d3017225ca02fc2c9076a53b40a99155260201cc699805e816f15dc18140ab8a860dec0d740a785424514a0183a281170d0c5a34071930a021a033ced70b1a3b52004c0090419018e336866b0369011eb668318800f001c575834d06e20024106800715d6011c570851d00425b4c07a8ad8808f00240b74007808e2b6400580070d121064549871f00c602a41649165014e07bc280833d0a7a05e2031ca930e3e1cec0238ad90016001c2a780e2808f106437b866d00e2004a004c0f1008e018c575808b15ce019c0058007126203c402384cf00c60b84575808b15ce0024010850500ce002c0038689014e02a420c866d01de2b64695853d01c5029eb699165195e2b62033c08b00cd002602380f101162b9c0318aeb0012002a045c9ed008e03c400980a9071a0b7c54983a300b20eca038d6d301522a4c62f82eb1262001c2584067808e03c4573806315d610640098087095255fc463806701de) (ReplayFast.packedGroup 6 0x1f6026897106d210b410180430bfa291c037803f11ee192c03e8abd00422abc090853f1f1101f60358e11138e221a038c41b01024d12037c04d05da43441a6810f00e215242918b110072315404081d900dd01c602689e50e5e40440218203007e50740388c8718e22af41cb8543104e28a463c4071809a2794808872f283a080c99f82ad278a010c868947906b2064c01f812100e2328c5af8ae70a8608447c485dd1ebd01c61018121009a2794808872f283a010c8689479267e0bb401f839700e202a45a18543104e3e2474f8b4a80e301344f2872f267e2d4c38b83590326080c1cb878f11aa48ac46b91e702424044a0e82ad278a010c8689479069a0be439d821125160fbc4de8f5f1eb6100437185dd132e28d429c8f8910ea16241a7404da00e43bc02640598242158402c8f7b20e23f6c2fe87a71f6501360218203007e01f40c98c3f18464dcc46991bf0012150c8b6873d16f201c4026407d84062ecc021803f00fa321c651808d80120e54381407d9766010c01f807d18e215947f3800880fb080c021803f01560022038c32b1e6e06fa021c2030ae6010a026c03f185a30ac64740439f4243bc01f921d2d9a50740218bb3009a1dd459086f717c601f461f82eb00e101f601f86f7131e1352038c03f18d230fc33a96ee809b3e840218bb321de5b34a0e8cab243a1cc438389710a2e347440d8759145a0b9408989b107b617fc67489b72cbe22b45af4043a14614f4b668cab243a3e8487780430e6201344b84043807e1dd437b83590326058ca0e8043147a29046518c6915ce072c7f5800125ca455498095a52d5a000c7c586472122098408b90a108f61844163404386b2064c394803f00864b4c1cb8a4f0dbe47f483889bf08f25ab453d406b807e150c5f34057807e19c452783bd191d013e01f932915cd013617a87310ae63c848d889fd00f900e601c83b6808700fc3b8919d11820e448538660808306b48db403f809e010401f85631f420fc2020c03f0ae6010c201804107e200fcb6684b3214614f46558159084e080c877839721e6111446c81cb0fd6070c058965f08f20dba021c03f1956056402083f12d9a4314390936f084e23643f588d723ce0e6425990a30a7a080c87783ef088a0f6c0e581c3016211bc23c931080833e8401fc5b1080a00fc1f890ef088a158480890ef088a0fac02080430ee900fe0268405007e01ac201404d880a1594395803f08064dbc46990cb072e0fac272804d20c900fe01f8071080a4cfc1a683eb09ca109c0ad80570392072c22285230a9217543b08747083e043c4754057872e2bcca0d87e70ca657f201fc397080a159420e82e700ae43142598a6111aa236491587eb137a100c877808d07d600fc213408d888a109c0e58af302b246ea02bc405083a023420184270aca1cac9b788d321960e5caed805707d50236038872f080a107438382e7072e1594090872b0d4a023c2f383db011a0cb4199809b23da42dc270409b8aca34c2046c5650119023e20e82e7072e159410487a9011b48ac6984071872e10142b2877500e21074401922b11aa02fa038c0710eea4cfc25b4071880a1dd420184b700d7109c02bc05702b2018629c85dd0a75015e34b941b0396013e87784448087080c1ac84050a0a0d14021804d82b6109a021c2eb02421cac02184e107b601342018251105202c44c4404d871204844a38987016208240e3893b193d010e2b083890242219443590cb0fda20748328061038e327c201824f016208241648b96808311a41cf82b0805f01040178ec5034a414a020cfcf1d4a06f47e9403d8d4e0b5201cc00d012500be0d496a6802b26141d1400d801a00f40738015122e241c014809b172a04ac1b9827310ee0aac5834015807a003407382c9002a0e8c20893dd04d62e1a00ac00100160424088800d0592039c1d2801526660e8c14d8f08802b002c08482c9002a040c17f811101ce0e9403883a2802b0034017801526663cb2017c109001a00f46d7822926663c3a00ac02f034e06640618109027a044400680151df23ccc07d85fd1b76133c79483ff0072075442787f2807316242988f30805f04240008eaf027a016c006803d0482044400582c905ba09c462c8e0d278a3ad4114802f1da236a476b93331cfe0bfc0358d5a805f042401e82c9278a3ad411482711c1a000462c82df1d5e04f4088800b002a39fc17f93c3103e016c6ad834708020fec39d8edd0ffa3b3a00ad333001b00f412081110212002c1d2800105920b7413882730082333400a819f026a003462c84291b9a4f1411b8039009a2e64894802f01da03f40218ed1009e3b5c2069148809f053c50e404380720c4440087bf10b500360208015033e000416e82c9199a00f4139827102122e64088800b074a04d462c8ded08524f14894802f045203b407e8057014e3b5c7688229007201341ff84d9022a48fc006401580020b741648ccd008200f4139827102122e64120811100160e940218e43026a00e462c8ded1d5e023c05187bf107e1f3c3ed8c251e12013c7f680571fca02340918015014e3f7c1ff87bb07ca08a42ef82391f89029e23280f704e621a2046d2a708ca2bba02bc421020d013e02682371b4e35447f084e71fc901060008f51007a09c471680c9007209ac13982df05ba0b240848b990222)))) (q (q (ReplayFast.packedGroup 6 0x1b4805802722d617dc042969d04f5041e4fd83a28047107c06d80230119041694d8dfb020a06ec0d489b11c4638aa082c949253503ce02781a9037a3a0a076c1d506e1031603680378056024a013c00b00da009c0538037005614ec062809703aa024c1d181b3026a02fc12c8b5a818b029c0da81d7018a0474073c0b106e100de01380a700da076c073814103aa0344260806f00ee057401c824b030a00dc42940e780da009c0ed80a7036a14ec04b816f074600e407380ed06aa07aa013c02700da0724000973d0906476c02a854108fe14ecb75855d09521a3c9888385121e134a013c53b0aee01b4254868f004e351c29e85490906072c079836f08fe476c02a40f380da0e141f384d2804f009c0b781170745009e29d806d0ad214e404b80f312ea1c1c01340f38a7615a4036848301e63bd423f805513f6134c0a2405580aa0dec1bb83e081e7271c834406d820a002408380090ae6041402e8087002603cc00490ef0042298c57583790dfe07c4549835f0e3e0ce419a921d11661d0c3a28113156a1404b7a915b24c201b446340f3801207f4079805d097d07f602e80090aea12fa036c087013601b2082d0ef0012021c00981fd040610642ba8735200e4b8c22d80a90df604141c686912d6220b441591e710c214b421885b90881080e0108013010e0ba400485630ae65b34655807902b23b9412380a913f62bec67c41fd810e004c0fe83790cda1bfc00482e9195605640f892cc83fb021c00984a3015243a4004405d80121cc402e410781624702067c15d2602041ca7683de80e31ab403840b98d5a02e202fc6ad00bd0046067801081c7038c00841f9892600420fbc2250021017602e8010809b013400841f393ae00420f6c3d3002107ae1dc801083d343dc00841e78d5a0c020a1c143002107964c1801083c71ab418a41e185460042044c0890021077e154801083bb0b6c00841dbae8200420c2c18500210756944801083a7258c00840d181a200420e7c87f002107164a6801083871ab423641c19a7600420dfc29d002101d603a8010836f1de400841b585be00420d9cd9f002106c63568af6835f1e0400841ad8bea00420d2c6bb0021068635e8010833f1154008405180a200420ced6f90021066635685a082bb057400841979c0e00420cad0510021064eabc8010830f46a40084183971600420c0c6ad23c905ee49b801082eb2ff40084171936a00420b7d6a5002105b624f801082d70b44008403f807e00420afd60b0021056e35695a4804f1ab401341578d5a21620aac52b0021054e49c801082a325f4008414f8b8a004200cc019002105065a78010827b0fb400841398c56004209ad5cd002104ce24e8010825f112c008412b94060042092ca230021048e96d8010823f4734008411d92d2004208dc6550021046635695f0822f27b4008411593d60042088d60d0021042eada80108213493c008410796620042081c6ad2909010e356804281fb1ab44d740f3a6620042076d2950021039e949801081bf229c00840c9a3920042062d13b0021030e35686468183189c00840bf8d3e004205ec69d002102c634d801081571a6400840a78cfa0042051c67b0021026e33b8010811f18ec008408d8d5a12aa040c2cd002101de24d801080df125c008406b8d5a1922034c6ad0c7d0186368801080af0e9c019875c809f06ec03b40058a920012026c2df22a5010e2a493e8807f19ec5e940278a923702008c0570406010c02791db0bfa43bc0138c71024248742ae81590a9e00440268775007e328c7c4802112ae0f2a02bd011004e0044877803f009a1dd437b80430406308c17583892dde0022013c04f0a9e219c01382030086013c8ed85fd009a0ef490e854f21de1dd40348bb30a0a048402c8f891f0e0e8c0068ee926ea00cc14280031f1a3d4411a81cf0b160b147c1880d08c2522ca48845902aa3bb47bf8d5d2e15009e02783bd21de01343ba804300ae2b4c55e825d0d12009c573912b02165072013c04f004e0c6a02bc04f243a15748088060809f43bc0278043001201ac01f8011009a1dd437b80570ee2232c44188c121d6080c381819325ba306a02bd0ef009e010c004806b002200fc02687750dee080c3c18c22809f0d640c9804f2022015c030c04d007e00443ba86f70a861dc446588831182429c02182032bae4b746434057a022013c1ac8193002200fc02687750dee080c5738aaf0a7e0e5c9a6404fa1de013c8088ca2809f43bc1ac8193002201343ba8203007e0e5c901806b0041004601f806f0cea010c3b690ef00ae080c02780610021013e01f867500de43bc02b80430eda1584060804d0eea1bdc1018a29170233dc45d804f0dbd01be0058043007e19c41de8c79040604848ed85fd0a9e1dbc7c44069809a1dd402182031836005c643406187120232027c54311064b72026d0ef009a0184027872f0dde01340218a4700de4904034803322aa4e6c35f950b11ee42f42a785dd2b4a11ba034c069001a013402786ef2482291c397941d02c6010c037870706b2064c03e85dd076e1d3c923874d2606132c85e902280fb03cc1db4069809e1bbc8bd804c809f0134037842d12e20da4027800126025ab4034404f809a25c41b48203008617f4523806f06b2064c03e85dd018a013c1cb8f79047e3f6409081831579) (q (ReplayFast.packedGroup 6 0x18c00880271f42001a031c0630022009a031c01121de00842b1807b2da65b342b9806280f71e1487780210ac610cc1d1857320e101e68558a9280db3d2c030401b8036451c76681b91ef5016e0e7808f02d5013e12282cf1a8d00be027802e805b00b4029c39f20220ac2016d6eb005a14c40c3402d917a00b439a90110e5a1b9c058805301362c240048bf501ee132469682bb02ba2f340824053805a4044ac180530dce02c402d84c9021a01b40518bf480db00b4373805b098a22f439a90110e5a0f648aa800902ba14ca02dc02d0e6a404400488bd0e5a00cc0ae8186805b04240168711013602c402d85770755016e38886f301360d9c333402d80a602c4126871513ca00b403680792d2214e429d800900b612d451f815d03f200c202dc9e500121c54265803300b6057203cc02d0e2a01ec03c814b019215d4298808327d501ee03687150de60bc44f2807b021e0324058824d0aea0024aa48a37089e057459d813903420694074407b805a1c5403cc079099901b601687150de62794058824d06161334265806d00f314c4064406d801e02c4b4880f1029206b413a8060805b5bac38a86f300da2794016937121b500b638a86f300da2794058824d0f2a470403c802d07b200248aa929702b901e638a86f305e227940b3406d816a18740f24067874e062a02fc0d72dad016e0ea8a6700a74044013404f81e6013c74481a71e91012e03f81291ba9010e16495ae805f014c46d401180b6010c2ae800d008a271c025825d0072004401788528023004402580392e12016c021855d073645dc666405b8096010c2ae801121c2246457192910ef5012e021855d0639010e021801100be025c02d825d1232003416e82690095017e02d8919001a000404f877a80b7004402190ef012e029402289c702d245fc7f5805b03463a1a02dd161050d010e8778042809740440638093000201b2021d01100862464054404384ba05d412e8285244a00840058043012600e400680a522aa4c04001804b00ce01e489780dd1342016c22f80fc80b7000c008808704ba016c344912b0186017c822405b80b65ab42528fb508fe1ac4541842f156a23e409840798072024c006930100ce000c025915504ba4894008808704f23ffca2493c502b601ac1838bf9060a3f1a033c011138e1afc7014043850a0044b848043138e4a441348c83280600346df404380225c24b6b8d0504ba0a14912802100da00341ba804b00ce023434489e71ffe57dc22f804304863d542bf406d8336345a033c3330042021c37d80670882106403c87b3216217fc28293770879019e04386fb06661a44010806715261b2466b8bdb0a7a14047cd4067810e1bec199869100420b9cb1a80670a0239ec9de8bdb26ee2b82033c71f06661b0c7cd806706ea14f414692711cad01a60da800b000600e40f6919105fe2e3a031cf1d00d24282008c25d227e4e5499f800d02c602cc03d80630ae64e5499f825d227e00340b180b300f6018c29882ed0662059426b90110e720044036827f1c2e09e436081fb278a0ec42ec406d8d460c8a031cccd201a0354022401180f600e41998011267e097489f800d0006012c005939502c602cc26b871720220e140ac8a2905f20d640448ce11a4a07bc054806306fe256c299869105821ffc14b8ad9157215743f7812100da506c7c1907d1d71022603d8039272a059412e913f001a4044445910704f243bc05782bb0f9101ee008939502c6135c12e913f001a404499f8a29074e02944c2898b0a62052c0a693c51c2e3ffc2b980330e72079c9f54011a72a058c26b825d227e00348088a29014e038c0a1815100c20224008873704024554322406d9f12480c090821280ab025412e826f205a009c9b8879280a724fc7864031804e06d405391552602014c018901501da0c4c10281e901ce2d22018c053004e06d405387cd260208648aa817101be385c12f8205193601540728a0b031203b43dc831700624dc4377806d01a226ec322406d87460d94836828f09160dec0964055836a385c0af4053836a052c0f691590cc6057a01dc0a7036a04ac01c8123036e065c4e1401d874e3eec1d3801d004e0e6c228401d8692403406d801d080e062420b95d4805f4f6c8ba402780da009c005802f05621222017c027018a1e141d14027822e00bc877803b29da035c8aa93010da65d9c0008027273601b45f48e170a6211ca01dc0c500760ac41d1403b8016031401790ef073e01b4015803b0ec217fc1c2848309522cb446b8863168227ec02a403b818a00bc8778001070a009c9cd806d0056072404b800b0006120c03d8285073e12a4ac685630d1e3e2c4c0959520963ccc029836f046600ec2428f9280f743bc01780c50016120c000800300da025c8aa9301070a009c9cd802b03921afc247807b0d220ac425485632b2a147c1b78479032a11cc35180c28227327403040c5818a00ba050c5310e8e083c019402f8226009c9b8811d005e514c30580a1059256bc01e40a182260eca017c113076601b40138113023a00bc25482c92b5e134c05084f511b6471c2b1848281430f4414080fb014208fa08ec02700da14c47d88038805f00bcaa489b1138e03dc0be4113804e01b4089811d0bd217ec01c411d804e40b408985311a4a01b2089c027022618146784113801a) (ReplayFast.packedGroup 6 0x14ad4802b006600d4806808b0276008c00e90c704c500d6004800d0042072c002802b0172463c22182648067003425a900a800b08540028fe080574354228877b0bfa3e841d1400d809e0024008802a8013002401c8009001a0d3427a85fb006d002638380ef0012004c01386ed006a4a8401980570ec217bc3d64035801a2124000801300120e8c897804926bd00360068013004e03bc18b86ef0e2a00d49508056806b0024006c67f00161c1c01a854f1c2213242668095079a040c01e8027120a1dac3a8836d001a39dc036403d8752240201ac035001619fc383803d0082010c29880450a2e54741d9801d0071011633f80410a6256a40058707007a010c265804504f2385c01382050301010eaff8e1b02ae066426540418cfe384492e8034807b11e401ac67f001600e41a68027000e0da4006874d0069007e00f87bc806b3b0c0bf8f2a804300840138035007a019c023403d806a4ccc020803d0cfd010601a93330a76181480540358082010c02680350a764034aa4953f01ee402a01ac53b26e245ac0138001074e5ab401a80290132385c0a781e308e501360218041004e01348aa930100020e9c0058ce700b2056c02e93710a625ab401a85d104f2385c50085cf00d501760208043009a016401383a7001614e431c801680b3045c018401780024c048aa815b00d6346c7f9801702e606ac485912f1cfd013601e803680870084021804780024c048aa8027026e024c80a82791c2e04441a882050232044a021c08b1fba00f6298802a804301042bb853b1f424dc40109121007901062488041185219cc013921d0a9e0ef42ae8c1f045a033a020c67305320b5a012c53b004e03ec14389b117ea02140238048800b01040128479096a14ec026800f0002019400980d7004e062c07a831700860012026c0410a7612d400193dd04da4032021d65f21f5010629884b5000619fc2b98032800b14ec8b58003013a025404c8005019900de05d8002805711c48168d24804b124423c86a70aee11cc010c5770d4e00b4808853b004e552438a80ff1472443454e81c32ba9004e0098010802f346c0bb8fc68027001c1d392a1000e004c1d3803303a2436200ad73d0027001c1d383690026075c06c81d902aa1d8431785490f4a0ab403893ea8027001c00680a5000e004c156939b00060dac006853102ca2fa406e8b54802745549808013000e0dac1d3800d0736404400b8015040e1a0c0528dbf0a625ab436987610ba6199c22f9020802f001c8aa83a727360064031803300fd004e0038369074e004c9cd930122aa006403182ad12e200cc0ff872f09ee1d82009c007001a028405240078022001c001800981de024a003c3b3097a438400380090006024c8bb85fb027e14c4017400980864382003c38521c20e14004800701a60e1400991770125004e4e4800982c2000c1c284bd0055001e1648385000d001604a8099000a4c045cf400780064cfc01b83b2800b000c01793330501000e003800300ba001401684be800b010410580050ac6000c0da87850012004c013805d1b021c543648a8f0f16234c8df930f053e029c09582970e7a14f429c958302f214cc04880ff12cd004e2b78010801300142b1937311a646fc0048013000a158c9b988d3237e235491583970af6000c0da80a7002209740bd8151123207dc02689c702a602a404380690dfe0b9c199835306aa456c6868211155a02b40b681dc8013001400181b50f0a0d6400b802700ba002414f8c4b03e62b52004c003000a046c05497450d510016001802d000a15bc001800500ba07dc0438a93158600242ff80c115c22464912854b0151002600181b500c200243b080330071002603b806f0049001602c8549004214f400181b5125a24a457586f70a9e2ad498788c711962184441800500122b0c282913513e615842ff82370b1e164423c847b030601e4199856105f20bb40938985039a0dcc25a81210a623e12002c0590022009c03d85ff000606d442e92610e6e51a4055813d03260bc408583f3000a053a03dcaeb0022009c549871f00b21524010854f156a4c3c46388611192223437b8003036a1d0c199863915b25cac0f780df10122be203cc079010d016685180418012001e08a8003800e0024008807b21de008400386b7287e235c43185630d1e00241ac8041084a1174220839700b20e6c00680a900060afc160800b070220dc03e853d0a9e10bc23f8d0316822444691407d801a14e40ac8369283625c40e4807c8083001c004807b21de008435b943f11b21fac46a922b0e46158c34780830a7a0104090839700b20e6c00680a9000614e40ac941b038e07241469359007101068778021010614fc03d80070d6e0024a1f88d3237e235c4468a83031a010490e8a8b052e279c344845f01f1020e003800900f643bc01086b7287e234c8df821b010e0d3486880390106455403fd34103621d8203dc007001240445498ac3083243bc010812100f61c1c03f853d0a7e267c55a825d12321a240c680a9226617cc570407f80f6001c004901115862a4c09090ef0042097448c922500b201fc01983a727260c740e88f890a620dca03fc0070012404456190ef00422a4c48c922500b2003403d8419203600e4043833304360b9c40c88c680f7001c008800880c71cc44f240078ade))) (q (q (ReplayFast.packedGroup 4 0x15240808009004e00540084009801200340028013272a00c2004c00d000a029c00480bf010205c401f80ca801b000433f4009801200343318005038a005e0e08026801300043318005038a0022009c013004d00360028663000200440138009025e057429d4009804e37e433180050012074c24a4009800a0162000d73d000a000408a8026800314e429d80050002077c00281c0800314e4002814b0776529c8aa8013004e00040ea8133096a4cec02580bd00b60e8a000c01322aa14e4980814b0776000429d80eb266600147428133005a00141d180bf00ea047c02887b512b10016877800900a60012004c005202247dc05b4005800a004c0139155001214ecac69371001a007400d83a3074e005c0ad844328b609943dc4017ab1a005a00ec013004e026406b8849120a5b5c18b40178036597c1d1400d8a6600260028013004e000498091550012056c0838136801300240028013002e0034005802100024c048aa90a3241e14e400e806d211e01ac061847f00e6409c34080552255007600980270e2a063c264912f03ea399200bc013004e1c540a3818a801b001400985310012002c0138001001a0e8c2a796c1002d0036049805f1d09001600480050072025c38a800d028e14c401b40058012004429d8009004200340e58feb0ac2) (ReplayFast.packedGroup 3 0x2c0c8819f21de01cc01085411b3a3b640d781bf0745003e00093710a62009c38a816701ee1ee400784c8801b0004ac6802702ce007407b80f5074e006a004c02d000a001c006800100120e8c8168134801b001c000800901ee5524999802721de0014017815d069a0782004d0ef000a00240ae8007002d00260008007000a00241d1819d017e402c04a88e301c2057a004c08b000245dc04980010bfa45dc00380050746067405f8024800f00140538001000e0dac0924001800a0024008800d007614ec0089395000a002401680010ace15242cf939303660e8c1b29115003d0036002800902aa0032008c0090002)) (q (ReplayFast.packedGroup 1 0x48740064001800200141a680190125003600096ad000a4dc40da8027001643bc0068029029d002e000800f012a02649b885312b1a00140da802d17d2) (ReplayFast.packedGroup 0 0x18007000a002401380010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41881 : (runProg 6 (evenMask 217) (s41881,get4 s41881 0) p41881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s41881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7574,(R u1 Z4 1)⟩,⟨(R u86 Z901 86),Z4664,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1828 4),(R Z5505 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z169 68),Z3760,(R (R Z7822 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4799 u78 78) u91 91),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2046,Z5809,Z2046,Z2046⟩,⟨(R u117 Z2785 117),Z6901,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4016 u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1302,Z5206,Z1302,Z1302⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7076,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z665,(R Z4314 u91 91),Z665,Z665⟩,⟨(R (R Z1524 u22 22) u32 32),Z5359,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨Z2459,Z6386,Z2459,Z2459⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),Z7279,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3583,(R (R Z7629 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),Z4690,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),Z5567,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,(R (R Z6747 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z228,Z3827,(R (R Z7852 u64 64) u128 128),Z228⟩,⟨Z1160,(R Z4823 u78 78),Z1160,Z1160⟩,⟨Z2070,Z5848,Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4040 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,Z5230,Z1346,Z1346⟩,⟨(R u106 Z2279 106),Z6146,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3010 57),Z7141,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4362 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1594,Z5408,Z1594,Z1594⟩,⟨Z2491,Z6470,Z2491,Z2491⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R (R Z7704 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z4719,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z5584,Z1963,Z1963⟩,⟨Z2714,Z6790,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1192,(R Z4874 u78 78),Z1192,Z1192⟩,⟨(R u106 Z2181 106),Z5864,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2897,(R Z6992 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),Z4218,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1410,Z5292,Z1410,Z1410⟩,⟨Z2363,Z6226,Z2363,Z2363⟩,⟨(R Z3073 u64 64),Z7184,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),Z4418,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1706 u101 101) u105 105),(R Z5429 u91 91),(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6546 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,Z7419,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3697,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z4779 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2012 103),Z5696,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2742 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3970,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),(R Z4897 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2214,Z5982,Z2214,Z2214⟩,⟨(R u57 Z2927 57),Z7039,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4266,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1470,Z5310,Z1470,Z1470⟩,⟨(R u15 Z2408 15),Z6314,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3103 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4594,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u39 39),(R Z5488 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2623,Z6658,Z2623,Z2623⟩,⟨Z3452,(R (R Z7478 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3543,Z7582,(R u1 Z10 1)⟩,⟨Z917,Z4670,Z917,Z917⟩,⟨(R u4 Z1836 4),Z5523,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6722,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z173 68),Z3776,(R (R Z7832 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1131,(R (R Z4807 u78 78) u91 91),Z1131,Z1131⟩,⟨(R Z2053 u39 39),Z5814,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6908,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4024 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1316,(R Z5213 u91 91),Z1316,Z1316⟩,⟨Z2252,Z6082,Z2252,Z2252⟩,⟨(R u121 Z2976 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,(R Z4342 u91 91),Z669,Z669⟩,⟨(R u15 Z1565 15),Z5387,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2467,Z6406,Z2467,Z2467⟩,⟨(R Z3233 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z7642 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4697,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1929,Z5571,Z1929,Z1929⟩,⟨Z2698,Z6755,Z2698,Z2698⟩⟩,⟨⟨(R u86 Z257 86),Z3835,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1164,(R Z4842 u78 78),Z1164,Z1164⟩,⟨Z2076,Z5852,Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z6940,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4045 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨(R u106 Z2284 106),Z6162,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3014 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4373,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1640 96),Z5412,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2501 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3337,(R Z7358 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z7729 u64 64) u128 128),Z88⟩,⟨(R u68 Z1015 68),Z4723,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z5674,Z1968,Z1968⟩,⟨Z2718,(R Z6808 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4885 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5868,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z2906 u128 128),Z7005,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4232,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),Z5297,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z6254 u94 94),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R Z3077 u64 64),Z7193,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z758,Z4490,Z758,Z758⟩,⟨(R Z1734 u42 42),(R Z5448 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2582,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2582,Z2582⟩,⟨Z3385,Z7432,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,Z7787,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4783 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2022 103),Z5704,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2753,Z6878,Z2753,Z2753⟩⟩,⟨⟨Z384,(R Z3987 u78 78),Z384,Z384⟩,⟨(R u57 Z1242 57),(R Z4901 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z6006,Z2222,Z2222⟩,⟨(R u121 Z2932 121),Z7049,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z653,Z4294,Z653,Z653⟩,⟨Z1485,(R Z5321 u91 91),Z1485,Z1485⟩,⟨(R u109 (R u103 Z2429 103) 109),Z6330,(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7238 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1796 103),(R Z5493 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2645,(R (R Z6670 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3463,(R (R Z7485 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R Z7595 u94 94),(R u1 Z14 1)⟩,⟨Z935,Z4678,Z935,Z935⟩,⟨(R u68 Z1851 68),Z5528,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z6733,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R (R Z7841 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1146,(R (R Z4811 u78 78) u91 91),Z1146,Z1146⟩,⟨(R u103 Z2058 103),Z5840,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2810 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4031 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1329,(R Z5218 u91 91),Z1329,Z1329⟩,⟨Z2267,Z6102,Z2267,Z2267⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7109,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z674,(R Z4352 u91 91),Z674,Z674⟩,⟨(R u15 Z1569 15),Z5400,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2477 u64 64),Z6422,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3256,Z7298,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z7666 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4702,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,Z5576,Z1939,Z1939⟩,⟨Z2703,Z6775,Z2703,Z2703⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1172,(R Z4846 u78 78),Z1172,Z1172⟩,⟨(R (R Z2105 u42 42) u45 45),Z5856,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z2878,(R (R Z6958 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),Z4189,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,Z5253,Z1367,Z1367⟩,⟨(R u109 Z2325 109),Z6182,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u121 Z3028 121),(R (R Z7169 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4401,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5416,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6510,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R Z7737 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u101 101),Z5678,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u53 Z2728 53),Z6823,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,(R Z4889 u78 78),Z1215,Z1215⟩,⟨Z2191,Z5872,Z2191,Z2191⟩,⟨(R Z2910 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4240,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,Z5302,Z1436,Z1436⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6278,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3092,(R (R Z7201 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z771,Z4500,Z771,Z771⟩,⟨(R u106 Z1749 106),(R Z5452 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2601,(R (R Z6626 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3417,(R Z7449 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R (R Z7795 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u86 Z1114 86),(R Z4790 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5798,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2758 53),Z6884,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3992 u78 78) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),Z5194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6022,Z2233,Z2233⟩,⟨(R u121 Z2943 121),(R Z7058 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,Z4302,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5326 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u103 Z2435 103),(R (R Z6346 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3179 u64 64),(R Z7253 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z879,Z4620,Z879,Z879⟩,⟨(R u103 Z1803 103),(R Z5497 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2649,(R (R Z6686 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3471,(R (R Z7511 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z7617 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),Z4683,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z5554,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,Z6739,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3797,(R (R Z7847 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1155,(R Z4819 u78 78),Z1155,Z1155⟩,⟨(R u103 Z2064 103),Z5844,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2833 117),Z6923,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4036 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1338,Z5223,Z1338,Z1338⟩,⟨(R u106 Z2272 106),Z6118,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3000 57),(R Z7128 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4356 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1573 15),Z5404,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2484,Z6442,Z2484,Z2484⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7319 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3602,(R (R Z7684 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z4714,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z5580,Z1949,Z1949⟩,⟨Z2707,(R Z6783 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u103 Z317 103),Z3862,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1179,(R Z4870 u78 78),Z1179,Z1179⟩,⟨(R u106 Z2177 106),Z5860,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2885 u64 64),Z6978,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4194 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,Z5279,Z1398,Z1398⟩,⟨(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),Z6210,(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125)⟩,⟨(R Z3050 u91 91),Z7175,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z723 15),Z4406,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1659,(R Z5425 u91 91),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R (R Z7394 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4772 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2008 103),Z5690,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2736 53),(R Z6844 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4893 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R u57 Z2918 57),(R (R Z7033 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z599,Z4250,Z599,Z599⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨Z2388,Z6298,Z2388,Z2388⟩,⟨(R Z3099 u128 128),Z7215,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4506,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1761,(R Z5476 u91 91),Z1761,Z1761⟩,⟨Z2609,Z6642,Z2609,Z2609⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3746,(R (R Z7816 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4795 u78 78),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2030,Z5803,Z2030,Z2030⟩,⟨(R u117 Z2781 117),Z6892,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4001 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5202,Z1288,Z1288⟩,⟨(R Z2237 u105 105),Z6038,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u57 Z2948 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z661,Z4306,Z661,Z661⟩,⟨Z1507,Z5336,Z1507,Z1507⟩,⟨(R u103 Z2444 103),Z6370,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3183,Z7262,Z3183,Z3183⟩⟩,⟨⟨(R u86 Z891 86),Z4656,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1818,(R Z5501 u91 91),Z1818,Z1818⟩,⟨Z2662,Z6702,Z2662,Z2662⟩,⟨Z3491,(R (R Z7538 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z7576,(R u1 Z5 1)⟩,⟨(R u86 Z903 86),Z4665,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1831 4),(R Z5506 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6713,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z170 68),Z3762,Z7825,(R u68 Z170 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z4801 u78 78) u91 91),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2047,Z5811,Z2047,Z2047⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6902,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z440,(R Z4021 u78 78),Z440,Z440⟩,⟨Z1305,Z5207,Z1305,Z1305⟩,⟨Z2247,(R Z6062 u94 94),Z2247,Z2247⟩,⟨(R u121 Z2973 121),Z7078,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z666,(R Z4316 u91 91),Z666,Z666⟩,⟨(R (R Z1526 u22 22) u32 32),Z5360,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2461,Z6394,Z2461,Z2461⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7282 u64 64) u128 128),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3585,(R (R Z7631 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨(R u53 Z1877 53),Z5568,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2693,Z6749,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u22 22),Z3828,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1161,(R Z4824 u78 78),Z1161,Z1161⟩,⟨Z2071,Z5849,Z2071,Z2071⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6933,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z517,(R Z4041 u78 78),Z517,Z517⟩,⟨Z1347,Z5231,Z1347,Z1347⟩,⟨(R u106 Z2280 106),Z6150,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3011 57),Z7142,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4364 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5409,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2493,Z6474,Z2493,Z2493⟩,⟨Z3327,(R (R Z7342 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,(R (R Z7717 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z4720,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,Z5585,Z1964,Z1964⟩,⟨Z2715,(R (R Z6792 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4875 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2182 106),Z5865,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2898,(R Z6997 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z574 68),Z4226,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),Z5294,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2364,(R (R Z6230 u64 64) u128 128),Z2364,Z2364⟩,⟨(R Z3074 u64 64),Z7185,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4480,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1712,(R Z5430 u91 91),Z1712,Z1712⟩,⟨Z2560,(R Z6550 u94 94),Z2560,Z2560⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3706,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R Z4780 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2013 103),Z5698,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2745 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3982 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R Z4898 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2215,Z5986,Z2215,Z2215⟩,⟨(R u57 Z2928 57),Z7042,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4286,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1471,Z5311,Z1471,Z1471⟩,⟨(R u15 Z2411 15),Z6318,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3104 u128 128),Z7229,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4596,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u39 39),(R Z5490 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2634,Z6662,Z2634,Z2634⟩,⟨Z3456,Z7481,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,Z7584,(R u1 Z11 1)⟩,⟨Z924,Z4672,Z924,Z924⟩,⟨(R u4 Z1837 4),Z5525,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z6727,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z174 68),Z3778,Z7835,(R u68 Z174 68)⟩,⟨Z1134,(R (R Z4808 u78 78) u91 91),Z1134,Z1134⟩,⟨(R Z2055 u39 39),Z5815,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2806,Z6911,Z2806,Z2806⟩⟩,⟨⟨(R Z466 u42 42),(R Z4026 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1317,(R Z5215 u91 91),Z1317,Z1317⟩,⟨Z2259,Z6086,Z2259,Z2259⟩,⟨(R u121 Z2977 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z670,(R Z4344 u91 91),Z670,Z670⟩,⟨Z1566,Z5397,Z1566,Z1566⟩,⟨Z2469,(R Z6410 u94 94),Z2469,Z2469⟩,⟨(R Z3234 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4698,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨Z2699,Z6760,Z2699,Z2699⟩⟩,⟨⟨(R u86 Z264 86),Z3837,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1165,(R Z4843 u78 78),Z1165,Z1165⟩,⟨Z2082,Z5853,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6942,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4046 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1363,Z5249,Z1363,Z1363⟩,⟨Z2285,(R (R Z6166 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z3015 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4374,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),Z5413,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2502,(R Z6494 u94 94),Z2502,Z2502⟩,⟨Z3339,(R Z7359 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R (R Z7731 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4726,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,Z5675,Z1969,Z1969⟩,⟨(R u53 Z2721 53),Z6809,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1211 86),(R Z4886 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5869,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z2907 u128 128),Z7006,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4237,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1432 96),Z5299,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 Z2376 109),Z6266,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3086,Z7196,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z762 15),Z4492,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1740 106),(R Z5449 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2585,Z6578,Z2585,Z2585⟩,⟨Z3412,(R (R Z7433 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3724,(R (R Z7790 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u86 Z1103 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2023 103),Z5705,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2754 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,(R Z3988 u78 78),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z4902 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨(R u121 Z2934 121),Z7050,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z654,Z4296,Z654,Z654⟩,⟨Z1487,(R Z5323 u91 91),Z1487,Z1487⟩,⟨(R u109 Z2430 109),Z6334,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3158,Z7244,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z851 65),Z4608,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1797 103),(R Z5494 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2646,Z6674,Z2646,Z2646⟩,⟨Z3465,(R (R Z7487 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u1 Z15 1)⟩,⟨Z938,Z4680,Z938,Z938⟩,⟨(R u68 Z1853 68),Z5529,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6734,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R (R Z7842 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z4812 u78 78) u91 91),Z1151,Z1151⟩,⟨(R u103 Z2059 103),Z5841,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2817 53),Z6917,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R Z4032 u78 78),Z493,Z493⟩,⟨(R Z1335 u94 94),(R Z5219 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2268 u42 42),Z6106,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2981 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,(R Z4353 u91 91),Z675,Z675⟩,⟨(R u15 Z1570 15),Z5401,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2478 u64 64),Z6426,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3257,Z7301,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3598,(R (R Z7672 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4704,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z5577,Z1942,Z1942⟩,⟨Z2704,Z6776,Z2704,Z2704⟩⟩,⟨⟨(R u15 Z289 15),Z3859,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1176,(R Z4847 u78 78),Z1176,Z1176⟩,⟨(R u106 Z2173 106),Z5857,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2880 u64 64),Z6967,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5255,Z1394,Z1394⟩,⟨(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),Z6190,(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125)⟩,⟨(R u121 Z3036 121),(R (R Z7171 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4402,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5417,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6514,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3353,(R (R Z7369 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,(R Z7738 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4768 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1973 u101 101),Z5679,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u53 Z2729 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),(R Z4890 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2193,Z5954,Z2193,Z2193⟩,⟨(R Z2911 u128 128),Z7023,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4242,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1438 96),Z5303,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 Z2382 109),Z6286,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3093,Z7204,Z3093,Z3093⟩⟩,⟨⟨Z773,Z4502,Z773,Z773⟩,⟨Z1750,(R Z5453 u91 91),Z1750,Z1750⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3418,(R Z7450 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R (R Z7796 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1115 86),(R Z4792 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5799,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u53 Z2759 53),Z6885,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3993 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z5196,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R (R Z6026 u64 64) u128 128),Z2234,Z2234⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7059,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z658,Z4303,Z658,Z658⟩,⟨(R (R Z1498 u94 94) u125 125),Z5328,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 (R u103 Z2438 103) 109),Z6350,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,⟨(R Z3180 u64 64),(R Z7254 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4649,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1805,(R Z5498 u91 91),Z1805,Z1805⟩,⟨Z2659,Z6690,Z2659,Z2659⟩,⟨Z3472,(R (R Z7521 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,Z7619,(R u65 Z21 65)⟩,⟨Z966,Z4684,Z966,Z966⟩,⟨(R u68 Z1860 68),Z5555,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,Z6742,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R (R Z7848 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1156,(R Z4820 u78 78),Z1156,Z1156⟩,⟨(R u103 Z2066 103),Z5845,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2834 117),Z6926,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z503,(R Z4037 u78 78),Z503,Z503⟩,⟨(R Z1339 u94 94),Z5226,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2273,Z6126,Z2273,Z2273⟩,⟨(R u57 Z3001 57),(R Z7133 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4357 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1581 96),Z5405,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2485,(R (R Z6446 u64 64) u128 128),Z2485,Z2485⟩,⟨(R (R Z3261 u125 125) u128 128),Z7323,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3603,(R (R Z7686 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4716,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1950,Z5581,Z1950,Z1950⟩,⟨Z2709,Z6784,Z2709,Z2709⟩⟩,⟨⟨(R u103 Z323 103),Z3863,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1180,(R Z4871 u78 78),Z1180,Z1180⟩,⟨(R u106 Z2178 106),Z5861,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2891,Z6980,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),Z4198,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1403,Z5281,Z1403,Z1403⟩,⟨(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),Z6214,(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125)⟩,⟨Z3052,Z7176,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z724 15),Z4410,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u1 Z1663 1),(R Z5426 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R (R Z7396 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4775 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2009 103),Z5691,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2737 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1221 86),(R Z4894 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2207,Z5970,Z2207,Z2207⟩,⟨(R u57 Z2920 57),(R (R Z7035 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4252,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1450,Z5307,Z1450,Z1450⟩,⟨(R u106 Z2391 106),Z6302,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3100 u128 128),Z7216,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4508,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1765,(R Z5477 u91 91),Z1765,Z1765⟩,⟨Z2610,Z6646,Z2610,Z2610⟩,⟨Z3425,(R (R Z7460 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,Z7818,(R u68 Z166 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z4796 u78 78),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2041,Z5804,Z2041,Z2041⟩,⟨(R u117 Z2782 117),Z6897,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4004 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1289,Z5203,Z1289,Z1289⟩,⟨(R Z2238 u105 105),Z6042,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u57 Z2950 57),Z7070,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z662,Z4309,Z662,Z662⟩,⟨Z1510,Z5337,Z1510,Z1510⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7264 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u86 Z895 86),Z4658,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1822 4),(R Z5502 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,(R (R Z6705 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3493,(R (R Z7556 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3539,(R (R Z7577 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u86 Z908 86),Z4667,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1833 4),(R Z5507 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6716,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z171 68),Z3763,(R (R Z7826 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z4804 u78 78) u91 91),Z1129,Z1129⟩,⟨Z2050,Z5812,Z2050,Z2050⟩,⟨(R u117 Z2787 117),Z6905,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,(R Z4022 u78 78),Z461,Z461⟩,⟨Z1310,(R Z5208 u91 91),Z1310,Z1310⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z7079,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z667,(R Z4322 u91 91),Z667,Z667⟩,⟨Z1553,Z5361,Z1553,Z1553⟩,⟨Z2463,(R (R Z6398 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3211,Z7284,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3586,(R (R Z7632 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4694,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z5569,Z1924,Z1924⟩,⟨Z2694,Z6751,Z2694,Z2694⟩⟩,⟨⟨Z250,Z3829,Z250,Z250⟩,⟨Z1162,(R Z4825 u78 78),Z1162,Z1162⟩,⟨Z2072,Z5850,Z2072,Z2072⟩,⟨(R u117 Z2845 117),(R Z6936 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4043 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,Z5232,Z1349,Z1349⟩,⟨(R u106 Z2281 106),Z6154,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3012 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4366 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1637 96),Z5410,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,Z6478,Z2495,Z2495⟩,⟨Z3331,(R (R Z7352 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z4721,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨Z2716,(R Z6796 u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z4883 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z5866,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z2901,(R Z6998 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z577 68),Z4228,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),Z5295,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2368,Z6234,Z2368,Z2368⟩,⟨(R Z3075 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z730 15),Z4488,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1718,(R Z5445 u91 91),Z1718,Z1718⟩,⟨Z2576,(R Z6554 u94 94),Z2576,Z2576⟩,⟨Z3380,(R (R Z7422 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R (R Z7781 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z4781 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2020 103),Z5702,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2748 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3984 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R Z4899 u78 78),Z1235,Z1235⟩,⟨Z2220,(R Z5990 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2929 57),(R Z7043 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4290,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1473,Z5312,Z1473,Z1473⟩,⟨(R u15 Z2420 15),Z6322,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7236,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4600,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5491 u91 91),Z1789,Z1789⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,⟨Z3460,(R (R Z7482 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7586,(R u1 Z12 1)⟩,⟨Z926,Z4674,Z926,Z926⟩,⟨(R u4 Z1838 4),Z5526,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,(R (R Z6730 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z175,Z3780,(R (R Z7836 u64 64) u128 128),Z175⟩,⟨Z1135,(R (R Z4809 u78 78) u91 91),Z1135,Z1135⟩,⟨Z2056,Z5838,Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z6913,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4027 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1322,(R Z5216 u91 91),Z1322,Z1322⟩,⟨(R Z2264 u42 42),Z6094,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7098,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z671,(R Z4346 u91 91),Z671,Z671⟩,⟨(R u15 Z1567 15),Z5398,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2472,Z6414,Z2472,Z2472⟩,⟨(R Z3235 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7656,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4699,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,Z5573,Z1935,Z1935⟩,⟨Z2700,(R (R Z6763 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z270 86),Z3841,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1166,(R Z4844 u78 78),Z1166,Z1166⟩,⟨(R u57 Z2097 57),Z5854,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2859,Z6943,Z2859,Z2859⟩⟩,⟨⟨Z546,(R Z4047 u78 78),Z546,Z546⟩,⟨Z1364,Z5251,Z1364,Z1364⟩,⟨Z2287,Z6170,Z2287,Z2287⟩,⟨(R u121 Z3026 121),(R (R Z7166 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4375,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5414,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2503 u128 128),Z6498,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3341,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R (R Z7732 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,Z4728,Z1018,Z1018⟩,⟨Z1970,Z5676,Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1212 86),(R Z4887 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5870,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z2908,(R (R Z7008 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z586 68),Z4238,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1433 96),Z5300,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2377 109),Z6270,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3087,Z7198,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z765 15),Z4496,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z1743 106),(R Z5450 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2598,(R (R Z6598 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3413,(R (R Z7443 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7792,(R u4 Z158 4)⟩,⟨(R u86 Z1105 86),(R Z4785 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5706,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u53 Z2755 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3989 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z4903 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6014,Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z655,Z4298,Z655,Z655⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5324 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u103 Z2432 103),Z6338,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3177,(R (R Z7247 u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨Z859,Z4612,Z859,Z859⟩,⟨Z1799,(R Z5495 u91 91),Z1799,Z1799⟩,⟨Z2647,Z6678,Z2647,Z2647⟩,⟨Z3467,(R (R Z7488 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z7601,(R u1 Z16 1)⟩,⟨Z940,Z4681,Z940,Z940⟩,⟨(R u68 Z1854 68),Z5530,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z6735,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z3789,Z7844,(R u65 Z206 65)⟩,⟨Z1153,(R Z4814 u78 78),Z1153,Z1153⟩,⟨(R u103 Z2060 103),Z5842,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2819 53),Z6919,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z494 15),(R Z4034 u78 78),(R u15 Z494 15),(R u15 Z494 15)⟩,⟨(R Z1336 u94 94),(R Z5220 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2269 106),Z6110,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7125,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z676,(R Z4354 u91 91),Z676,Z676⟩,⟨Z1571,Z5402,Z1571,Z1571⟩,⟨(R Z2479 u64 64),Z6430,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7304,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3599,(R (R Z7677 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z4706,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,Z5578,Z1945,Z1945⟩,⟨Z2705,(R (R Z6778 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u15 Z295 15),Z3860,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1177,(R Z4848 u78 78),Z1177,Z1177⟩,⟨(R u106 Z2175 106),Z5858,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2881 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4191,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,Z5256,Z1396,Z1396⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z6194 u94 94),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨(R u121 Z3037 121),(R (R Z7172 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4403,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5419 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6518,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R (R Z7387 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4769 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1974 u101 101),Z5687,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u53 Z2732 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),(R Z4891 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z5958,Z2194,Z2194⟩,⟨(R u57 Z2914 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4246,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),Z5304,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2385 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3094,(R Z7205 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R Z784 u32 32),Z4504,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1752 106),(R Z5474 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3420,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R (R Z7807 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u86 Z1118 86),(R Z4793 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2028 103),Z5800,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2761 53),Z6886,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3995 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5199,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨Z2946,Z7062,Z2946,Z2946⟩⟩,⟨⟨Z659,Z4304,Z659,Z659⟩,⟨(R Z1499 u125 125),Z5333,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2439 109),Z6358,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4650,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 Z1808 103),(R Z5499 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3488,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R Z7622 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4686,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),Z5556,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2683,Z6744,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R (R Z7850 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1157,(R Z4821 u78 78),Z1157,Z1157⟩,⟨Z2067,Z5846,Z2067,Z2067⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6928,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4038 u78 78),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1340 u94 94),Z5228,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2274,(R Z6130 u94 94),Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R Z7135 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4359 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1583 96),Z5406,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2487,Z6450,Z2487,Z2487⟩,⟨(R Z3263 u125 125),(R (R Z7331 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z4717,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z5582,Z1961,Z1961⟩,⟨Z2710,Z6787,Z2710,Z2710⟩⟩,⟨⟨(R Z328 u79 79),Z3866,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,(R Z4872 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2179 106),Z5862,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2892,(R (R Z6981 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z563 4),Z4200,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,Z5282,Z1404,Z1404⟩,⟨Z2348,Z6218,Z2348,Z2348⟩,⟨Z3068,Z7179,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z725 15),Z4414,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u1 Z1668 1),(R Z5427 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6534 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R (R Z7397 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4777 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2010 103),Z5692,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2738 117),Z6852,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3959,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4895 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨(R u57 Z2921 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z605,(R Z4254 u91 91),Z605,Z605⟩,⟨Z1453,Z5308,Z1453,Z1453⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨(R Z3101 u128 128),Z7223,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z811,Z4510,Z811,Z811⟩,⟨Z1773,(R Z5478 u91 91),Z1773,Z1773⟩,⟨Z2611,(R (R Z6650 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3758,Z7819,(R u68 Z167 68)⟩,⟨(R u86 Z1125 86),(R Z4797 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2042,Z5805,Z2042,Z2042⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6898,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4013 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,Z5204,Z1299,Z1299⟩,⟨(R Z2239 u105 105),Z6050,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 Z2951 57),(R Z7072 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z663,Z4310,Z663,Z663⟩,⟨Z1519,Z5339,Z1519,Z1519⟩,⟨Z2455,Z6378,Z2455,Z2455⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z7271 u64 64) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u86 Z897 86),Z4660,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1825 4),(R Z5503 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R (R Z6706 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3495,(R (R Z7565 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,Z7581,(R u1 Z9 1)⟩,⟨Z914,Z4668,Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5508 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6718,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z172 68),Z3775,(R (R Z7831 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1130,(R (R Z4806 u78 78) u91 91),Z1130,Z1130⟩,⟨(R Z2052 u39 39),Z5813,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6907 u94 94),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4023 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1312,(R Z5210 u91 91),Z1312,Z1312⟩,⟨Z2249,Z6078,Z2249,Z2249⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7080,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z668,(R Z4334 u91 91),Z668,Z668⟩,⟨Z1564,Z5386,Z1564,Z1564⟩,⟨Z2465,Z6402,Z2465,Z2465⟩,⟨(R Z3232 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7641,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4696,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1926,Z5570,Z1926,Z1926⟩,⟨Z2697,(R Z6754 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R Z254 u22 22),Z3830,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1163,(R Z4840 u78 78),Z1163,Z1163⟩,⟨Z2073,Z5851,Z2073,Z2073⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6937,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4044 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1352,Z5233,Z1352,Z1352⟩,⟨(R u106 Z2282 106),Z6158,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4368 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1638 96),Z5411,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z6486,Z2498,Z2498⟩,⟨Z3333,(R Z7353 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),Z4722,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z5673,Z1966,Z1966⟩,⟨Z2717,(R (R Z6805 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4884 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5867,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z2904,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z580 68),Z4230,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z5296,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2370 u42 42) u45 45),Z6250,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3076,(R Z7192 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z731 15),Z4489,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1724,(R Z5447 u91 91),Z1724,Z1724⟩,⟨Z2581,(R Z6562 u94 94),Z2581,Z2581⟩,⟨Z3382,Z7428,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R (R Z7786 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z4782 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2021 103),Z5703,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R Z6877 u64 64) u128 128),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3985 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R Z4900 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,Z6002,Z2221,Z2221⟩,⟨(R u121 Z2930 121),Z7044,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4291,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1484,(R Z5313 u91 91),Z1484,Z1484⟩,⟨(R u109 Z2428 109),Z6326,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7237 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u39 39),(R Z5492 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2639,(R (R Z6669 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3462,Z7483,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,(R (R Z7587 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z930,Z4676,Z930,Z930⟩,⟨(R u68 Z1848 68),Z5527,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,Z6732,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R (R Z7839 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z4810 u78 78) u91 91),Z1137,Z1137⟩,⟨(R u103 Z2057 103),Z5839,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2808 53),Z6914,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4028 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1328,(R Z5217 u91 91),Z1328,Z1328⟩,⟨(R Z2266 u42 42),(R (R Z6098 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2979 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z672,(R Z4349 u91 91),Z672,Z672⟩,⟨Z1568,Z5399,Z1568,Z1568⟩,⟨(R Z2475 u64 64),Z6418,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3237,(R Z7297 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R (R Z7659 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4700,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z5574,Z1937,Z1937⟩,⟨Z2701,(R Z6769 u94 94),Z2701,Z2701⟩⟩,⟨⟨(R Z276 u78 78),Z3854,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1169,(R Z4845 u78 78),Z1169,Z1169⟩,⟨(R u57 Z2099 57),Z5855,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2869,(R (R Z6945 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z548 4),(R Z4048 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1366,Z5252,Z1366,Z1366⟩,⟨Z2293,Z6174,Z2293,Z2293⟩,⟨(R u121 Z3027 121),Z7167,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4398,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5415,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6506,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3351,Z7366,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,(R Z7735 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4730,Z1023,Z1023⟩,⟨(R Z1971 u101 101),Z5677,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u53 Z2726 53),Z6820,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),(R Z4888 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R Z2909 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4239,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,Z5301,Z1435,Z1435⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6274,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3088,Z7199,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z767 15),Z4498,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z1746 106),(R Z5451 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2599,Z6602,Z2599,Z2599⟩,⟨Z3415,(R Z7444 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R (R Z7793 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u86 Z1108 86),(R Z4787 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5707,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2756 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3991 u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5193 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z7053,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z656,Z4301,Z656,Z656⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5325 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2433,Z6342,Z2433,Z2433⟩,⟨Z3178,(R Z7248 u94 94),Z3178,Z3178⟩⟩,⟨⟨Z864,Z4616,Z864,Z864⟩,⟨(R u103 Z1802 103),(R Z5496 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2648,Z6682,Z2648,Z2648⟩,⟨Z3470,(R (R Z7500 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7604 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z941,Z4682,Z941,Z941⟩,⟨(R u68 Z1857 68),Z5531,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,(R Z6738 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),Z3792,(R (R Z7845 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1154,(R Z4817 u78 78),Z1154,Z1154⟩,⟨(R u103 Z2062 103),Z5843,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2821 53),Z6920,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4035 u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1337 u94 94),(R Z5221 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2271 106),Z6114,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2999,(R (R Z7127 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z706 15),(R Z4355 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1572 15),Z5403,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2480 u64 64),Z6434,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3601,(R (R Z7681 u64 64) u128 128),Z35⟩,⟨(R u4 Z990 4),Z4708,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1948,Z5579,Z1948,Z1948⟩,⟨Z2706,Z6781,Z2706,Z2706⟩⟩,⟨⟨(R Z304 u39 39),Z3861,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1178,(R Z4869 u78 78),Z1178,Z1178⟩,⟨(R u106 Z2176 106),Z5859,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2883 u64 64),Z6973,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4192,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R (R u109 (R Z2345 u101 101) 109) u125 125),Z6206,(R (R u109 (R Z2345 u101 101) 109) u125 125),(R (R u109 (R Z2345 u101 101) 109) u125 125)⟩,⟨(R u121 Z3039 121),Z7173,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4404,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5424 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6522,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R (R Z7391 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4770 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1975 u101 101),Z5689,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u53 Z2735 53),(R Z6839 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,(R Z4892 u78 78),Z1218,Z1218⟩,⟨Z2196,Z5962,Z2196,Z2196⟩,⟨(R u57 Z2917 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z595,Z4248,Z595,Z595⟩,⟨(R Z1444 u91 91),Z5305,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2386 106),Z6294,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3098,(R (R Z7214 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u96 Z803 96),Z4505,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u106 Z1755 106),(R Z5475 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2608,Z6638,Z2608,Z2608⟩,⟨Z3422,Z7457,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R (R Z7814 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u86 Z1121 86),(R Z4794 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5802,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2780 117),Z6888,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3996 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),Z5201,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u105 105),Z6034,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u57 Z2947 57),Z7065,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,Z4305,Z660,Z660⟩,⟨Z1506,Z5335,Z1506,Z1506⟩,⟨(R u109 (R u103 Z2441 103) 109),(R Z6362 u94 94),(R u109 (R u103 Z2441 103) 109),(R u109 (R u103 Z2441 103) 109)⟩,⟨(R Z3182 u64 64),Z7261,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4652,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1815,(R Z5500 u91 91),Z1815,Z1815⟩,⟨Z2661,(R (R Z6698 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3489,Z7535,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R (R Z7626 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),Z4688,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),Z5566,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,Z6745,Z2684,Z2684⟩⟩,⟨⟨(R Z225 u101 101),Z3826,(R (R Z7851 u64 64) u128 128),(R Z225 u101 101)⟩,⟨Z1158,(R Z4822 u78 78),Z1158,Z1158⟩,⟨Z2068,Z5847,Z2068,Z2068⟩,⟨(R u117 Z2836 117),Z6929,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4039 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1343,Z5229,Z1343,Z1343⟩,⟨Z2278,Z6142,Z2278,Z2278⟩,⟨(R u57 Z3003 57),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4360 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1588 96),Z5407,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2489,(R Z6454 u94 94),Z2489,Z2489⟩,⟨Z3317,Z7334,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z4718,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1962,Z5583,Z1962,Z1962⟩,⟨Z2713,Z6789,Z2713,Z2713⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1189,(R Z4873 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2180 106),Z5863,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2895,(R (R Z6991 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),Z4206,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1409,Z5283,Z1409,Z1409⟩,⟨Z2362,Z6222,Z2362,Z2362⟩,⟨Z3072,Z7182,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z726 15),Z4416,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u65 Z1689 65),(R Z5428 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6542 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R (R Z7410 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3696,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z147 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4778 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2011 103),Z5694,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2741 117),Z6853,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3963,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4896 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨(R u57 Z2922 57),Z7038,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4258,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1469,Z5309,Z1469,Z1469⟩,⟨Z2407,(R Z6310 u94 94),Z2407,Z2407⟩,⟨Z3102,Z7224,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z814 1),Z4512,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5479 u91 91),Z1779,Z1779⟩,⟨Z2613,Z6654,Z2613,Z2613⟩,⟨Z3430,(R (R Z7473 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,Z7821,(R u68 Z168 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4798 u78 78),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2044,Z5807,Z2044,Z2044⟩,⟨(R u117 Z2784 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4015 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,Z5205,Z1300,Z1300⟩,⟨(R Z2241 u105 105),Z6054,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u57 Z2953 57),Z7073,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4311,Z664,Z664⟩,⟨(R (R Z1521 u22 22) u32 32),Z5354,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2458,Z6382,Z2458,Z2458⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z7277 u64 64) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z899,Z4662,Z899,Z899⟩,⟨(R u4 Z1827 4),(R Z5504 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R (R Z6709 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41881 ok41881)
