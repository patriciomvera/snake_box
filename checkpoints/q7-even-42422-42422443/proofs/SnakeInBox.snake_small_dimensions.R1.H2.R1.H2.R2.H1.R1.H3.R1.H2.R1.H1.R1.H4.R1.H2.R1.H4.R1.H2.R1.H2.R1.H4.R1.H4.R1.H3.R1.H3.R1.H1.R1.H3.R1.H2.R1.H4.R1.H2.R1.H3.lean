import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s34113 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 1080976069681348684) (lf 2751782949) (lf 2751782949)) (node (lf 6778626117) (lf 8486529206778466173004) (lf 6778626117) (lf 6778626117)) (node (lf 9003074083391570215076) (lf 7969732118148251156512) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379454317793767374980) (lf 3522881) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 131953475846196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 138001326563388) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 7969849224932702535736) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 16107110512) (lf 29140480991253) (lf 29140480991253)) (node (lf 745555) (lf 1022435873675477028) (lf 745555) (lf 745555)) (lf 9445818464107210014928)) (node (node (lf 12819112087) (lf 15436144742) (lf 12819112087) (lf 12819112087)) (node (lf 9224218816401005428890) (lf 8043699249423435006004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353549) (lf 7674674273965792755724) (lf 8389353549) (lf 8389353549)) (lf 1024123))) (node (node (node (lf 1204363) (lf 3277083) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 1080989263820882020) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 9371954909019137376334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8560226086891635212320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 117661435084876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697860) (lf 140752723230734) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 1153049060572987452) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966046916740) (lf 3416479) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025317) (lf 9371783753541599313964) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 846777891659677752) (lf 1761367) (lf 1761367)) (lf 2023669)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 9298167918430513791028) (lf 139100905971885) (lf 139100905971885)) (node (lf 1794263) (lf 1153011674090078222) (lf 1794263) (lf 1794263)) (lf 1153060609606975676))) (node (node (node (lf 1105927) (lf 3260711) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 112161729380396) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 8486511200076538052698) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 1153035864822644772) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 96216999387275) (lf 3342681) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 138552290541646) (lf 3288719377) (lf 3288719377)) (node (lf 13893198023) (lf 1044959918186889238) (lf 13893198023) (lf 13893198023)) (node (lf 8523735119) (lf 1153049062452035672) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 11677319173) (lf 3825410069) (lf 3825410069)) (node (lf 12819161239) (lf 9372026947921477763116) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 1044938474623098940) (lf 118211661586583) (lf 118211661586583)) (lf 8121131109)) (node (node (lf 55528894308389) (lf 963865986695086126) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 8265069188806141919290) (lf 17114325179) (lf 17114325179)) (node (lf 17248821465) (lf 7969714097152671875092) (lf 17248821465) (lf 17248821465)) (lf 141304358904033))) (node (node (node (lf 598057) (lf 3178809) (lf 598057) (lf 598057)) (node (lf 103915728511147) (lf 119858445107246) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564335817) (lf 9298240000213807661152) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 7969849220534656024624) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 3457383) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328720) (lf 139652607492186) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595473) (lf 1022420480244023328) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488510992432)) (node (node (lf 50031738707987) (lf 14362001413) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716906541208) (lf 9298122879135705120814) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687640) (lf 972891875365814352) (lf 123159866687640) (lf 123159866687640)) (lf 8121147479)) (node (node (lf 8412526037914533249156) (lf 1035926879268028468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441185969645944864) (lf 1144016568390189114) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892579) (lf 8560226080294565445652) (lf 1892579) (lf 1892579)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 1026933973664432206) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 8855473095452583051340) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 7674674284960909033504) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3195205) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448843) (lf 1022424876948422668) (lf 5436448843) (lf 5436448843)) (node (lf 7584194661) (lf 1153030368606601272) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 17046683768) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 1022431475763118118) (lf 14430134419) (lf 14430134419)) (lf 9445818464106941382832)) (node (node (lf 1564833) (lf 16107233392) (lf 1564833) (lf 1564833)) (node (lf 4094124077) (lf 8855355988668131672116) (lf 4094124077) (lf 4094124077)) (node (lf 1024077) (lf 1153029266142167052) (lf 1024077) (lf 1024077)) (lf 2072827))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 126452763656294) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 981902374564741206) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 1153049058693939232) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 126457528238156) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 1022418280415428628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 1153035866567475262) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 3359103) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 9371873825534146887724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 972878681226281016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007219)) (node (node (lf 15100813457) (lf 918828890909671468) (lf 15100813457) (lf 15100813457)) (node (lf 138551150198956) (lf 9372026952319524274228) (lf 138551150198956) (lf 138551150198956)) (node (lf 17114521807) (lf 1153018271159943182) (lf 17114521807) (lf 17114521807)) (lf 1720444884832141422))) (node (node (node (lf 581639) (lf 3391789) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 9371972930014716657754) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461640) (lf 1153024869840420902) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 125358687682646) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412365) (lf 1022408385213284378) (lf 53331750412365) (lf 53331750412365)) (lf 17114734831)) (node (node (lf 5973155865) (lf 12080685108) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270038) (lf 8043618181331607306286) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076770979996205891734) (lf 140754334220348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024117)) (node (node (lf 88255274414891845003001860) (lf 1008901982968873006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228358201) (lf 9298122885732774887482) (lf 4228358201) (lf 4228358201)) (node (lf 17248821409) (lf 1153011674492731412) (lf 17248821409) (lf 17248821409)) (lf 1157564759124345056))) (node (node (node (lf 1384583) (lf 3309881) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 131953073193006) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 9371981942711529554020) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 8560172052492199690288) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 3342697) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 15033368672) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 1022431475360464928) (lf 123709085556881) (lf 123709085556881)) (lf 141303419363561)) (node (node (lf 14698111123) (lf 14630469637) (lf 14698111123) (lf 14698111123)) (node (lf 34638576115739) (lf 9371927869829187059758) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 1044959922616074328) (lf 1794139) (lf 1794139)) (lf 17114783975)) (node (node (lf 10846892702916925472774) (lf 918836587491065914) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 9371873843126332932172) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1153049057888632852) (lf 57731139018789) (lf 57731139018789)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 117655797940229) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 1080976068808933452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288167) (lf 7674692299359418548256) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3162439) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 123157785346106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 1022405085873045518) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 7969849227131725791292) (lf 8389501029) (lf 8389501029))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 8855220876281263800364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973368901) (lf 1022420481317765168) (lf 5973368901) (lf 5973368901)) (lf 958515)) (node (node (lf 12819062927) (lf 1106040) (lf 12819062927) (lf 12819062927)) (node (lf 68723570860077) (lf 9371909858729212428340) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843419) (lf 6124985643284297842702) (lf 1843419) (lf 1843419)) (lf 2072701))) (node (node (node (lf 106501) (lf 3178789) (lf 106501) (lf 106501)) (node (lf 3020251147) (lf 1135039056419192944) (lf 3020251147) (lf 3020251147)) (node (lf 7896134315035445444742) (lf 8855446079352376918102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 7010591500505180471332) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 139651667968076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551622) (lf 1022431474555158548) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 8560226106682844512324) (lf 1957999) (lf 1957999))) (node (node (lf 1237139) (lf 3473791) (lf 1237139) (lf 1237139)) (node (lf 12416606359) (lf 9371927868729675431980) (lf 12416606359) (lf 12416606359)) (node (lf 14564384967) (lf 140752723574840) (lf 14564384967) (lf 14564384967)) (lf 2056419)) (node (node (lf 87650737709102135901454371) (lf 1035922481221517356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341883) (lf 7896125300132025040954) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465285902542) (lf 7969849201842958352398) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 14093884496544902529086))) (node (node (node (lf 1630343) (lf 3359023) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 11543707692) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877828) (lf 9372026973210245202010) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110232232) (lf 7010591507102250238000) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288473615) (lf 3375461) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 138552827412566) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412305) (lf 1022424877887946778) (lf 53331750412305) (lf 53331750412305)) (lf 16040911055)) (node (node (lf 14563877015) (lf 12483354682) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 8265060175009817395246) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 140754334236734) (lf 66526963769431) (lf 66526963769431)) (lf 958517)) (node (node (lf 99517413499043) (lf 95666438078510) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228325409) (lf 9298140900131284402234) (lf 4228325409) (lf 4228325409)) (node (lf 141302345375905) (lf 7010555462912068419604) (lf 141302345375905) (lf 141302345375905)) (lf 3187075))) (node (node (node (lf 1384581) (lf 3440955) (lf 1384581) (lf 1384581)) (node (lf 130304812916909) (lf 102266661453876) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521035) (lf 1144039658134372452) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 7969930285327948841008) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 3285391) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 131956697071716) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966728) (lf 140752723378208) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507191877809)) (node (node (lf 120409073868947) (lf 15033171973) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 9298194936729743179822) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698569883) (lf 1152999579327774732) (lf 14698569883) (lf 14698569883)) (lf 2023655)) (node (node (lf 11745435815) (lf 1026922978548154426) (lf 11745435815) (lf 11745435815)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1153018271696814102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 1135026961791287386) (lf 12416524455) (lf 12416524455)) (node (lf 56630151028807) (lf 963883578008715342) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 7969849211738563002400) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3342663) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 12483231802) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 1022420479036063758) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 7969930291925018607676) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 8486313016404165951532) (lf 103916265447589) (lf 103916265447589)) (node (lf 729109) (lf 1044959919931719728) (lf 729109) (lf 729109)) (lf 974899)) (node (node (lf 1237135) (lf 16912539772) (lf 1237135) (lf 1237135)) (node (lf 68723570810925) (lf 9371927873127721943092) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843407) (lf 6124994650483552600078) (lf 1843407) (lf 1843407)) (lf 141304224653501))) (node (node (node (lf 1155205) (lf 3309861) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 1144052852877934716) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 1035945570093285462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 7969840206738331500580) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43433863536651) (lf 3490135) (lf 43433863536651) (lf 43433863536651)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 1022405086409916438) (lf 14027448519) (lf 14027448519)) (node (lf 7584210991) (lf 1153049061109858372) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 98964972404743) (lf 2214797335) (lf 2214797335)) (node (lf 12416508055) (lf 9371954890327439704108) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 891816086956720188) (lf 119311441649815) (lf 119311441649815)) (lf 1728691)) (node (node (lf 11476983971) (lf 1135001673158066220) (lf 11476983971) (lf 11476983971)) (node (lf 1564859) (lf 918836586618650682) (lf 1564859) (lf 1564859)) (node (lf 6510223393) (lf 1153040261392826382) (lf 6510223393) (lf 6510223393)) (lf 17249067199))) (node (node (node (lf 335889) (lf 3391797) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 102266258800686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 9298185957018279116896) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 1153022671488221232) (lf 1007725) (lf 1007725))) (node (node (lf 5435957261) (lf 3539301) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 126458467762266) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 1022408385615937568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9372026984762097385646)) (node (node (lf 12416458905) (lf 13691314252) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 8265069182209072152622) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1044959921273897028) (lf 8120901657) (lf 8120901657)) (lf 138554908639412)) (node (node (lf 125905692598437) (lf 918833288956182580) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094042145) (lf 8855446063959214129210) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 1153022669609173012) (lf 843875) (lf 843875)) (lf 3293443))) (node (node (node (lf 1646737) (lf 3375425) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 119858847760436) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 1135033558257041510) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 1153049059767681072) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 1022420480512458788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 141303419314385)) (node (node (lf 10805797007) (lf 15301910628) (lf 10805797007) (lf 10805797007)) (node (lf 105015911211163) (lf 7527109350565335220276) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510305357) (lf 6493992581253686394892) (lf 6510305357) (lf 6510305357)) (lf 13872496543863466164280)) (node (node (lf 15503515811) (lf 1135009369605242938) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 9371927886321861476428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 1153018271965249562) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326221))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 112159112495180) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 8855464088253328293964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7674638256163890004000) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 12080578612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 1022405085738827788) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 1153025970560024632) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 138554572243056) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1044959919126413348) (lf 6107619411) (lf 6107619411)) (lf 9445818464107210014896)) (node (node (lf 1319063) (lf 16107044869) (lf 1319063) (lf 1319063)) (node (lf 9224227823600260169882) (lf 8265060178308352278580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794701) (lf 1153024868095590412) (lf 794701) (lf 794701)) (lf 1040507))) (node (node (node (lf 1335435) (lf 3178785) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 125353252028516) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 9371972923417646891086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1153035864554209312) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 119860458373196) (lf 131403519221927) (lf 131403519221927)) (node (lf 936861435992506508) (lf 1022405086275698708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177901) (lf 7969885257028256448574) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966248267908) (lf 3441021) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702591025301) (lf 8265060173910305767468) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1022420481854636088) (lf 48934106488855) (lf 48934106488855)) (lf 2056437)) (node (node (lf 6509830169) (lf 783720902088310828) (lf 6509830169) (lf 6509830169)) (node (lf 103916332548268) (lf 9371954894725486215220) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114554575) (lf 1153012773601722382) (lf 17114554575) (lf 17114554575)) (lf 1153060609606910140))) (node (node (node (lf 122887) (lf 3309863) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 113261241024556) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 8855446081551400173658) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 1153040262869221412) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11745239183) (lf 3359067) (lf 11745239183) (lf 11745239183)) (node (lf 7583703087) (lf 139651802185806) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 140752723296278) (lf 13893165199) (lf 13893165199)) (lf 8523735087)) (node (node (lf 5972893717) (lf 11678031918) (lf 5972893717) (lf 5972893717)) (node (lf 16577257623) (lf 1144008871808794668) (lf 16577257623) (lf 16577257623)) (node (lf 16577650887) (lf 1044959920737026108) (lf 16577650887) (lf 16577650887)) (lf 991349)) (node (node (lf 55528894341157) (lf 963865986829303854) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564847) (lf 9298086856935755857978) (lf 1564847) (lf 1564847)) (node (lf 15101272225) (lf 1153009475469443092) (lf 15101272225) (lf 15101272225)) (lf 141304224686305))) (node (node (node (lf 79791760605869320014184452) (lf 3211577) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 123156980039726) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077641) (lf 1144037459111116896) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 8560145030894435418160) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 3211625) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026295952) (lf 125359358771296) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 1022421579755667488) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488510795824)) (node (node (lf 50031738707979) (lf 14362386518) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 1022435876628267088) (lf 119311374549144) (lf 119311374549144)) (lf 8523800679)) (node (node (lf 8412526040113556504708) (lf 1080962875541815348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441185969377509408) (lf 9372080998813587701818) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859779) (lf 1153035863748902932) (lf 1859779) (lf 1859779)) (lf 3178761)))) (node (node (node (node (lf 286731) (lf 3227925) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 1035941172919189582) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 1035940072535146572) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 7969822190140798730272) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 1022431474018287628) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 7969930289725995352120) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 139654889193596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 1044959919260631078) (lf 14698569923) (lf 14698569923)) (lf 9445818463007429755056)) (node (node (lf 10403111055) (lf 983045) (lf 10403111055) (lf 10403111055)) (node (lf 8389107771) (lf 9371864822732938641460) (lf 8389107771) (lf 8389107771)) (node (lf 15101288663) (lf 1153035863212032012) (lf 15101288663) (lf 15101288663)) (lf 2089211))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 1135033558256893957) (lf 3154485291) (lf 3154485291)) (node (lf 127007486173379) (lf 9298140915524447191126) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 6936768495413189017636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774698310208405636) (lf 3260753) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 131955086458956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027648652) (lf 846758100450377748) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484301) (lf 8560262132181328658494) (lf 16980484301) (lf 16980484301))) (node (node (lf 1252047977019793414) (lf 3383707) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 9002839869819446395028) (lf 8265105209906579554348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1022435875017654328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023651)) (node (node (lf 123156108083344) (lf 963864887183458348) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 1144013269855305780) (lf 138551150149804) (lf 138551150149804)) (node (lf 1761487) (lf 7674674275065304383502) (lf 1761487) (lf 1761487)) (lf 14093884496544902529086))) (node (node (node (lf 1171591) (lf 3440941) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 9298194960918998990938) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110461608) (lf 1153025969352065062) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 126458199326806) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 846761398985261082) (lf 62127843434573) (lf 62127843434573)) (lf 16175194319)) (node (node (lf 10268893333) (lf 12080021511) (lf 10268893333) (lf 10268893333)) (node (lf 1107986675349635222) (lf 8264979110216524578862) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 1022424880303865918) (lf 1777753) (lf 1777753)) (lf 8389566517)) (node (node (lf 88255274414894044227608580) (lf 1008901983103090734) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228358193) (lf 8265123232001670463546) (lf 4228358193) (lf 4228358193)) (node (lf 141302345441489) (lf 6494001592850987663380) (lf 141302345441489) (lf 141302345441489)) (lf 141304291786976))) (node (node (node (lf 1646727) (lf 3326265) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 11677925422) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 9298240002412830916708) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 1153029268558086192) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 3359083) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579089) (lf 972865487086747680) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074417)) (node (node (lf 12550627467) (lf 14630821978) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 8855446057362144362542) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107586587) (lf 140751984681048) (lf 6107586587) (lf 6107586587)) (lf 17114783959)) (node (node (lf 88859811084653856798556166) (lf 927843786745823290) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97322144410151951708749891) (lf 8265105227498765598796) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 7969714098252183502870) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 117656670634070) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 9298239989218691383372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 7969840204539308245024) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3211591) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 125356808634426) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448781) (lf 1022407284896333838) (lf 5436448781) (lf 5436448781)) (node (lf 7315693645) (lf 1153025970828460092) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 9371729710346070769708) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973368853) (lf 1022424879364341808) (lf 5973368853) (lf 5973368853)) (lf 1007735)) (node (node (lf 1269903) (lf 16912449541) (lf 1269903) (lf 1269903)) (node (lf 4094074925) (lf 8412697181293080428596) (lf 4094074925) (lf 4094074925)) (node (lf 17114603735) (lf 6493920524759159963662) (lf 17114603735) (lf 17114603735)) (lf 14020088513050675347516))) (node (node (node (lf 172037) (lf 3195173) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 138547391594616) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 9298167937122211463254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 7231952429390097743908) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 117661569302606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 1022435872601735188) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 1153035866970128452) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 12819308711) (lf 8486511174787770613804) (lf 12819308711) (lf 12819308711)) (node (lf 16577667287) (lf 855787289937690684) (lf 16577667287) (lf 16577667287)) (lf 2056371)) (node (node (lf 11208532131) (lf 1080958477495304236) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 8265060181606887161914) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1153025967741452302) (lf 1843297) (lf 1843297)) (lf 17249067255))) (node (node (node (lf 204807) (lf 3457327) (lf 204807) (lf 204807)) (node (lf 90671650296583557193433100) (lf 138550008840236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512069) (lf 1135026961187274842) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 7231952435987167510576) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5435957263) (lf 3391845) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 1022435873004388378) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023)) (node (node (lf 10805780629) (lf 13690830853) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 9298077843139431333934) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882121) (lf 1022425980218163268) (lf 66526426882121) (lf 66526426882121)) (lf 16980549861)) (node (node (lf 125905692565667) (lf 1135002771930857479) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228259873) (lf 9371927876426256826426) (lf 4228259873) (lf 4228259873)) (node (lf 1153045214162190496) (lf 1153018271562596372) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195139))) (node (node (node (lf 1646725) (lf 3473723) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 9372081021903331885156) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 1153035865627951152) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 3375473) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 15301804132) (lf 1532083) (lf 1532083)) (node (lf 8265082710607389065360) (lf 1022408385884373028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507057856689)) (node (node (lf 120409073868939) (lf 15033475168) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559979) (lf 9298239972726016966702) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698504347) (lf 7010429357724455305228) (lf 14698504347) (lf 14698504347)) (lf 2023639)) (node (node (lf 15503532199) (lf 1080966174076698682) (lf 15503532199) (lf 15503532199)) (node (lf 13624729795) (lf 8412697194487219961932) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 1153022669743390742) (lf 130307766132901) (lf 130307766132901)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1144034161046044762) (lf 15637749927) (lf 15637749927)) (node (lf 56630687899719) (lf 9298140911126400680014) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 1153025968949411872) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 138550948364346) (lf 105015240155307) (lf 105015240155307)) (node (lf 112713566560397) (lf 1022424877082640398) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1153035866433257532) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9371756731943835041836) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973254165) (lf 140749300326448) (lf 5973254165) (lf 5973254165)) (lf 811059)) (node (node (lf 1564823) (lf 17046683653) (lf 1564823) (lf 1564823)) (node (lf 103916399665325) (lf 8412724202890844700724) (lf 103916399665325) (lf 103916399665325)) (node (lf 2089185) (lf 7305586271203111387150) (lf 2089185) (lf 2089185)) (lf 139104664527037))) (node (node (node (lf 1220741) (lf 3162407) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 95669054717996) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9298194958719975735382) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1153024869706203172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961448974183116652550) (lf 3178841) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 126457662455886) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858267791) (lf 846759199962005526) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 7969930297422576746566) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 11543085061) (lf 3825410071) (lf 3825410071)) (node (lf 16577405095) (lf 9371972904725949218860) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 936852083230507068) (lf 135804250415255) (lf 135804250415255)) (lf 9224480056518695862450)) (node (node (lf 8338730055520019054755) (lf 810743599364210734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 9298077849736501100602) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 1153049057485979662) (lf 53332287299617) (lf 53332287299617)) (lf 9445881521099734106302))) (node (node (node (lf 598033) (lf 3424565) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 112161863598126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 9371972933313251541088) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 7969840213335401267248) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 131956025983066) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 1022413883174158368) (lf 123709085573325) (lf 123709085573325)) (lf 1974385)) (node (node (lf 14563942553) (lf 13825515598) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 8486430111093989425198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 140752723673156) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023543)) (node (node (lf 125906229502117) (lf 927840488210939956) (lf 125906229502117) (lf 125906229502117)) (node (lf 3825606689) (lf 9298167921729048674362) (lf 3825606689) (lf 3825606689)) (node (lf 811075) (lf 1153024868632461332) (lf 811075) (lf 811075)) (lf 3416479))) (node (node (node (lf 1384601) (lf 3408193) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 123157382692916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198019) (lf 1144040757646000230) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 7969840217733447778360) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 15436021862) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 1022424878559035428) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419314353)) (node (node (lf 12819112091) (lf 15301927012) (lf 12819112091) (lf 12819112091)) (node (lf 9224227824150620029098) (lf 8043618184630142189620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402715) (lf 6789194529629104635916) (lf 8389402715) (lf 8389402715)) (lf 13872496543863466033208)) (node (node (lf 15503581351) (lf 1135009369000722439) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1153024869035114522) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162383))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1135019265209892940) (lf 3825541159) (lf 3825541159)) (node (lf 112713432342723) (lf 1026932873280389196) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127207) (lf 7969786161343779700768) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1006739467) (lf 3359043) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 138550545711156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 846753702403866636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023323630321834) (lf 7969876246530466807864) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 3473779) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 139654083887216) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 846767996055027750) (lf 14698602707) (lf 14698602707)) (lf 8892402629997261095088)) (node (node (lf 12819112079) (lf 16107217008) (lf 12819112079) (lf 12819112079)) (node (lf 1548349) (lf 8412634130898297126964) (lf 1548349) (lf 1548349)) (node (lf 1024097) (lf 7969849200743446724620) (lf 1024097) (lf 1024097)) (lf 1007707))) (node (node (node (lf 1597579) (lf 3211553) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1135032459349426276) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 9298194954321929224270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 8560262115688654241824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 123158993305676) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 1022407285298987028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1153030369009254462) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 918828890037256236) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788998) (lf 1022424879901212728) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2007267)) (node (node (lf 6509830161) (lf 810742499852582956) (lf 6509830161) (lf 6509830161)) (node (lf 1135011022429913260) (lf 1026919679140855860) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1794255) (lf 7969786151448175050766) (lf 1794255) (lf 1794255)) (lf 1139548161054703804))) (node (node (node (lf 188423) (lf 3326247) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 117659287601196) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 9298167939321234718810) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 8560081975002093977638) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3391835) (lf 11745222795) (lf 11745222795)) (node (lf 3288703017) (lf 119861129461846) (lf 3288703017) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 1022405086678351898) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7449731119)) (node (node (lf 3825475609) (lf 11677319175) (lf 3825475609) (lf 3825475609)) (node (lf 855785096216887446) (lf 9372080991117006307372) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14430036119) (lf 140750105632828) (lf 14430036119) (lf 14430036119)) (lf 8121131061)) (node (node (lf 88253503491431971867082756) (lf 981880385204600878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 8043744288718243676218) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 6493992585651732906004) (lf 17248821457) (lf 17248821457)) (lf 141304291885296))) (node (node (node (lf 1187975) (lf 3227961) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 125356003328046) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638143177) (lf 9372081019704308629600) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1153025970023153712) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3260777) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 126458870415456) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579145) (lf 1022424878290599968) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488242360368)) (node (node (lf 1270064574753816586) (lf 14362001415) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638710399003) (lf 8265123225404600696878) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1044959922079203408) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8523800663)) (node (node (lf 8412526040113757855876) (lf 98964972961844) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1441184869865881632) (lf 8412643151291691417676) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859747) (lf 8560262109091584475156) (lf 1859747) (lf 1859747)) (lf 3211529)))) (node (node (node (node (lf 548875) (lf 3277077) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 113258624122958) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 9298194953222417596492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 1153022670414479392) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3293509) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 117660227125306) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167996941) (lf 1044959917515800588) (lf 5167996941) (lf 5167996941)) (node (lf 7584194637) (lf 1153035866164822072) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 6641611587432091074604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 1022418282294476848) (lf 14698569875) (lf 14698569875)) (lf 974965)) (node (node (lf 12819062935) (lf 1089656) (lf 12819062935) (lf 12819062935)) (node (lf 33539064504365) (lf 8043744285419708792884) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101288655) (lf 1153040261258608652) (lf 15101288655) (lf 15101288655)) (lf 2056411))) (node (node (node (lf 7158066364012550996100) (lf 3359011) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251171) (lf 1135033558861054054) (lf 3020251171) (lf 3020251171)) (node (lf 127008023044291) (lf 8412724221582542372950) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 7010555471708161441828) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918813498284261508) (lf 3342673) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 13691191372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 1022420479438716948) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1153040264614051902) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253527) (lf 3408255) (lf 1253527) (lf 1253527)) (node (lf 9002857884217955877012) (lf 963864886311043116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 1044959920468590648) (lf 14564384979) (lf 14564384979)) (lf 2023635)) (node (node (lf 1335331) (lf 981879285692973100) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 2089175) (lf 1153022669206519822) (lf 2089175) (lf 2089175)) (lf 1720444884832141374))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 9371981937213971415130) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 1153049059096592422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973581) (lf 3490145) (lf 1140973581) (lf 1140973581)) (node (lf 7583703057) (lf 131955757547606) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412361) (lf 1022420479841370138) (lf 53331750412361) (lf 53331750412361)) (lf 16175194287)) (node (node (lf 10805780631) (lf 12080701492) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974287171734) (lf 8855274920576303972398) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288983) (lf 1044959920871243838) (lf 6510288983) (lf 6510288983)) (lf 958565)) (node (node (lf 99517145063587) (lf 1026916381478387758) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228358177) (lf 8412697184591615311930) (lf 4228358177) (lf 4228358177)) (node (lf 123709622460577) (lf 7010510426915794632724) (lf 123709622460577) (lf 123709622460577)) (lf 141304157569248))) (node (node (node (lf 1187973) (lf 3359035) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 138550143057966) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107553867) (lf 9372026978707803340900) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 7969885249331675054128) (lf 1941731) (lf 1941731))) (node (node (lf 14026940557) (lf 3391851) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353737) (lf 1022435873407041568) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363537)) (node (node (lf 14698111115) (lf 14630469639) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 9298167915131978907694) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107521051) (lf 140752723837016) (lf 6107521051) (lf 6107521051)) (lf 2089207)) (node (node (lf 10847144904496058220550) (lf 981886982274367546) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13356277955) (lf 963882478497087564) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1153009475603660822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 1135024762768031830) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1153024869437767712) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3227975) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 126456320278586) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167947789) (lf 1022408384407977998) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 1153029269363392572) (lf 7315693613) (lf 7315693613))) (node (node (lf 3556941843) (lf 3506553) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740181) (lf 6862999537914772619308) (lf 101716973740181) (lf 101716973740181)) (node (lf 5570600981) (lf 1022431476434206768) (lf 5570600981) (lf 5570600981)) (lf 974947)) (node (node (lf 1564827) (lf 16912523388) (lf 1564827) (lf 1564827)) (node (lf 8389107765) (lf 8486484157588052852788) (lf 8389107765) (lf 8389107765)) (node (lf 1843415) (lf 7010429358823966933006) (lf 1843415) (lf 1843415)) (lf 141304224719085))) (node (node (node (lf 303109) (lf 3227941) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 139646903238776) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 9371954913417183887446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 8560118002699601379364) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 119860592590926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920480632667160590) (lf 1044959918052671508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 8560262135479863541828) (lf 8523751535) (lf 8523751535))) (node (node (lf 1761431) (lf 3539327) (lf 1761431) (lf 1761431)) (node (lf 12819308695) (lf 8855446056262632734764) (lf 12819308695) (lf 12819308695)) (node (lf 14564384919) (lf 882808887701962812) (lf 14564384919) (lf 14564384919)) (lf 1859795)) (node (node (lf 11476967587) (lf 94566926450732) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 8412634134196832010298) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 1153029266276384782) (lf 6510288977) (lf 6510288977)) (lf 141304358953151))) (node (node (node (lf 204805) (lf 3309873) (lf 204805) (lf 204805)) (node (lf 90673421238059478307651620) (lf 139649520484396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 8486529217773582450784) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 7674674293757002055728) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 3424613) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849681) (lf 123159932829786) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553310987325458780586000) (lf 1044959918455324698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114718383)) (node (node (lf 12416393365) (lf 13691297868) (lf 12416393365) (lf 12416393365)) (node (lf 8120639541) (lf 9371864819434403758126) (lf 8120639541) (lf 8120639541)) (node (lf 8120967257) (lf 1022431477776384068) (lf 8120967257) (lf 8120967257)) (lf 16980549813)) (node (node (lf 125906229436579) (lf 1144009971790233646) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107697) (lf 8412724206189379584058) (lf 4094107697) (lf 4094107697)) (node (lf 1859683) (lf 7231952420594004721684) (lf 1859683) (lf 1859683)) (lf 3227907))) (node (node (node (lf 1253521) (lf 3522875) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 113261777895476) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 9298240003512342544486) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 8560262124484747264048) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 138553766936676) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 1022418281489170468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141303419347121)) (node (node (lf 981886983751221386) (lf 15033171975) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 9372026949020989390894) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 7010483400919983849484) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 66527500640313)) (node (node (lf 11745419427) (lf 102263507845178) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 981896877006602316) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 1153024868766679062) (lf 134705812644005) (lf 134705812644005)) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 123154228772960) (lf 11879653541) (lf 11879653541)) (node (lf 47834057990211) (lf 8412724217184495861838) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 1153029267484344352) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 139650460008506) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 8560262131081817030716) (lf 16175177957) (lf 16175177957))) (node (node (lf 83572884127876) (lf 3375485) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702859493557) (lf 8043618180232095678508) (lf 134702859493557) (lf 134702859493557)) (node (lf 565269) (lf 140752723509296) (lf 565269) (lf 565269)) (lf 679987)) (node (node (lf 1564815) (lf 17046741118) (lf 1564815) (lf 1564815)) (node (lf 139100906021045) (lf 8486511179185817124916) (lf 139100906021045) (lf 139100906021045)) (node (lf 14698602703) (lf 1153003977508569102) (lf 14698602703) (lf 14698602703)) (lf 1153060609606975724))) (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 9372026971011221946454) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 1153025969217847332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593089371192508422) (lf 3227993) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288719405) (lf 131955220676686) (lf 3288719405) (lf 3288719405)) (node (lf 14027448463) (lf 1022424877619511318) (lf 14027448463) (lf 14027448463)) (node (lf 7449927759) (lf 8560262142076933308496) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 11543814188) (lf 5972893719) (lf 5972893719)) (node (lf 16577405079) (lf 1035922480349102124) (lf 16577405079) (lf 16577405079)) (node (lf 14430134471) (lf 1022431477239513148) (lf 14430134471) (lf 14430134471)) (lf 2007157)) (node (node (lf 1351717) (lf 837765197128482862) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9371864826031473524794) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401054597152) (lf 5903633724897170210836) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 141304359002353))) (node (node (node (lf 335897) (lf 3473717) (lf 335897) (lf 335897)) (node (lf 90673421238059478307602444) (lf 113261375242286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 9298194964217533874272) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1153024870511509552) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328744) (lf 14630715482) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595533) (lf 1022418281220735008) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 14564139161) (lf 13825064967) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 9298086850338686091310) (lf 12416622761) (lf 12416622761)) (node (lf 123159866687688) (lf 1022431477910601798) (lf 123159866687688) (lf 123159866687688)) (lf 8523817079)) (node (node (lf 6641602578041397330052) (lf 981883683739484212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969646010416) (lf 9371954898024021098554) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811043) (lf 1153025968144105492) (lf 811043) (lf 811043)) (lf 3514795))) (node (node (node (lf 1646745) (lf 3440961) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698537163) (lf 1135039055815180400) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 1153024871048380472) (lf 1859755) (lf 1859755))) (node (node (lf 3422773267) (lf 3539313) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1022425978070679588) (lf 1728595) (lf 1728595)) (lf 132506789224625)) (node (node (lf 1319067) (lf 15435874309) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029082) (lf 8264979113515059462196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 745549) (lf 7231916387398939181068) (lf 745549) (lf 745549)) (lf 13872496543862660726840)) (node (node (lf 8486285992611741450374) (lf 1026932874152804428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6778560579) (lf 9298167931624653324364) (lf 6778560579) (lf 6778560579)) (node (lf 8707908163813707907236) (lf 8560262112390119358490) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211535))))) (node (node (node (node (node (lf 286727) (lf 3178773) (lf 286727) (lf 286727)) (node (lf 7046766631) (lf 1135019265344110668) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 9371972922318135263308) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1153018272367902752) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3178821) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1022420478901846028) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153029269094957112) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 16912449656) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1022424878693253158) (lf 14430134467) (lf 14430134467)) (lf 9445818464107209818288)) (node (node (lf 1319055) (lf 16107044871) (lf 1319055) (lf 1319055)) (node (lf 4094124085) (lf 8486421107193269551156) (lf 4094124085) (lf 4094124085)) (node (lf 8389402701) (lf 1153025967607234572) (lf 8389402701) (lf 8389402701)) (lf 1007675))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1080990363332509798) (lf 15637881001) (lf 15637881001)) (node (lf 113812943986883) (lf 9298239990318203011150) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 1153040262600785952) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835723) (lf 3211601) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458762415) (lf 125358016593996) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027697804) (lf 1022413882368851988) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 7969930293024530235454) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252013892092182534) (lf 3539325) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002857885867424759972) (lf 9371864818334892130348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 1022431476971077688) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2007251)) (node (node (lf 1297089471455625232) (lf 837764097616855084) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 138551150198964) (lf 9371972909123995729972) (lf 138551150198964) (lf 138551150198964)) (node (lf 2089179) (lf 8560081961807954444302) (lf 2089179) (lf 2089179)) (lf 2089087))) (node (node (node (lf 319495) (lf 3375405) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 119858310889516) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 9298185953719744233562) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 1153018272770555942) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892968591) (lf 3440987) (lf 13892968591) (lf 13892968591)) (node (lf 3288702993) (lf 123159664394326) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (lf 16175194343)) (node (node (lf 5972959257) (lf 11678048302) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270054) (lf 8264952088618760306734) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116066455) (lf 140752723607612) (lf 135804116066455) (lf 135804116066455)) (lf 8389566565)) (node (node (lf 88255274378863047984037892) (lf 981880385338818606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 8265105217603160948794) (lf 2089151) (lf 2089151)) (node (lf 15101206689) (lf 6789140490831622602772) (lf 15101206689) (lf 15101206689)) (lf 141304291885280))) (node (node (node (lf 1253511) (lf 3277113) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 126455514972206) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 9298194966416557129828) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 7674728336952530599984) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3309929) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1022425977802244128) (lf 132506252353741) (lf 132506252353741)) (lf 13577312604388730732592)) (node (node (lf 12550627475) (lf 14362402902) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 9298140893534214635566) (lf 33539064487963) (lf 33539064487963)) (node (lf 123159866572952) (lf 140751447810128) (lf 123159866572952) (lf 123159866572952)) (lf 7986798679)) (node (node (lf 1368103) (lf 1135006071070359604) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 927853681478058060) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1153040261795479572) (lf 1876069) (lf 1876069)) (lf 3227913)))) (node (node (node (node (lf 286739) (lf 3293461) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 1035945570965700694) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 9371981929517390020684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 7010609512704666730528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 119859250413626) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448837) (lf 1022399588314824718) (lf 5436448837) (lf 5436448837)) (node (lf 7584194605) (lf 1153040264211398712) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 8264925065921484406828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 981902380672499858) (lf 846773493613166640) (lf 981902380672499858) (lf 981902380672499858)) (lf 958547)) (node (node (lf 1269911) (lf 983047) (lf 1269911) (lf 1269911)) (node (lf 68723570860085) (lf 8265105214304626065460) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603739) (lf 1153049057351761932) (lf 17114603739) (lf 17114603739)) (lf 2056379))) (node (node (node (lf 1089541) (lf 3424547) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 1135033558256893959) (lf 3959791659) (lf 3959791659)) (node (lf 127008023109831) (lf 8486511197877514797142) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 1153018272636338212) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 138552156323916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 1153049060707205182) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429659287) (lf 3441023) (lf 14429659287) (lf 14429659287)) (node (lf 12416606375) (lf 9371909854331165917228) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748119) (lf 140749837197368) (lf 119311441748119) (lf 119311441748119)) (lf 2023603)) (node (node (lf 2617548835) (lf 1026915281966759980) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 7600977394952135344186) (lf 4228341807) (lf 4228341807)) (node (lf 2089167) (lf 1153024868229808142) (lf 2089167) (lf 2089167)) (lf 1720444884832075838))) (node (node (node (lf 1368199) (lf 3522861) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 131952938975276) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 9298239996915272777818) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 6936804530807277813808) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214731791) (lf 3514795) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 14362280022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 1022421579353014298) (lf 62128917192783) (lf 62128917192783)) (lf 17114718439)) (node (node (lf 12416393367) (lf 12483338298) (lf 12416393367) (lf 12416393367)) (node (lf 1107989973884518550) (lf 9297996778346138517550) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120901719) (lf 140752723623998) (lf 8120901719) (lf 8120901719)) (lf 7852564533)) (node (node (lf 125905424130211) (lf 1080959577006932014) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228325425) (lf 981886981401952314) (lf 4228325425) (lf 4228325425)) (node (lf 141302345441441) (lf 6936768486617095995412) (lf 141302345441441) (lf 141302345441441)) (lf 3162371))) (node (node (node (lf 1253509) (lf 3391803) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 139649654702126) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521091) (lf 1135032458745413732) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 1153030368069730352) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 3457387) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 126459138850916) (lf 1482931) (lf 1482931)) (node (lf 132506252353681) (lf 1044959918857977888) (lf 132506252353681) (lf 132506252353681)) (lf 141303419363505)) (node (node (lf 14698373275) (lf 14630838362) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 9371954891426951331886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 140753059471464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16577781975)) (node (node (lf 10847144907794660253702) (lf 1008908580038639674) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13624713411) (lf 9298122895628379537484) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 7969786155846221561878) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 119855693889626) (lf 11879653543) (lf 11879653543)) (node (lf 56629748359235) (lf 9372081008709192351820) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805189808295) (lf 7674701306558673305632) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3260743) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 131953878499386) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 846754801915494414) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 1153030368875036732) (lf 8389501005) (lf 8389501005))) (node (node (lf 3556974613) (lf 3539321) (lf 3556974613) (lf 3556974613)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 729157) (lf 972874283179769904) (lf 729157) (lf 729157)) (lf 974931)) (node (node (lf 12819030159) (lf 16912449543) (lf 12819030159) (lf 12819030159)) (node (lf 8389107757) (lf 981883682867068980) (lf 8389107757) (lf 8389107757)) (node (lf 17114603727) (lf 1153002877996924942) (lf 17114603727) (lf 17114603727)) (lf 141304224719037))) (node (node (node (lf 565253) (lf 3260709) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 1144052852743716988) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 9371972927815693402198) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1153022670682914852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43433863553039) (lf 3473751) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 123159127523406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 140752723279892) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1153040265016705092) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 95666437472263) (lf 1677910037) (lf 1677910037)) (node (lf 16577454265) (lf 9298167914032467279916) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415303) (lf 1022424880169648188) (lf 135804250415303) (lf 135804250415303)) (lf 1859763)) (node (node (lf 12013838499) (lf 1135001673023848492) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 8855355991966666555450) (lf 12819325103) (lf 12819325103)) (node (lf 6510288929) (lf 1153030365788028942) (lf 6510288929) (lf 6510288929)) (lf 17249067247))) (node (node (node (lf 204817) (lf 3375413) (lf 204817) (lf 204817)) (node (lf 90673421184014633310388236) (lf 98967723868206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 8855464099248444571744) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 7969822198936891752496) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 125358956118106) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461298454544) (lf 1022407286104293408) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16040714415)) (node (node (lf 14563877013) (lf 13690830855) (lf 14563877013) (lf 14563877013)) (node (lf 8120639529) (lf 7896134300734210031662) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 1022435875822960708) (lf 8120901705) (lf 8120901705)) (lf 16443547829)) (node (node (lf 99517413531813) (lf 837768495663366196) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094107681) (lf 8486511182484352008250) (lf 4094107681) (lf 4094107681)) (node (lf 827491) (lf 7969822183543728963604) (lf 827491) (lf 827491)) (lf 3260675))) (node (node (node (lf 1384593) (lf 3350935) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 117659824472116) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698520779) (lf 9372026979807314968678) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 1153040263674527792) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 139653278580836) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966672) (lf 846766896543399972) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507057660081)) (node (node (lf 10805797015) (lf 15033491552) (lf 10805797015) (lf 10805797015)) (node (lf 103916399583387) (lf 9372080992216517935150) (lf 103916399583387) (lf 103916399583387)) (node (lf 794715) (lf 1153009474932572172) (lf 794715) (lf 794715)) (lf 13872496543863466164312)) (node (node (lf 127005338427555) (lf 1135009369000722437) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161633475) (lf 9298140910026889052236) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 7969786158045244817434) (lf 128108474179749) (lf 128108474179749)) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 1035953267547095140) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 8855446074954330406990) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 1153030366995988512) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652990688889487364) (lf 3457357) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 113263388508236) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 1044959917650018318) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 1153040264479834172) (lf 16980517101) (lf 16980517101))) (node (node (lf 810731505810817156) (lf 3391869) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 8264979109117012951084) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063285182484) (lf 140754334122032) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 111830139851395718072385586)) (node (node (lf 855771900466610318) (lf 17046683655) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 139100906021037) (lf 8855446060660679245876) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114554583) (lf 1153009475066789902) (lf 17114554583) (lf 17114554583)) (lf 9445872513900345131196))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 102266124582956) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 1144031961552978006) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 1153029267752779812) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593105863934074886) (lf 3277145) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695688749) (lf 13825409102) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 1022435872735952918) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 1153040265822011472) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 11543830572) (lf 2214797333) (lf 2214797333)) (node (lf 12013854871) (lf 9371981911925203976236) (lf 12013854871) (lf 12013854871)) (node (lf 14430134423) (lf 972880880249536572) (lf 14430134423) (lf 14430134423)) (lf 8389599349)) (node (node (lf 55528357404707) (lf 918829990421299246) (lf 55528357404707) (lf 55528357404707)) (node (lf 140200551866543) (lf 7896134307331279798330) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272273) (lf 7969669061156398088212) (lf 15101272273) (lf 15101272273)) (lf 141304359002337))) (node (node (node (lf 598041) (lf 3522869) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 117659421818926) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 9371981940512506298464) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 7674701315354766327856) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 138553095848026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353743) (lf 846764697520144416) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510992464)) (node (node (lf 1269787) (lf 13825531982) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8265105211006091182126) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1044959921408114758) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121147495)) (node (node (lf 8412490009117514285188) (lf 1026919680013271092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441185969646010400) (lf 9298239979323086733370) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1876195) (lf 8560172037099036901396) (lf 1876195) (lf 1876195)) (lf 3547567))) (node (node (node (lf 1646761) (lf 3473729) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 126455917625396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 1144046255204139120) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 7674701319752812838968) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 139653412798566) (lf 31339638579237) (lf 31339638579237)) (node (lf 712787) (lf 1022431475628900388) (lf 712787) (lf 712787)) (lf 141303419117745)) (node (node (lf 10805764239) (lf 15435874311) (lf 10805764239) (lf 10805764239)) (node (lf 9224227824150619963546) (lf 7896125296833490157620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1024091) (lf 1153018271025725452) (lf 1024091) (lf 1024091)) (lf 13872496542763149099064)) (node (node (lf 1384489) (lf 1035940073407561804) (lf 1384489) (lf 1384489)) (node (lf 6778593349) (lf 9371954907919625748556) (lf 6778593349) (lf 6778593349)) (node (lf 9003056068993060733092) (lf 7010501426313609642016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p34113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1a3502f807200fc254502d91f6235a3e8c0430fa140ae35d86088fcf24243f38062905722b40d38877105540260319009038940a646a89111245409e0a78080853f0a7c0fe48bb9176204648c881092032484480871ea02f069c80b88149013246c4045025a02a1f925f8c58917e1408e07b812897ef2fdc7a4c5770afa2ff25fbcc450b062fda3f8cf490fe140862778080a03f0134027834ea03b1d3c481c91112061c7a42cc92110b122f648488bca037208c3fdc9190ff540660d388bd202f242441347b18ec61aec26284150f623e4c3044f678ece14947b38608914f229c80ac91b0fe1404e0cd834aa02304d41a5500f809a013c1a5500d87220e3c4d2500b81e20202804c8330fc9401e2bf8ad685b30b64040500580960ada41ac9091069400e0738080a0033b341ee4fff82ba02027fec26f07513fee16986cd05653fe609d81490a4d3fde28283f508613fd610481c484733f942ba86850a1a142c11e823900593ec617d82f91f393e0e3c586d51f6123ae3c587690d9e1eea45ac911116919a633486df1f0623aa7f9c0f3010121d6441887491c323ec4704ff1857a0a4a494c92910da1eae3c187ab0e320daa7f7c6e105720aba7f6c07f05c93fae3c7879f0e520dea7f4cf910d093dee3478f7a9ed317647b44fe78ec61aec3d44fe58cf61cd42ba4fe3883e18227f0c64b1fbf088c1b04fdd8a8a0d3a7edc92b10f13f6626e84c49faf0e5c7eac2bd07c13f4e23984a09f43117c0404ec98f1e3b1c1c08ec905f20bec7d0481b9232206a3f4c7e900c53b1e3c78683048a091c763486586b6209c484886490d3232c4344fd18a06149a3f0c7e1108d3f3e3508700923f1ad43d448ef91de19a23edc7db123d3f3626586e29f970bcc7b84fc984821a127e3cf9d0d09230e49588c28f5f1e0c3d74fc58f1e091c0b983809f8710bc7624fc18d821eba466c91f124221ea3eec7dd11993b8e3c78ee29f7f091c0b58f8f87723e3a2b0c54d0a4d15763c782f307720df2170c55d00fa158216ec2e100ee0b727dec773026a0d3a23fc8f30dc511ee23f847b00593eee7b78fb98f061d8c35d87aa8c1b17643064fb78bc21b44217876f0c413ed62398f809f671ef43dd4fb1877e1eea7d7c3c50f753eb610d82150bf53eae2f085e503f93ea676b87a89f4f1f8447586689f4b19a448e892b11d523263ee88c89f4724844624fa1890612040164f9f84763d963c782f31ec93e7623c8475005913de27b88c49f371cec7ccc09907ee043c0164f97873e1ab413e4f9585921b827c9c8df125d3e462f185e500593e3e3c782f307053e363b287a8913f23ec44f4f8b8d561e8a7c4c91f124223d23e8c7d10ff602f27c3cecb11e53e163478f6b0dc221447c1c92b11e53e063578f329eff1ad47bec7830f553dee16486e29ef3177c3a986a50bf53dde0638f7584820ef41594f738bbe1aa47994f718ee604d41a44f6f9eb624a27abc7831ead237e48888de9edb08cc1484f6b84560afc14848ed91da19a27b4c41f0c193d9e47088fb116d3d5e11583b3057a1ec47ab82909ecb0ee41bd4f6389fe14927b0c6750cd63d823d4c7830f513d863a985fa9ebf05741b04f5d84660b0c1484f5b92562472429c8fb10a53d663c18233076a0a5c3d88f5790a623ec4984f5581fe047a3f4c8f10fd13d4e17b873b02160d227a8c3ed08653d3e027860f054607f27a6c03d042a06cc0f04f4b81de06aa055c03904de02aa7a4c91b1049040e08281030e753d1e178837a9e8b0bbc1a44ec58ee23b12296c52d0a661cea7a1c03b02aa02027a0c5e10c2a1a1279fc1b303be07743ab83289e7b06cc0ef4f3b80a20fcc23984309e73339c21f8ce8898313041f984309e6b3cd479b8437086a12e41f684a09e6f114c22a84a09e6b13047614f338f1e08ec3424f318da23cbe23986849e4708dc7914f2d809e0864040411b8202046a795c10102aa046a794c2370d5e3c9e23b86848a87150c29e873a9e4b115425c84f89e471b4c1584f2180a211640404f1f9c521b747114f1d84de0b9278dc0391e2d3c6613a8f129e2f040418f811a9e2b3c4c05686af04f93c4e01c80aa9067246c419489192322242271c4e301013c463c486a50ea61e7a787c46301013c3648e87e110da23fc1b586650e3d3c2e32b865d0e3e0dac784c903122221c2783c0ff02413c1603a855e9e0713fc2a685249e0305a40b6802c9dff24ac4364efd83160d3a27bc7db125913c6278807909ed3bee3c183b50d8608cc3d78eeb06dd3b862eb874f0d2a3b8277cc2f1065917e62ef85f89def205448487fe9deb1dcc39d4ef38f1a11dc2ba4ef18f121aac23b87a50e4e15d2440c93507c21f7e3ef88809ddf0bcc39d4eed880e00b2773c74b0d320e643c94edf8f1e0bcc1bd486f8f063b9c3f0891d1dbe21bc3ed892d0f5a1ebc38686550f253b7e1b687111dbd3bae4968ee9924221ba773c78310da24a41b687190f593b96174836a9dc70bcc120837a9dc3070c2f84edf86de19743c94edd88be194276dc7fb1232229276cc7830d8608ac3d58ed78cd224b4476c92111d93b562a887611da71d14768c3550ef53b3e15e86c307660f743d58ecd90f23b2e49589289d9315d439c83809d8f15d4285850d00593b162f086d303f61882761c3f30871192e03a807b05c91926324807f0c95) (ReplayFast.packedGroup 6 0x3a2631184150c3137ce74485231be53dbe7b78792a17306dc0ee50b787da10c285ac6cf0ed2188430c821b0ca5030612180c10565224e449883b080542ce46489331fcd42c62a78524a15f1a943a9879c9c3f24443bb88cf919e242a6f6ce271c3e148c6f650ad8d4e10242fc50ab86a20c9a811c6a5204542a63ed890ca14f05742b350a5844e1932851c7410c4e1de2850c2270ca1427e3f2884303d1427610387e6a137055408f508784820dea83ec6271ed71a4c7b5504383b60c9a815c7d30ff9408e3a985f89feb1aac3ce4fe3843a07927d9c7431f5f15543bb4f8581c602027b5c4010bd53d9e2a887769eb308943284f5791423cfe45a85249e6b08ac46a4f1d87da10d278bc6270eed3c562a787768f631e0c3d84f0b8062410a11cc78d04713b962ef907c9d9f17647b3492b857e3e12490c03d1e7d246e01c8f148cb3196478549198f063b3a488c7671fc5243e3618f5692131b0c7ac490780a23cd2482c5d9210d23fe3c58fae91f71e1c77248f9808a408a478c5d920550a7e027829e91df00d47fa48e98d723daa473c78b1f65048e01c812291cb055478b48db81d63c721b7c78706dd17ae2eb85ea823300cc08c46098bb218220e3c035038d072601a81c8838b00d40e24403806e100a051c0310145027e018809e814300c405040a580620292094c045025104ae022812a824f011409340bb808602ea05ec043017902fe02180be83d7011c0f541ed808e07b20f4c04703d1072e01a81ca83df011c0f744238092108a212c0490849108602484208f5b1e0c3d6460b8bb2182a424c9211091234e49088d28fdb24ac3f643eb92560faa3f5c92b0fd5233e49588da916724ac459401191e20042420c8f1108120de47888368feb23c43fa48ab91e22392400c8f11001225e47888aa912b23c444b47d592121f52445c909111520fe484883e902b242440a480b9212202a441c9091129217e441885e909f220c42748b9919e22e246ac8fb11dd232e47d88f8836324440d848c19222243a42dc91110b522c648888b0911f244446a487790ee223a456c87711d1226e43b88c0913321dc456488990ee2262442c8cb11cd215646588549087232c4214839919620e23e9c91b0fa520ee48d8888903b246c40e47cf92321f3a417c91910751c7e483871e905b241438f47ed91fe1c7a228c89b08a10fae44283ea836320bc0d847eb905a06c2031c7ed00c51f963f580628fc71f9403147d78fc6018a008c7d700211f663ec80108fab1f5400847d38fa6004284cc9351ef923164968921118a15ba7e0c7831f810dae3c3836a86db1e1c1b643718f0e0dc22b7c7850add17b62eb85ec8bdf175c2f745f18bae17c2842c051210941de2f19076a0771e2c81d50378bc240da837c6a120dd3f6e3508fda9fef01447fb4ffb846e3fea7a7c2171e9d02ae07580aa9f5b177c7d64f5580763d527a8c0511ea13e5e11d8f969eef1b5c7bb4f8b8f123e2a84bc6c11f193d1e3c78f46898301442604f3d842a3cf2795c03b1e55046e01d811a9e37055478d4f19811a3c620fec04f03f910d602884348873014421c443380a210ca218c051086110de02884369d87014476147bb8f161eea0efc03d03bd0e0e3c783828aeb1e342ba47a18f121e82058c039016102b601c80ac837717940dd43f98bc60fe2090c03b0241047601d811c8193012c06446218bc21882783c03b1e0d02be01c80ae816700e4059411f8076047a84ac03b024517ee2ef85fa8bff177c2ff461f8bc2187a30ec5e10c39186e2f0861a8c33178430c41dd807a07720f2c03d03c9078601e81e083c700f40f1440d807e1032205c03f0815104601f8410881f00fc2074413807e104a1bdc78f06f50df63c7837c86ff1e3c1bf43818f1e0e02773c7811dcd17f62ef85fc8c03177c30047a58f121e923d1c7890f451e7e3c4879e8f3b1e243ce5075807a41d2828c6a320a13f963c68fe49f57013c7d547cf8f9e004204ac0950d09424e21a85e307ea1cea848c73b02224222847c67d048e091439d908d8a0e1424016508b9c2a3a6c2dd8e9ea11319f433d809b1f21404e8098346890b0fdc24280210a1d421e35d860aa10b0fcc219429985360a641a350838096013c15850818d2a070c12a507f85e60ee47de507d8bca19f40f0827e9c9736cc1458e4aa0f71b0c35d8b70a0f3056c0d5507788ae11741fc5071a0e22aba83ac069003e0782839c17d0ba541c62be8adea0df1b2c26e8706a0db1b2c2708706a0d73b2c4685069846624a61da86c310db1e0449447e18fc221b2833c7470d221e4e3c08792a0cb2174426c8fb1099418e71d8ddb060e39f27edc039007e139c25548519fb62142830cecd07bd3b961198ee4a0bf079c15c82909eb71b1c38149298f263d6c49448a391f6228a82ec3b3076226f282dc92720b31f7c1ee4fbb8f023eec3c9504f8386413a82bc2e90615415618588d791ae23ec42e505387520cb2828c039007a0b4c11b827ea09f1d3c2eb8695057a08ac1c985ed04aa413646a8911109540ce15e9032a09719e43835049874e0a0a784cf090e3d411e4958850a08b08046855025a04a018a821c063204a0292820c6cb09be1c0281fc241076e0ada81ec06d00e20b6a81dc6c90f7540e601c803d0e0619e413f50378d8e186a81aceff10f140ce1158290a063)) (q (ReplayFast.packedGroup 6 0xeb47a38a568adb165c3e18a690f7e29bc35a8a6b0eba0ec47be8931119615b434386ad0d4a28ec53282c90c661b822b6c5970f7e29bc535875d0f8629a435a83b11efa24b4774892f118224c446592150ada188c3bc835514ae48cc3d29239a4720e8490952338b2e1f0c53487bf14de1ad432d86e1059228ec1d087a48adb165c3df8a6f14d61d743e18a690d6a0ec47be892d1dd248cc33387a5070a15b41b752338b2e1efc5378a6b0eba1f0c53486b507623df44968ee9125e230442d92150f4a0e1491c822f14760e8452b835505d20c2c3bc81bd0c6648ca91cc3850762487c1b5868f05d228ec91bc3a114ad48d60de81c3246717ec53245978b2e29a434f879ca463190436387008b2f1e847fa8a5b0d1a0e143ce86ad0d4a28ec532922914b21e1c1178a6b14ca18cc2eb8a3b0d1a0b242cb86e111ea2124476922f891a0962914ca6b0c6648541ce922914ae23dc0e1888f0bd948b63b0875d14be164c537522ba28e3df22cbc6b514de1adc2cb522985921b8435886b5222629ba913c35505d224044868778a44b08840f2522388be104a910c7c31fe9165e2cb8a5ca43f1ad41d8917ea43b0ec41179178a06b40d41ee521b8f161db48d052198d6a1a3426986dea42f08bc1b552158e8629aa909c22f147547e635a875d0c6647e47be4fd389b63f4a855c931125e40b446085ed0ef206f48555201a40224c2908c2f11df20c9c0aa811c91a7234c47a516fa2de24ba907c633241b17b49048778a41718cc2f5520991a6243285ed0bd1225443e816910ea40f3b2c7be5205850a0a040e8823d0059480e31285eaa403232c37051ff9d961ea28fec74b071e1e4a8fdcf870f5143ae35490eaa1ef1e3c87b51f99f0e1b7a8fbc10323cd47d614781e8a3e70c1c0e241098216042439d51f188e61b5c8e151ef911220128f6c6d3055d47ae8f087d6895719ac33b84a4894712ac33884a29057037441584d4a3d30be41228380a3cf054c08e51e58c0e07aa8f1c6a90bf53cbe207840b0d4e3cba8f0c811024d477e01880d90fad47763398683094d476e18f811ea3b31d5c300485591122062167c7e510aa0b3a8e8d1d10ca1475e07984faa3ab03b427c51d380fe474603d855ea23b01ec88e51cf824e003c0f451cd82b206aa8e5c15b2382472603c81aaa38f19ac33b84a6a38b15542a68b2ca3871abc87e51c182b615928dfc87907bd46f63f787fb017546ee03f807709f11f4604487d0a37303fc08e51b781d241e28dac4430fcd46ce07984f900fe0b8a8d8c68b0e960e543c951af8ee21b4c0fd861aa35b19c4341827ca3571ab48d4c7550f491cbe24c849f0d090d361058035008a04ec3f44345869a1cbc1a2510b844e442a8d3c14301ee46962918128a34712ec064482d91c220b2086c10d0e754686177873a836f06dc0f0519f8bea078229bc5370ac5203e2fb86528fef017c02d8061038a20e440787f7233b0464004809ea337040408e519990721fda8cbc5f7081d465625c85450861464e04680aca32307248c7c1ed231b20bc418518b810a02f405087fda02a1ff2895c119225604a28c4c2f7005945768ae87fea30f03ec0b28129102a207a8c2c81b0fdd1eae7658eff0f55460e43d88791dd23b2c3d551818e6e1cac1a5517f8f0e45ec8bec8d510e624c43d5517b8e2a1c6c8bccf7d22ef3bac1b55175843a07828b9c21f03bd3e8601f8fa0a2e317dc2094c418b0a15fc620516f91821de245cc8b9122945b658f839717b545ae3b085510a493c2678488faa2d31fb44855029a05217aa8b3c77922cb1c641b54337866e0ccc81b516381f6049a8b0c15506360d828afc0890179457640a8126a2b71dc431051598d8608cc4365157889635928aac1af03d9454e34c91518e921e4a428c85107b9453e3a18751175545363b18fb91f2623c28a5c23305253c762298f1ca293428c8a3c8c1125d45160d781c4a28709ac0ef5141870e0e4c51f513f872e0e2c1ca8b14a27b00fc01c84a4a2773ab474783cf1ced44e627f89008a5710542955117847644c488b51378f1e0bcc77a513582ae4252899c23b06fd44c63948380a25f0bcc62b4f859f0a0aca896c0e9016544ae4048812a253038405951278d863df2892c2f30691448e10687e89f070efc1208f830e5e0e0a890c2f307760df288fc2e9070e0db288ec07505c5315e1db824107052e7e5cf8c5703862cd288dc75d0f594466847837aa22f1ab41cf879ea22b07ec1a751138eda0eec3dd5111873a1e7a887c1bd0bd94436368876f085e1862885c4650ca544260e1874f0bd9441e36187aea20b1d543cf48ff8eda1b5447f5103846e0a02880c237056543fe3ab873aa1fb08dc34250fb83860c2a87cc1db065943de178908f1e8d43d623d8684a0871d5c82150f3a11e0e02878c0a7050143be3ab85f8a1db153c29350eb83b617ea874c2f106f93cd63628f34a1cf154429350e58c46186a871c7e70ffd438603f90df80f6159a2b0c4ff0ac143763418280a1b703a42524fe98c4617ea0b9c17302e20de47f450d980ea13ea86bc2f10651435613b8684a16313fc85850d383b61aa430050d1871208bc1b750cf8dae1a12866c8c110e1432e11d837aa1930bc439d50c784763d1a862c08f1e25430e1f8840aa1831a641cb8792a17f19543d450bda05a17aa85dc4150a49) (ReplayFast.packedGroup 6 0x297c939923705e2250c4a3878f21e61cec2b8924894bb1c2c52f926714de2974535526d8d22499c5378a6b0e16297c93992370eba0bc41888a69242a1e3c49687db246a49b48558a670c4617843b786c724e948de3aa8a6d0afe48dc5305235a4e60e7491a8a6ca4e7295c535870b14be49dc536927314c6162c92452778ada298c939d26714de1d74385927714bd29763ae8a5ca4e3499c537870b14be49c452b8a6b24e61d742b68a6324ef15541aa922d12163b2c52ec7a90d8216ac52e5271a4e249ca93ac5430c3149ce53692670e16297c2bf8a610b161f1a938c31114d21a7c937c39d235149b63488627215520864008820a4cf1c2c2d68a5ea47f1a7c768c39d22091c2e1888a690e1629bc364859b0b4e298c530857b24ce29b2385d25114c6493c91f92150eca4944531870b0f5224bc460926d073a295c7688a6aa4db0c44534858514da49ae34f87a2919315bc4648933212d49767b787a8a47f1d9438587a9125e48fc928c56d0b224924536523f9182298c4a189470aee29840b78ec914c61d943d3921514d61f1c2a8839d247e1dea768c5511da11c2e1888a6924a249743858a6ea4bb1f042d387bd14c6497453052518e1629bc1e085af11d6297435e8a668e171b0452e85a50b32494453047098e1619ac38452698d42139c38049118bb22442933c7bd222549963649112a4731ce491c526384760eec7a352618fb646c23cad0c11f123e52188c31114c21e542b68a630622497e2bb8a60a4bb15ec536525b9f223bba92cd23d0dbd38267018e17079e3822188c3110b4e29ba70fc6b70bb218ac70f52398a1614340b78383048a091c01647958afe29b2188c31114c615b4536868b0d6a48543ca87a9125a1f6c91c8792a4a718cc3bb5239925a0e5491c8a568f2b1d7453543118f2a1d8c3b28a6714be493c188925314c11e563ca8a6a9f5f1ab43d24a3b8d561e923cac6b50f52161453689350fbe24bc4608931119616cc3d386db242a1f2c3ca8385073e0e7451d8a5705921a3c1aa83e50dc616ec3bd47959e222994319875d0ada298c90a8fae862314142f091370622167c53743118ada298c53585550eaa295c3a9876f242a1d741aa877b12163b2c3d6891f0f2a29a41c2839f0f2e1e6c188525782de0df292ac4cf08da12c2929c56d24a315dc5314f318bc23cc2927c58514d93bbe3c78eeea4970d443b186bb242a492c32e86870d221a645328a3b14d60d5452b82ef0eae076c2fd83270c460e141cd8a5907621eac48587770b0a153c9148a6314be162c530524ba42a492c3c9891d249b3b2c7f3524b8ec61aec1c583c9072a29647be8a57125a48e691c92498afe2982923c76d0d920f1c473520d8d2a0d540e1920ca48b18943598f94a4731f6c91a9215218228ec91b8a5f0eca0bc47e2894712863b240b88f91246e297c49788c1126223843c785850b12298c52d84771f021ac491c921103b60744532802d0a16163452e873b0ee229ac53385d90c4e244291cd2150eae29ac532854f0eee18cc3138a690d8e299a91bc5850b16298a91ad2150736430451d52298afe15dc914522da42a1dea914ca630ada29b23cac3b114b2165e0b7855c8adb48542b687530eaa299452b8a6b0b2e48a43df87c30f2a29bc534875d0d6a0d5431986890ef2244c81688cb0bd617b437086df1f2a0fec20081bd0572131c51d8a5b235a1282914c59724521e8c356869f14d228ec16e82c91cb948a62b685970eaa295c3d186ad072628ea2cbc56d14d61e5c916879b070a1d4c532875514ae1c841aa859714b20e7c51d8695245229a4188ca651476070c34a9215246a244c486902d10b217c428e8310a46b48543bc90a30c46299c81b86c703e61c0c38080f305b5165e91682e90b2e21c4497859b14de0ec4919cf7d0cc60daa2cbc2e90f0e0d5491685d7242a144e42d88c112060c34289877a8adb1e2490a8a6b0b2e1efc3e18a6f14d21d7435a856d14c248cc3d28385246e29641ce839f14ae28ec1aa9239246a188c921cf9524831de491ec8c111ed48e635a875d247224bc3d4523986aa485442d88c106161de43bd82e70c6618ac5328a670bbe1dc439d85050a9e297a91bc3850d6a1d7490a83b11efa24c4497892d109a216c77492370c4618cc53285fb037a415c52b83a1247228ec333865b24770b2412a505786aa415a91bc92f118224c446592151f2a1de451d8355246d48ce35a86870d5a1a949198a3b14ca2964164822f071218cc1d887ab11e61b822b6c5970f8629a43df8a6f14d61e244a189470ad215b452c92332476188c319862b14ca299c2ef85f924820eb417987710e760fc491e91190aba043c287523da476188c53585970f7e29bc3e18a690ada2964919863314ca177c92082f30f1218ac53387710e760eb491e8a3b05921a3c2fd81bd0d6a1d741c29243125a1ea2921c4fd05e63e8c42482550452199c1c1815f0add49062cb87c314d248f451d82c914d61efc537856d14b248cc35a875d1efa24d43ef87a5070a0e741ee923f86aa295a91eca6b0b2e1f0c53487bf14de15b452c9233247948ee53585970f7e29bc3e18a690ada296491986b524763e5451d923d873e1e927cac68f1f2948ee3ae91faa4671ad43ae92150ce61a1c35686a50f3228ec53282c90c661b8447b88f3111e3b2c2f68f7d0386))) (q (q (ReplayFast.packedGroup 6 0xe8494c92bf19de1cac39b807b04364aa45c386ad074217544bd929917364afc67792d319ae086c66c81af008e089466d8cdd041600d42f085df0c924bbc1248ca3253605048f9883110660f3c962882f0df21ef40f48ce917460b048a6843f0fc52e6e94c8b8712f617541d086ad1736337495b928d20f206ac69581530a3232a25cdc5df0bc24bbc313835517354bbe1aa8b9ca5332e1c4bd85d507421ab494c92eb254233ba976c45b259d4bae2ef85e1044e193c03e8360a5d3177c2f2929c970f17544bd92a1170d437e572862715c52e1e5c390df12f617541d086ad25d24bac696835514f54bae111916106c232d403e815d1ad24b3c28d8d58a5d319f42ef85e504fe4a749534b87a1be25ec2ea839f074209bc9508d1907a635bc6a68b870f7a0f1457382c314c54a86974862725414ba62f08ae4a5cf3bfc42b50df8bc2177c32487250d5a1e743de85d50c4625ec1cf83a1170f177c2f08ae515c629ec5768a910ebe1d041d8835522de3ee2532c021015925ee2ef85e114ca25ec2308b8721be193a971c4bb08654ab61aa92aca5c33d348c04d27827204a25c3c3a10bbe1794532897b08c217542b3807b03c2057489a85e3081e349c39286ad0f3a4b845c38d250a3a32a2970ccb50a3a35625c3c5e30bbe103c33d8b87095209bc97092e325cb0f6c68952e38a3a329e1ed8ca6a5c33394772c51d19452e1e772867d09f61bfc13f80ad011a1cd433d857506aa2e1c96dc57d14f125ee6938a650baa0e844bd807d00fe118c22d8361212a4b84972877525c532ce010811e92f729942ea85df0bc2178c20785551aae25ec32486f9258a193a4bdc5550742177c2f28d6925b64b9c0f0897b0dfe35b24bdcd691a0217a433e85df0d5a09fc2bb851d12f62b5c65992911fc94b9e1d0807b212a3ce2972c5b719dd4b8e2db8cdc9a4f1ab41d08a651dca17542ef85e320f206ac03e8153081e15549704a678e561cd42f085e30a9212e42194a658baa0e842ef85e10d5a299494c92b7251a41e40d5807d00f6054c32785df0bc6103c5338d2725c3355c79cc51d1965349e3ba85b51a4d299e6b285b51ad129962ea86ad2582299453385e10bbe192496d8d6e94cf19d42ef85e10e021c1c16b84650c9d299696085d5073e0e841c286750bbe17843568f39259a4b5c96d87bd0e0a0b4c15c8a6515fe29fc54a8a6707621b0c1aa823323060f7296dd2db25bd2996313875f14fa2bdc5498a650d760ec47be8eeb11f54b7e2ef85e125bb2be43138af0a5b7177c2f08aef8c5618cc57752d78b723592966c5df0bc21194327807b044e086c2b2853523013ce62ef85e1049233a496b92cd1e72339c02492db0c921bec969864f19b6335c03d81ff044e086c06f80350aca337466c8535035e32e409d87e506aa20e40e252dba5ae177c2f18cef25b633742078ce90cf61284672848f06aa2e1a96dc72b0cea1cdc0ae83610aca08641118535069e1c1496cc7b90f952e1e2ef85e1170e189c5c252d799d219ec2ef85e500fa01fc232845d06c2078467784a119ca337466b85e9091e0d545c252c1a5aa4b0467652d58b7216dc6b152d38bbe179411081e0a5a3356c28d8d6ca59f177c2f1840e9dcb01b403b80ed01e63b92966c5e10bc614c421a52cb85160b3a964c949129a0202963c943128e0202962c07700f60b5c11381ab1a394b0e22d840ca5630b5c1138702a23f086c1a345d5873e0e8439286ad0f3a4ac43de867b0e6a17542ef85e116122a0c54c8af315f61e0c1d882e90e9e1d8c7dc892f125a240c774911f02be15d42b58adca01f1cac39b900ea58316d4674529180764a4295fd2b7251a4af60d5807b029a4aee39587370bc217941a4834b078607f2958c7250d5a1e7457483a10bbe17949589299256e4a340d5807b02a6078454185e10bbe192495a92b99a0632d41838d2ca56f01b403781aaa5631f2c95892b58bbe1784959caf31602189457d52b18bc2177c3248cef0b6e16e46b48d650b5e16b42308f0509f14abe0aa9094a55b177c2f08a8114fe189453e52ab88b603b424e84fa86db24b4774836ca553047c07f834aa54f34b41ed8d18a54b177c2f1845d081d4a8e572862515cd4a6694c815900da06aa950c5df15c54a7e07684f282d305b40b48f90a53b087c0f0529b99ba335c1838ca29a631c94356879c9a3b33c469883db1a394a6694691cca52f0b4c38152958e4a1e72949c3c70f754a46080928f811a3e42946c07701de03a4772528b80ee06aa944c3850f494a1e23186fd250b03cc27c52838ea61e92940c6b50eba3df2875c75721d5151e02285471b3949fe183927d823e365a93dc6a90bf149e61f6840ea4ef054429c84570ac5151e2a381831b3d151e0238da306820ce46d983d11b5915062a085470e7549d64128809023149ce0d981dca4e303ac789516b8a0645aa936c2f30ee20d22933c2f9048a0dea925c601044217e2924c6a7080e180291bc6af0505482e3a0920aa46b03ac07984a4a1b703c486d522d81d2129a37bc6f70de21a128ffc0ef20f144460af90f38a0615ba52ed1ff12151c2e10f81e486230c44534870b14be49c4939923714ba29b434f911094bb1c2c52f926714de29ac52e892f118243cc3b78a670eba15fc530858b14c61554925922ca1e729749368a650bbe24b43ed92350e16) (ReplayFast.packedGroup 6 0x4fae35187049db703ac9df40039db61352000c001000605929f4c0f103554f9e80a93a4a7cb14c42b253e387de102a9f0d3ad15aa161456f53df81e241e29eec49d27014d76076935c9e1f089478740978132025c34253db8dfa3d629ccc0ed27314f6625e93d781ce13ca9eac6cb08e61a84342500b829a402a864c78f21914f4e16490c11f121b8a9e8c2c30dc1457622a84329e5f3cbc20542b5a2be03ec8ae42ad856a19e415642938d720a4a941c6a525054f3e7a38755279b19cc3d253cb926a1eba797d1dd1e5d4f263c6849f011a3f9404753b5a76a12829e3d02d0be1480e3449202a78b054c08e919b020a15d29e1c72906914f0607493bf811a3c4a9d6c57727594ef63b3854f1c3d4eee34591fca7731cfc92e409b814e08f404d53b78b122a929dac6af1e26128a9d9c6c70c314ec60be8574a75f3b2c84b53ad8afe2baa9d5c7e9275322fc2ad53a78d3a17ea9aec49d015d043e218935d08690436087810ca74b02149d2528b80f64a2a9d2c0cd01414e8e01b84450fd14e86256915ea73f115c040539d81124d528f5c03101ba04e48f5539b8926462a7aacf5501414e6624e80aca3d701148f551e1a3c20462142c817024d09ee13d867305094e5e2908128a72b170438353938ee2193a9c8d15d2649183e30781fd0d9a19429c7c5f70c9d4e360108f12a4eb49d40d3536b82ba4daa9c5c45f081d4e2622c8434a4f7077493d81e0a70f05749c2c4650ac547868f08806a70703a478950ff85de43fa9c0c3ed08a6102a9bfc49d09e54df622e855ea6f7036424880a0a6f3021c05053778272405c0945375844e02029b9c085019a02f29b8c69d0e054dbe22b8430a6db022c07080ac9e430884790536b844e0d8248dc08d12354cde0809336a36b01248da43218026006c040410382060472189c32106261cea8ced01523394da624a80a0a6cf01d403c8566a6cb0fbc20653638c9608dc88e5361844e193a191c11f062a0c8c39d535f87da3c74218935d8da2186a9adc31b2135024618d8f2a811f023c0488684a6b311840a885350abd465e22f9196a6af0a3c05d5273842a49ca9aac4af01794d4e14580baa6a301dc03f80af004a102a9a7c3e90c0e108a051c0850922028a9a6c0e11e2512fe01c80e9010112de25b84bf0d094d2e1c383af11f54d263b084ff0e861dec48588b30a514d1e39f8792a0e30ec411787aa97ef0e848d54bf1a0e22fdc2c28bf0a0e315fc5fb42a9a0e215fc2c48aa2853b0a74154868484bb03e4183811884a7094c32e825c901f117c40753458bea3d329a1c1af008e1f8c3f288331086071415e81e8a683011c22186070fca4cfe42181eca67b01e403b840f0056078299dc035027a01142279122a67304e407d9017024d4cde0ab811ca66b130c2184f0580f23c12999c201035e0722998c227043e17ea997c4f909e64cb635084a8a657114c26190b69e1f03cc7875329854207f401180c8a64f00dc22387e8a64b022405d532386464aba990c7550ea6078298fc5231981029606a80a4a5df201c40d8164a547024c7c8528fa5462b8a691caed15c62b94951914c99eb4bbc9474ca5994a33d46918309195132760678c9ca63b3b2c3d6531b8dba33a298cd1b919714c5e09b80f7024d4c563958737069e407c0989088a5ff1cac39b818502fe0d3a608c5e125fe10046088c0b8c4a302a97fc6330c4e10046045045a5fe35642228d6499e733cc8228d02a6270c248a253118df61922987c03d00720a0a986c0d52617021c04f4d0da616348c1ec8d0ca6170f5c1ed8d10a2eb177c2f29174a613055c2b35307823a0ca28e4c07d23914c1619483492373052c8dc4cad81de054c0d54ca5a60a32b41818ca4a60b0c141838cf8a6071fa4433835a99c3337467083d519b5175635687250baa1e92679c20d040e33ca980c037006a33ea97fc44d08923552804c1af20114bf60aa919aa5f7177c2f18410a5f34a8457452f78fce1f8c3f9919d9012467297acaa90c4e2a9a979c02102394bc60198037195d4bbe00d806501594b7e94c8cd4a5970c7c9744d31811603224bdc6dd259517562ea897b0b8234c2962c7e91052069a4bdc7250d5a25ec3ce52bf8dfa429295cc07700ea0d828a4c28b193d25ee4bd85d5074217842f19149256a165421a52b580fa01fc1b05149874225ec2ea87c30f7e165497592a906a2177c2f092b52572148c5678acb15922b4c3af91491fcd4ae694c8d5ea56b4bac94c8cc11e0e4ab628c8cb4a3f31a248fc52998bbe178494c52a98bbe178494c8d68a53717443ce497b8e4a1ab43ce897b0b9217525c3c153212925ee2ea8b8712f6177c2f086491a5a4a6695a8aef25bd4a363e1879c92f717544bd8b878f8634c24bdc97b07422e1a8dec0cd0fd12e6e0808120970f4ab495a497b92f635bc4bd8cef028a17542d983a10d5a1f0c3df8b87173646f413792a6a37b19f4124827f191a035401d928d19aa046c0808067223a3e4414380830126027c8de8c9ea51b0354043809f1eab1fc40d34b9b8bbe17947a681e100f63d548c04b8799de177c2f28b872572078410e92a6970f177c2f08a8114fe29f454383db07a21acc7dc8689240125ee2ea85df0bc234c43e186488bab0e842ef85e10d5a2e1c94c8b9b257e33bc2ea864f08ca117c676851719c917565c38b9b0d5a)) (q (ReplayFast.packedGroup 6 0x2cbc2a78b63982a0f3c1e88e04965f30f461b8b91165e2d8c319904e98d318ac6344099813202342534c5180f23fb260ace5707a6382a0e7d471039e4a0a321c4592495073e3df86a50ea60eb43c7839d073e16447d6824105e63e3c097816b01861d6c3b981cf1eee3142308cb0915fe453c60a8ad2839f1a943a992710c2251a49399407039e518a308c6a50ea63d8415193fd005606ec925840b039e520a0fbc0f305c9030e2ef86d30d0a420c32182e500da019406182b70c2207dc7cd46438c8608742fd43f787ee143a841c5df0da61a1484182af24e618440fb86010e7600fc7cc4c4d9f2a313459384cb16513eb61cf839d0f7e1a943a983ad181f303c097875b0ee61dc42cc8c51a29e2bfc5698b05182a2c22097cf8f02d6059c179839f073a1a943a985df0f1e407c777812f0056143c7de81f9223d303e2ef8683048a0ddc123945d28ee52143ad87730ee216646074c4d9f2a1b94589c2c316253056359862b0a9e4ef43bb945f1651303e7d6945d007e51dc8a785c90b8a51f42038b09181e04941a2819f25720322607cc0f189a30542be8c50989b18ac569854f09fe149c45c8776981f31342be8c0ea8fb51f4253934d1e26067c03281310059521601f824705e61e3c80f8eef211e0fc4861850f1ea64ae478985c523b9520e17280f3238d184693986110bf53d863a986a528ee3d64a038f60a90307c493986510bf551fe0fa82aca8fb102c925d24b0ca217e2097c6a50ea6517401f94770bbe1cec0868f9907e21a14287812f068e49cc3078f60825f1d4c3529477266207741b08f61025e183c1a7547b8ac605440ae8344a8ef517403f845f28ed51e680f802c9f5b3eb40fe547783ba17eaa3ac75f0d6618ac30588cf0ef151ce3478258a8cf128c253803f1f39447e179901f0bbe3bbc88f8507007a49cc0168347069e073ca3354718b361f12a37c7850a022402a36c5fb1dba1802a35c6a904d251a62fd860108be3d6288fc5fb0c02117c76e90a1223d519e0968360a8cb48f43bb5463856e518607282e4a77b1d0c9de545fa47a3e52776c1d51dd95176300924b03b9516e1788c5702d6059c7c883bd20fe3dc43b981f5063a42348645459811a02c2a2bcf9528ab3e9c47954538c661a24816884d1196482c12c84910dcd443e31987410d12480494082b91262443c13e530785e24c1aa28c75524ce0bc4863837d260f4c1c0808ef922e60ca2983c2f12422077c03d821f260d513e11384590ca551363518706a0bf1b1c382905f206d512e71e82511b0d51260fd8771235e0d1ca23c62306a21de2a22c6230dc1510e1208f46a8830b0c900543f8c664ee2a1ec23f03ea06ea7fbd1af1d8a11647fb84c10ae950ee34887470bd94ee635c93b8a87307e40dd44e988ee3e02271c4e909c550de3448633205a232c905848f0dbd50d6900875d07aa50ce3199431a2de4a02a17c69f11ce1c843cf52018d6a1a249408633240150b61c381c3242e4b9c82b5429870e1a24a1487e1242d50ae1c982bd04564202a14c1c3045e48ea7f7c6d3235e07ec3118feea84f1b3411b82d30d460abc7a6827ca82724743319412a84b08ec76f5423846e1a8c34254219d8a46bca0fc4590861220636182c311021eba920d2410dc13fae356823b1fd550568a39280a0430e6411582bf1dce420442789269edf3dbc7be44ed89da408290bc2e9071a485a88cc78f223105ce3c781728f6317643d84ed78f063b5a9f2c5bf27c94d061039340864705541914e1f8ece387a906c74f2419423e3c7908ea127014484953ef870e50529e9c44f27dd4f4634593d2a7731a2c9e85071871241c29bbc0fb26ed4e6e3ae93b8a3d703ec8f5535381a64e6a9a4c08926a547462a79348a2f711948e8465f8cbe45ea495c6b91255248610a8920a0170134805425d828209729cec0d327394d560699354a69f11249a750ff8bbe43fa307c21b0c1d4d7e229935ea34b04f48d240a381a6028a989c201262533d601c8cf4a653039499452b18d464ac28c5c0cd2315479610391e4a3e7082c8f9453788ca14da851c75f21450fae2ed83ea836317740d847eb8bba1faa9c7c221271d4fd622c93f4a7e308849f853db88c64f6a9e7c39d279d467e110919e813711e404d53598b7e4d62407c221101d45161009144a4171a2490551db82aa476a488c6bd122148c634e9230a32b11548ca5117873e445a8a1c21d228524163b1890491f304dc47c48f18ec623c214fc217053d239e36488e68247054c09148e58076239246dc22311b529661888a58a69b022c9a6541d82a6466a2a3c0430a8d49e622992789a63038469850d38eae434a85bc453216d3d462298f509e7b00f479e541b8dae031c15b4ed78bb23b5c7dc5419870e0b0ca0a50578e8a415aa0bd1c3093609faa0ac3af206a4d2a881c2d32205504e77f836aa823191c856510587424412a07c39f1f3d50363b687baa817195432e9178a81311942b34fdd9d8a07ec7ee4fff84463ffaa03c21d03b94c8e0aa9322a80b112c06f87d6a80703b405948e39076238a9c7c45f271d4c8e9918102a80301fc03c82e2a7ff011409e87e6a1df077487781dea7fb01fc03c82db0d9a0b929fdc2070bd24fe60d781c6a7ef090c1558094a7eb184c21953f38dae13128b8c45f22e14fc62fb81e0a7df084c9f6c1490fcd) (q (ReplayFast.packedGroup 6 0x1d0c42f830d0a3214749e6877e90bf1d0c42f480f8592166c52a859b2912026436d87c50f121ab42ea880f11d308dc63f884f15621a34a3e874329362a1c5a08ac305d21adc26586df11ee236642d88c1061a14643bf485f90ba217c81689172416145c3bf484f8dae11f4342480f8db61f14161856c8a83100490544e3870e415a087c08d02e902662cd86db0f8a1d547718a3b0d565224a4987890186043ca4880990a8107c60fd8346813308bc34783850db60264a4d81f1037a095442788fd1f2a1acc35b8aff158646bc4078fd283e30bbc36d91d90bf60cac20491b9292e19440f884bf87860d1204cc9a1133a177c17786db0b660d441ae835f0632523c271924923b217ec20486231dba1dc43698ec521fe026446c86b7158610bc7978ad30a1e4e1c25f854f0212236c6f748d98e863e5447b88c10a862c4a2a0d4890b36524c771810f292208bc36d87c50eaa28ec1c286ab0f0e2eac34782ef0e862bdc2eb88d9037a150419591b9292e2bfc359875f1afa515c28b8467290d150657b86db06a2513c9228afe821f166c36d87c50eaa3b8c51d83850d56121ca44949305fa1e24a4e8b690bce043c117868f14de0ebc35c892b1f2a23d44798849208e096412a8293274a4664999410f8bbe08bc347838505de188c31585fb0bf242b40de8319080e0954423904714de2bfc1d788e90ee2079c1a5861f0a82043a5b4d49d0db6166ca4494930f8a1d547718a3b070a1aac57b949f245216445b4549f8c66175c117868f0f0e1d0c1d786b91afa515c7ca851708ce23d4a438ee922c952762cd94909dc7166c771549b8c4618aca4cd1af15fd525e3b881fb0695490e3af924291b318cc46c544fa35e513c7625245a48a48f48514bab8c4646bc5d554938b36524a04cc09929192cfe1fd8b3b24f2482c762902d167e244c85154958c4618ac8d78b3ea9270b24a48c6db0f8a2fdc52a548f8b160c6492491d90bf61024850858d28413c563b08f149bef03749bb4def9bde38146fb8e7101ba4ce2a46c10d02e9522e03d865291b31a3c2f688d9111e213c47b82550cc61b82a44c59b01862a72a43c6330eee244c81688cb24161b9c1fd84c7094138c634781c30c6638c42f6871920a9521626586dea9071adc31986890802132c90588d391a61b7a81ac389206a485aa3ec387150d439635c8853119623a48728f94a8d3214c46582910dc243960f390e4a8c7079ca2fc351068d51462ec875f28dd505e36787690c35144e3a185129baf146c3bf4dd59bae3752907c6710d060a0a1f7c23707de1abc11b85df21a6076ca0b43ef8bbe1aa486983ef241d501e01e803904f54f36904920a8917122c371514fa3b2453c2fd526d8712294a876c76121d9483e86990eb229f117c205511f88e6129a87cc75721f13c9e3508f26a22b0e14624437d87720df2885c07b00ea0b6a863c3b91f35420e07580ae8187030c3e087c31615413e34d88d49f9b088c16d40c38b36030a6ebc5190a3a3a126eacdd50a2e375a7d6c23b05e20e6c1c04f9b8736431a776c18f069139a6236856e9ccf1adc7e64e518c561b82626c757189930de2368c3698fb31f4635cc6b0c4e31d263cc63318f130de115868f0d7230da061c0c3281e2c2a718c689241d373e04780ac9afb1a24319920b16eb234c37040c381862c2a1f7c3ef0d09184607580b2839f3b1c7c741cd8cd619dc25040c38186073c71881cd18920b720e6ce511c6218443aa9307147600ac0118027082202c490881cd14aa2c141648af716122ac431984011cd235f4329849308c6399a308cb9b14aa2dd46e78c490c21373e6e785190b82396a728ce311dda0bc43aa93cd070138c61ce8e510c963f7c7cd837514aa2bdc5438b4103863f8c7184f9ba25e0b72728ceed06ea29545828b9b0592374428c8af716122d0473086331ca2442c7314f618d721b82776ca55160a0b241dc8f8f048a2a1c0f18e2d03862bda771c59118ff2ac42be8ae08187030c9418b0a989b1a9c2fc8eed0bf507560ea802c98930edc7714c0f877a510a5bac393150d030e061839d0f892d06543835516112c4e5848ad311731d843adc54f0ef518465ba8b131681030e1d5878f0ea61a943ad8241077a0bcc89780c30c211d6e35287530772164460746118c222c220e7c1cf0f7e51c20e7c75b075a50943ad81cf28e20eb477188b8975718cc6344b4380a210b401648b9875a3b7c179837d28a222e43088c7f18e22d0c63d8ba9175530f61798f7120fe2cbe10c81fc8c2316642ca8aff160a1d7c30848b9875a1dc433c914f0b2a063c1a4834f06a24ad410c86530c3210545848b2f09fe1d842a7877b117214923adc59b0eb530de31594568eb71d6c5854c15a3720caa5d4c6890c4a491446991088eb7073c2c887bf16121efc1ce839f0f321e5c3ad4b9183f647b25bac2c9057a2dd23adc2f3229e0eb42e485c10b8a16642ca875b06a24ae45c88377031e059c9df8ba9180e2bfc3af8c14980f1dc488a4ba9a29e2cbc3b0854f0ef6244c42688cb180e2ea45a08c6d28562dd2603cb2f0ec21e3c30885e10ee23bbc1fb8685094e1ac46268633189215f46034b91a25e3e3c597824709fe1d842a780c90ef6067c48581251166149a3adc2f3075a2e44897818f069249b43ad8c158c222ea45a08c6d18ee189c9064b9185ba) (ReplayFast.packedGroup 6 0x17e4a7080990f9a1d0c43f8409a9820d8c1d194d50d5629ec524835528321a3c16490351c62298c5a083ad15c606f43b687531dba31fc30085fb0b5e16b4727840928423d62a60c5d50f1629ec1aa941914c61b548f890fd156e11d42d68ac728424ef4572487f8bf2538404c87cd0e8621fc2a79262a97b0b241618b0ea4c725cc4bb8a7b15222b1c3b582f3077637bc5248e3115c61d4c88c908f025d37be1cf942490ff1f34305c6ab0f161d0c4b9897714f62a441aa94e514920b24718839316362b8c57285df0ea61da417983bb10fe530c16e8e5b1cae4ae495a9331010216bc097814f02b213e41bb8dee8bf30264a70860b0aee17e456d4bab86a23d122fcc5770f9a498c2aa87550d56121c3a1876d05de2fdc5238b1b15b217e453083c503f63b147ee8c07068e1054a678ac48bf32c6c56c86cf071208bc164876d12d225b41d78bab21ca0dac48987190eee188c31994cd15ae16bc2d690b70bf14c163dc819ea4c715dc2aa87430f9a1d543c58a8f073a0bc4a6892630622291c16e82c316362b642f083bb224205f4a618e5b1c0a0f347305243883e2be28f0c0f7026e478243ec39d2979182e04c94d315ce21f41a887cd0eaa1db41779243078a4c147a28347070a0e848dc81e703f629241958ae50d1e08bc0de86b30c561d7c305923b10922372921c2ef06a2298c1d782c324860b741e394e7158e0b84a60524385de1db41a887cd0eaa0e84a74487d90fa1f328e8c32726460cb243ec2ef17ee1db43a18a4910fa298c1e2887f15ca1acc315924290ff301c7628fdd024a10548e88ac690fb292416494d510fa18ac43f8ae4a91b025ca4654d38132534aa74c3c72609539e1e38f70a9a71f34a698a90a9cb0bcc1dd94e3873e432aa70c09929bf535ca6ec57729b7160c55154d9a6ce41e2a6bcad50afa2a92a6ac3891491534e1e093cea9034774159487f8d9e21fa63fd33118fe019c1b054778bbe0b84a6185350a620bd41a28ec528ee520263fd14f26624ad463f83610bf6053c93981dd05ea0d3a43fc2c9075e0f74872887e9c630d54718548ba8121194a4554d1877e421aa67c12506a24742a66c6cf0c3143f635685d521f93d861618f60a9970f1c1a354c988ba104a58dc6b30c561d7c58d54c78ea61a9430054bf858652faa62c3552831530e29682e0a983153c73054bf8d721b8a8a7c03f007a1802718c3931c6107560ea914ea97b0efca2154bb8586399c2d78bc0a14f4ad485340998b220262876c4ff21d952e60d9827ea96f1a84a5ac477094d52ce3118b68a96308eca2e45eb8eee145c2f541338266142408854af87863feaa38c641235d40463b9901081330264a3887c128d552b615c8280a9571cac17983b91f1e05ac80f81671f2152a63b9908ea94f4d3426254a5829e3f7a058c08f0161155e2ab85592589528e06d94a184224b12a4ecf8f2937157411d83aaa8e302643c89470a92f0f0c7f754958cca1c6c1b554938f9e1fbaa48c2b904fd523e1c1837f05e20eaaa44c44d2589521e050844d114d496e393857482e305c42b8925aa8d715fc5705465848251760b78f8ea8af188c1fd85f8914b057c7c747d181a613543e888a4a8a3011c0218294a89f131c9e8543d8d8a2352420c841105150460de82548a231ddc288920aa79b188c8d7535f82be434293ac04f00a21882924c1e91082205a728c6b31ca149161aa88b8a45f15fc56d48a7914e13528ccc1b303f945a6359862b0ebe182a8b3d02d0a81411e1dd8f9aa03716245444fd3a036069a7aac08701aa3d52797c6a70bf13c8e07c813f24e93c56454888b08053b8e315875f0ef1375e35385fc984718ac9dc4bab8d720ebc117868f10e63bfc4268853119621e412a947322961b8c37083dd07c2082c06693a5089a051481240998b3602645844b7590861f6259fc2f528792cee121823f005923a63a6868d16ea3daa04cc59b013223a43e18b0496530f0c603436f875e08cc1b74b138eae504243ec233075e0f7443e887b11823ba48b348e98b362c2a46cc6950bd5228634d884d245e235242fc69b070e1d0c0e1840120ae235c2f8480fa2d222e2186c5050e75030e35e8fa68133522440780c30b361b6c3e2809911d22c4c543835505d251f4a4d86ab11420e8c941830d10be236459448a1a912166c36d87c5013223a45898a8729361e242ea91f10b222cec3a9928328fa2b8436d88a104d251ac924859528412cee1aa82e928fa217c57b4b2991ee3e5435b859918450c365d58743167e2cec7e9868916521adc3708d7d11ee216c4608dd706193b76015840728b931fe7f0933106c242845c8814f048608fc8c48c0696d31d0c78a4b41845e0e1c12a906520ad2c6ea328f948c3f49cc3b8935f0c3d23a604c94890b361b6c3e2874301862c6c1aa838711d20e8c9418a551c622bda474c59b0db61f143c4948901322c4c35685d511d12c6e04c859b150d2c4e04c94890b361b6c3e28a8706aa50642b6480f813252242cd86db0f8a030c16482c3101e51f42b68b13163652541d1835505d24a0c42f8b3a96270b0c2b6947d05721e242ea91f1150e164457088a185d20d543a1949b1586236435b846d11422c4c48687790ebe2bfc76281fb1e46105405a84b496270ba411b891715fe0f0c5c848b98e8622e246cc74311b1245e3a1945090bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3b125cfc2e9070e1e1c1aa87610a9e13fc3a188b9121a216448090570bae17646b58d3f037a316c62f87cb0f2e19042fd4b6da63a242a5acc7871dd24912407c7c705c21d0c61a8ba317ba13fc2a7876106aa1e1c1748d6b101d199633283b9279e31945cf83b30cca0ee47cd875d08121d0ca0c945d02de09042ae8b6d161e0e1434c85a516b249725cfc66507723e6c63282ef01820b842048743173e05bc2ae839d0f8e3ab42a7920b17ad2e7e33283b9279e5062332cc6526462a4498384090cca4c1c9318c6517ee2e7c4b8d4d50422153c27f875d0f061d0c4b88a63149208cc3618919057a3df43d5918306b20f84498892f125a242c42988b512063ba45b48ff105220bac1b780cf26824ce42944b9fa60e42ec5fb84770d561e2463286cd12e625dc59d815f173e21d449a911aa1774c1c931854f09fe31943ae80c1081242ec2a784ff0eba298c3618f7d125e22d4460852511722da41ac8bf70d863df449a87df125a3ba44988853046625c4a6a8a4906d60af44878ff105d60f840679340a1771b343d6892f0b6222d423980c709ba42ec262530798ca4c1c991c3b115214c1e54880c105c23194931854f08121f1c75683c30a9e1d0c5758a63071608cc8ac86c31d3e1a443d583a915c6242c944d4b321d52cee7f28b3b0ae9498e0608ac6a4171d74491891d11823b2c7dc8f7d185e1b0c902cb5f215b0f0ca24508f8ee240da777c4dd294e3b72618c21503f92e3e5c78367178d2cae6188c3316561ad461b4bd7986643045954b598d862d625eac5df0ea63bba5cfd26315212d9635a868b1edd2cce319920b1627145c3bb40c18b42030238fc3c31e8904be3c686cd1e5103063b984090e86506435580c105e61c7c36d87cb1da22bb43ae813520fe0ee47b881e71bde0d44a3a8a7b16260ee46f786db05e631241208c07025e2ccc7188c548e3f030417994190ee61024632875d0e3e41fc1dc8f7104320d441b0806f16ca2e7c68d8ae6973f0ecc9148ad496cb0ee46f79273162631241208d1b025e1f2c5cf8e3c96272b545898a7a92eb25d41884b13a45225d652489178726246238fc0c128321aac3aa839d05e61dcc83f83b91eca15740278f9b24ce423c8a79306818350640608c6515220d9c53d84090db619963e594d08cbf1d543ce45138e520b9c3d2838506d50306060850798ca2a4453d836787621d743c1835505d20e1c108851305ab21c416a433784221c7c481887505ab24bc91942118cca197a060c40901822d9454880c1026a3194283941918ca1d743aa86ab15ce298c56a86c31efa24c4497892d126a214c4608ee90fbe0844944836e842308cc4b889750e86057c16a83510ef21dec3118211066e0d9c48b8ae484230f741ef82110582155a16ac97712e61d5417787890ee60d2c0f38291052e0af405a8a4901360e842ea832705aa1cea283c75d28321d5417787890ee6407c7de8f7103ce08647d593230e76141c28487550d5625cc53182330d863df4498885305220ae415e8a490742481419680a705ab074484640c185de50643c48773081204d41e18c071e8a0d3c1a881e705aa2c4c5ee8bd913de2f5c0608bd50c4e428c4678904962710241d88aec81831b340fa835f0ee60bbc80f8b13018243fa16ac2ef0ee650641e18135069e07d47a2835f203e301c3aa878918ca079c1a88ae712e62b943668fb9126224bc47088c1120a428c31192f915c642b439d80c19e5a423416a80c0a4c743445244b6596ca2f741d98b4a98cb10245764b6d98ca0ecc5b64d1b809e1e3c35086cd225e09040fa816729563f1a5acc6c116b131861c58387174131163668fc898873a7c74a851b1bb530de34c83971edd2f2ea2d8c0e96df1b34a114b6b88ba159a5b2c3b1075e2dba061c5d908da030a59ac38b07122cda58fcbc717824ef45eb460b8b4650822fcc54f1d3d10262d39477163e10245738ad5275a1d0c931854f0c1510263d394770bf223fca3b8b1f29d2534ca3b8b1f15ce1d0c2044b1fa9d21e9ca3b85f9166a2d945b588ff275a1aac768875516961e7c16183a1163e0b7468d88ff16961e141e385af11d62f0461b8bd696cb31145b28bca96d731845ec8b658d563b4259ac7a728ee17e447f94e916ca2cd49d69229215e2fdc52486ab05862b8ca6a949e966b23fc6308b6b0d561d541d7879f07422cd416e82bd29cd2d963d394770bf223fca748c43188a2fdc5b282dd297a0ebca7354e98afe2b52a73c3c71cc9534e5d08c61298a2db2a68c7551fe9533e272840ea8ef51dca6054c3878e5032a60c76d078e40eaa3bc5a728ed52561bb8684a8ef1ef4a0cd3ad15a94916a4a8900a27b19043824b7d978e49145be4b3b8a16143459d8684a06b01cc01f803900da4cbc89e4edd8d42137488f4c7f89ba11cc2524bab824a2eaa43fc45b082517e604c94e10bf221fc2aa87cd0d561e2c3a190350aee29e456d8a4706aa0e4c7188b1b15ae2b643a98edd0ed253041e2941918fe0d1ca3b82f3074639eaa60cadb148e1f3453c8e3115ae1d4c2ef82c906aa1e2c53082dd298a2a3c17994c31cae4ae495a933106c205642d78e0509f216e473850358f9a1e2c2ea857714f22b6c81a8a610daa47c487e8ab508ea16b45629421277a2b62a0cc1e703f651d456c5035a98a53945474e4f8b5e29d243fc09915ce) (ReplayFast.packedGroup 6 0xe8a890c6c11ef941f6361907ca1ff08dc158426d84be09b4342507d8d822d7282bc6c724d1413e11d82da83ab1d5c0ea4ef1832a3bc2742c54f1d092e86a058f6e8ae711cc5d041738ae605ca826c6d721f9095e11582bf04ad2cce3a18b329e7f007479f4ff78d461c0a08fc11f00f607827e2c6c710bd3f0e33591c70952116c27c4f3f80ce047a768c2231e853a26178832d0202484260fc6b50d82307a630c04d0096067a62dc72111cd316623184f2986f08cc5af4c35873a3d1c3398ed0986711a48274c2d8e8641f25fec62b0c112fae36087a897bb1d7448f44f789ee3e325edc755073a43da5ecc6b51f192f5e2f086491add2f1e8269080974742342a44ba18d961374777927909412e7e174822f03860dc4973830e973b1b1c3b8885e971f0ed4361823322f1144631986890eba1d0c498892f0a2240b446082ff8bda0bfc3bc45118c66175c3ae87830e8624c4497902d118214444814b838d060aca5bec0b5056d234677f88d096bf1b142348fa696a311b4a1e4b4b8ee24eca5a3cf3f125d2cde33c82809657131c2594b1f880e0fe258bcecb1dfe48ca587c6271209183635d860c92530e441178699125125d6624926703f9217e3b0854f09fe22d446085251d122da2427c68911a9203e10b932882e3085c16f40c182e20304a589056818325d40b890570f1a51dc4078bc70ec2217c5ed86ad0baa03045ee8b7d12163b2c84b8bc1275a2d2c11b884e8183203c0608bb328ee25d45be891311962c3c5a58b1717b21a34a5d4b17901e217c9238bda961f05c4407885f17b61754356947720ae1e3411b86d511fe213c34287bd0ae62f647fb8b1e90bf030440785891765203e9de947705c205c440786ad10be0d9c5cf8c3490bf25d453d480fa77a2c3ca3b82e112ea1d0c4078c610f8e2e3c1d883670a9e217c58b4b2385ea462258bcb47174245b45d14b0f92ea03045ff8367170525d60b88bf70182245a437c3b110dd17ee341848109064c3c01645598ea617ea0b8d3bd02e215641d182f320ae2bb4283897492e3500c30887068ab305c40608559073a245e9db8aea90e341c44234559922e0bbc82b85a10ab22a440af8a4907621d743a190d110e221d446089351f723df43618b0f16d2188c1d88971235e2b92587d205185d1566524817107522a4411783b105c205c41c280c1154a2b1c4b8869b0a9e0f0c2ac8ead0f32415c3c6897312ee2adc4b8847d0dae2cea48bd3bd15d9228634f87bd0f39217e1e18eac8ccb0d543ae89168bf31a6c2ac450596c63a020ead14f03a905c628285f90cca292482b839314f625cc4bb8755248a0bcc7e291210eda05c2332c50520ae0bcc33283ad24ad1996282947707722c3a2fcc85f0cca17e242fc0c11646162459b45f98a0a312482b874310be1f1c2fc875d0b420b8474f854f18662d7c1d986c3186d17e682b850510be1f1c2fc941090bf05bc89045f9a0ae167c57645059522535442f83670a0a1e9c2fc9323162d17e6117885f076208441b385050eba1e0ca3b85f916562d445a386c3057a3df4450893096a32cac42f850528ee17e434d875d0eaa0bbc9318a6296570f0c5954b399cb60f6c73d4b35807a00ec1964b2b90be0ec4a3b8b0f85c23a442a78ac68bf30b841b383b10eba03045c18beb0eaa0bbc2a78e9107862d44361920b1efa3bac86845598d8211a48bf45058a0a03045d9858917b5141642f8b3520ae0ec428285a10f4e1f1c3ae874305c217e4595450590be2cd43d387c707623a4c06087430a0a2c8c1e18b0e8a0b217c59a87a70f8e0ec4749875d20ae03043a18b390d3614142d082e11d3e153c619915916bd14163a180c10eba0ec43d387c71d262ce434d850505c23a7c2a78c3317ae3eec4928c2f205a46bca3886231ed630b2282c74301821d741d887a70f8e3a4c59c869b06ce415c3c685210a0a1dcc5ce8bfd08023a549c092230826104474b8ea100f210ec22d845d004a0f9c02486390c4e02bc74d8e9f084a360c2ac889123bd2ff662c8c371f761b0462a8fc318392e7687f947117423eec5ce4b3997fa30dc36183c316a1217ea0c905701824ef45ff8bdd16720e24a2d87cb1e22504462d942710be2e8aa2dc69f28ee0b8461a8b9f28b551de2d09056a8b74c8c5d154278f1a14143b98bff0eaa0bbc87f873b18b6178c20084111a6d508e35c8d7ca8332cd482b93bd0f8e1684a08c2e10bf230d29dec5a720ad4eb61d99126a6830e74991c755248919963328a48a48b49143d0531d8eaa1e82835d28120d61502983c0c70559498e1c4822f0d86246415e907106a2211ca088326a48b1f2c34f87a4a4171b0c1d8875d045e246415e907123060d441ac83e1108e0c9c0de8f5504a52c3e59b8b0f22db1a5c8ac50bb8786509a82bc0c129ad3196911841308b61c0259acb3522d919961cb8aea8a0f05bc62b44098d96137438243378f060cda060c6650a0e0ee463290bb1bde25d406082e124c6153c28384090cca42ec81a920b1ada1aac3c7824120ae16c281ac6ab07720bcc23b945d02de091c12285750b4a1cb4285850d206a51e2905c5070cca319485d83b91bde25d420487cb0a0e09043328c6524c60ee453d897306aa346c45c941b12164ebc55b49758eba29ec1aa8974a1775064a2e816f2935415e23990ce8a0f19942834c5f882a)) (q (ReplayFast.packedGroup 6 0x2dc483d834b024e08cc0f3881705220b043f441f1aa4a073c1d8911b125e23043ae831d0eaa1cf4313877716d254f456841cfaa4a1d7418e87550e7a07c40e78a950c4e3f9c49788c10eee2da45f741cfaa4a073c3ae87570eaa1ca439083b91f36518c516829512163b2c5ee93ad137231d468d8eeb181d0a563aa95250772518c5168f9b039e1d7418e87570e521c844fb8c3b0a9e2da45d588b92a5e31ac4978351275a54a44dc41f1aa4a1d743aa81f1223624bc460829507722eac56889f78e7a1ca47b84295aa4a1d740f8911b125e230450389311146214c0e784870f4e0c743aa873d0e4a1c844fd89f7169e1b0ca208bdf0d8e3f145e4953d0eee1dec31186370c720d6430d94ef0c3244340f382b9082a2f0c14882950452199c05b8f2709621f9c5e888a90aee1362503c73d0e5242b20f8d5250eba1d5439e8729075a0ecc0f88b4f289207ec762890b1f7a105445990b1179107c61d683b32a4a073c3ae87570eaa07c47cd89b9125e2eac5b085a124522d9a4dcc75d17ba1ea45b9907d0ae71a842b9454182ce2d0a0e7cb572a4a0c743aa87290e422d4ca9d850702de16944dc8541140e28140e745418eba41f43d48931205a1e0c2eb8f6b0a8230b43118b5b16ba51741148c32937305bc7d689b71372073a5adc783121e08ac0f38c33184a40dc6134b5396ae1d545ad8b5317752fbea9a859517912d4e5ad952516ae1d7418e87550e420ec43d6892f118254fc1e18c1b16a630343138fb316d203042ca8bee96a71d545ab8721063a54945ad83b10eba54fc1e18c1b16a6510460987ad125e3f145f7859517e1306e3ae87ad126240b44978541185a15f4627901b1f8a306aa9fd5250eba1eb449788c116ae0c743aa873d0e52518c5d5901b2892306c5f78f719ee20d443bd953d8b2a54d260dc7ad126240b47b5857d0c4630ac5b3910d244611a460d501b981a15f46254b5b8b221d54a928b572a6e03025abd525063a54eca95901b2a4a1d7439487210a0e1694a9e8923123a3b2c7f387a9275a1ac43608b5b0b42217c5ab553d82de0c7483383850ab954ee3aa82a8aa571d741c5952aaa73164415455378b062abaa9ac55501813cd634a8f34aa672ccc5ee45eb8d221d743138fe7126224bc81688c10bd5518e7f3892f1182237ca92831d0e521c845879463214554c62349222975754942a784ff175554ae833891d1d9654aaa97c75d17ba451c902552d8d8e1b4c5b9552b87621eb2883c3b3220d198e1d88662a2cb1d9456746638f5e1eb43319164a2fb1e0c360846922f954a668d8346aa4b1d5458395250b0a2ba2a92d5252a4f164456e55258eaa548e2bf8b06aa431ad43d7551fa80203cc27a551d8b122ab2a13c625284d546e1e388ea863b1d5c18e8af2aa3302643e6550f8b361f3218ed50f2a22543c3ab8591200d07c61db8c49063a07c2a8bc4590442194a0f8c7290e4207c2379c6f30d09545602480470c19544e15c8f6caa2316140604eeb863a0d1a5d5c73d0e4222d4460852717561dea1b7d3ad1dd60dbaa87c7570eaa2bd2599c931125e40b44608b329afb1a243198d7ca75f4ebc485516f8eba45bc5ee4d7d8dc235f447b8517118248129dcc92511964ee2637c62b0c4a31ba5ddcbd10afa2eea288c51117b92cce3ae8b32aa1b115c21a550b8586399a9bac46326e954261aa87450ef1541e2a88ed2aa0b0b24733488187662202a81c75d0f5154063ef94ff85860f82a7ec2c3045651ca013cecb2759008e011802702e953ee06384c4a9f31c14384869f0f8d40261009008a39f205441f91cea9ef021405d54f584de3b6a70ece771ba6146c7354dc39c3a389c28d8dc2a17b428c31390bc8237054c08d54f387a63a0aa78c0eb05c953be35087050e06139c3e354ed81323fd2a75c0990f8d53a623984dd0941539e377808e9f9f13743658fcea19f090486754d7a04a4c32a6ac38914a9527e350949e97af177c5eb40c38f0a030a622c78f188940d62c890348c17167c3054f298f1a3ca2936c38b24d93c9e3c68f26a8830ecca20534981a24d2289ec69d227952ae3b291208c1b1d8c3064c7f8d4231fa87ec78921f950e633e94aa9ed71d347b5542f85ea50e2884c695221147fe3de942e9fd70e7c7f545cf8b9e47fa855c74121554d0e01a9342a9a701dc32950558d2a44240e19054a99b1a8438154bd8d2a189c8849209a412428a1f7c6cd05a60fbaa5dc46109e5484e1199212a9671da4a6654a789ce129c25191c708ea4e2c934549f89ce1c1aa4dc4c7094d4b6e2c18a72a3fb4b6c53946578cae47f2a3cc623287914a602480450a5151de352914ea8b701d427954578c4e30b49048fb2a47b18cc902923d28794966359862b24b150f635b84cf0dbd509e35986dea83318cc57b51878112461a3ecc8850fb1496692c8fb2a25703dc895541184660daa733c68d1ccd4ef61c58b0aa76f29548828a86a6531a7c3e187a286170e1c18552e7870e29e294bc3871509498e35186cd252d495e26786e2a4a7134c34686e298671b04619513d8d8e44f287ac6cb21e948ce36f9457092d488e2eb86932415484633b84a8a4171e1c361823311a948163a09252a3bf230416a4be5899e134c5f2504d8f124132882c6ad2209462636b9100a2f308dc36682d3055d1986330856ea2db18ac488515986c6) (q (ReplayFast.packedGroup 6 0x8643b982f3203e04d41c18a370266091c5d145418b424f8483f80c902d61dcc17983b9203e150484681f51f96086409a8bcb02ba059c5d18975070a50541a881e706c637bca05885114b115063b98135179601f41dc8fcb02ba41fc179901f019205ac0b38ba30b5a08644ba815502b20d7c03a94390b4244dc2a485ab032610542198f51210a286c61e8ffb1bde2f543cd854126424efca058c45265e192c7208dc31c3a0f4c2dc8d229ff70eac3ac8ffb0d5243e41544ba38ee607e45a18ba2a82b16b42d0921195c22f6e2bb8aec9797032483f83b91f9608643b982f3203e0d845ed8bcb242216b458552118b42484287bc699268d2f2e83f83b91f9608641b0907f0192073c3b982f30772407c87b83851f362f2c7e5835103ce0c4442894149c8339cc720824d1b1548462ca8f758f224f8251bcc57186607f250dc02b03f210ca064ca37077201b483f8fcb043216840648a1b05ca3dd47ed93e09eeb168451b82a89437286c624806f20fe0ee47e5821907360d82064ca37007200fc2d080c9055219ac90840c994363dd40644b1b935e288c50f874316353dd60c98f74946f0ee450d8c4900de41fc7e58219073a0d8250dc3b91f960d4483f82190b5a0bcc03783611f36073c59a8385073a079c2d094152a06286c2bf8a36aa072144a42d2291389214636183b3057a2144819546f8b7216dc75f54638b7216dc73840c980da0ee47e582f3026a315c06485952399273e15e82c9139d032603680130b560322a0ac5952815009e013890aa817502ca09c0c115d1150683f83b91f96086409a87730e4e1e5c2a4855d24ce25d40b58540a81716842bb8a46a77b54d43bd40c98192067a77acb231de93f663658051009611cc7ec4f178ebe3c5a9cfc6c12a05481e367876924e90c76033806b0ac50a5639f868b0d6a1d7418e829507920f2c9204295863a1cfc34586b50eba4a04a18829512610c76345873f063a4d1a30dc6d303f6186c87e4b2b8d460b4c7fd8707016a2caa790c03d1e413fc61158ff0a3a31dcc17a873aa2ef02b405986a3011d44c61ec83d31d25440e028939ea1f30fe479284a0a0fb11cc24e83ed098941ee07580f323b940ee3e58ff496fb079c5be501ba57247327f4c2f31faf44bc12086d303f6301c0c582b69f5b0ec490b47e1a6961f84a1547178e2e15ba7d2c6c310d93dc635d822f0d363b5a7b5c6ad073e08ec89887a49ed30dd41a44f67868e06341a54f359f723e4c48242d590b60b522acc6410ab13bae22a84349afb1c443c94c258ece309268dc4ff0eca0cda63ac1f922b50756285850d0ce20752427c5d7109d31ae2eb86911f4a419a631c5e10bbe193a61fc22f07220ec4436c86d187e1c448bb4c3f9efa1c344364c3b91d607f2310c68b0f25186e310861b07e6507a61bc22103bd30ce17c8245070530b604780aa919b1b0c7eb88cd10f21c349034c2783f6506a330cecb1186140c3308f8c984b1af47b44c1b8f323fa43704c1387363eb417890f925fa410a606c08d00590c363c6830c97431c7438b870f07160ec4a058ba128261e4a5f7c4c305592f7ea9a8c630a9a30fa5e8d3bd15392f260e7803d00760caa5b0c1cf23a10756241847703a91d5679e86212a2e186a0e7c1cf0eaa54942cd95108eab54940e787550b3603023aac57716c21d5456f4bc3835e463c8a24bbb808e40225d5c7c120752dce313891096e3232ca1f4b678bae2d3c479829696c3169c0e748cda18223347eb4b5da1b647325adc7611ecd0a5e35b82968d7f116421946098d7e18225abc5d71e692d4e3519102969f1e1c61b4a2f8d42139c23b84a0839f549451780c10b0a073c5a74a2f839e28bc5a7c755161528be0e78a2b8b2251aa503c683094127ee73585e91c5d274e3b090b0937346bc54a485f8eba217a484c38b07623dba42fd41524091d5e2bf8ac48c73079ca8946198d221d7435a8633063a419c6be83cb28690c7635a875d124a248c48e88cb11823b2c3708779079e4a0214bc63329090a5646583d50dc107c606f80d904b1073ea9281cf2a221644a92875d039e07c43d486c10afe0a462cc8ab483e31cf418e9525039e24b43ed8585018216442bf952b21822a3c1dc8f9b148d073ea92875503e20a440e7854f15a1073e3908755063a54940e783b1223624bc3ae88c1140e0a4414b86c3116224c442982fd0e7a1ca43bb877b0c6e18e41a88359052a079c809429796c2153c42f952f2a590a46a92875d039e0ec488d892f1182281c4968fa3116224c44518853063a175c3aa82fd0e7a1ca439081352a7a54bc3bb877b0c4618dc31c835106b244341a5907d03ce0a544e9952d16ba186420a85a116ce1404a37846d05d60bb4258856f096a034c0b18290852b0ec44848f6d00860b041ea8efb171e03f4044871d05d60a461488033006e147a148c7e90fc620343ab87d283e307c4a9281cf0762446c49788c1116224c4429875d063a1d5417e873d0e521c845178a2b052a30ec09a953d13ee1ddc3bd83c30c6e18e41a8835916e241ec1a5823303ce0a4414b82c107aa1fa43eb8efb171e203407e80890e3a0bac3e7875787fa046428f42958eaa07c45158a2f2a4a073c1d8911b125e230445a893110a61d743c1831d0bae1cf4394872109fe2da45d588b921da240c7fc86370c720f0c1a8812505da) (ReplayFast.packedGroup 6 0x31a45bb86f919d2504c39587370b6a33b42328c6300f6086c2b2853506952dde33a866d0e061c1c68e8b55844e2f525a9c22518c52d162ef85e521f12c9e8e692bc8503535c1404b219912124c6aa4a3986aa4fba140c0790bc2177c03b864f03ae31a433a866d050203bc0798cef0e021f0c57680790bc2177c03b864f25ad0a0603c85e10bbe01dc32781d70baa31a433a866d0e0a34641408a54850719ec33684a125aa02cc16b42818bbe179403b80ed03be31ca0ebd4eb03ae535c6b741d785060a040eb8c690bbe1784113864f106211945909311196e28e494891610e6e19f41c08bd11a8d2c8611395288507075c63494d705020a0c2ef85e1164e089c3278bd522c201ac5908d030cea19b4a924b278cea19b459382230e0a1c0c2e287c6964f45846a189a1164319f439b929107022f42418c5df0bc2089c418428385062c8414081d718d2540c075826f29ea3f3489783a896430a04a6b8c690cea1cdc2ef866d0bca1c946a18395150e0cb48a187030e0a34643e385d107b233ba141c281007250e40eb8227050231a433a866d05062f54a758ffd0e0d0a0e0eb828118d2089c33a87370bbe19b42f2872525d62f5419691432a490a060eb867d0bbe19b42f085e518da2eb41ae8283063e077c18c8281164e4e3c5904b27964e075c6368bad05060c640de835129ae17846a1838b282a2a546708be09643177c2f08b210c9d2c9e2f285df03ae31b45d6835d0506077c18c8c6916a60c7c17e94d70bc22f8c5bb83af168a4e3c5934b45996a353419a91e119812c9e63685e50bbe075c5d6835d0506077c63483190cda19f4140835f14720b6418f85e116434c442328cb68507075c6368bad06ba535c33d85df0cda17841418b5522c22ef43278bd508be12945908b4517c6305c1c48c871a6e124469e4b218cf619b425285df0bc22c8467c8c871a6e34f42488b27049a3444681d3111a8d2c861c5839716412ef66468d031a8609445a2838b16412d561418c6d175a1cdc39290529063117c327428383ae31b45d6835d18d219ec33e85df0cda1784141827f06360b4c418864f08be1bec37e806b00e612945de8b55075e353c19a872b0e6a1cdc3988725033a06548484cb7a5a232da5aacb770b122d525decbe30b122ef2418cc690cfa19b46368bad0506075c18d92a304920bf4a6b8d031a1633cc65a9145035e20c4408882f03d2343419a8d4d1a5b0ebc54e4d0da62e33025d6c1d729ae19f433692e925d641241d28bad227e350a670d209287531b64ce943885af320c66d824d19ad075e33e87370cda075c63682d719c2343413f83ab07522f24a1c4d0d98da0b5c0eb8ce11a1a00e4807872b0e6e17942f1872525220234195802d074e041c7b44d0d8cf61cd42ba8ca5a8d62c2a60ac21b03f90b5e0eb914905ae1c9439b83271e0e329454342d783ae31a43958737182a09bc951834707720b5a638c46518c50b5e39b8c69182a075c16b8bc9074d30568a481d70e6e1c9460a83aa98db31a42f085e518e24524686821703fa0b4c63683a902ee44ba636cc6918e234342f085e5042e07f416991490682075ca6b867d0e6e1c941938edf175a44fc6a186fb1a8d2eb62ef8b45175a2f8c1c48c6d19f13436638914918f71cac39b8c7a98e331a42f085e51f0a31c4a8b821b20fd31c6395873718e20d240a692b7035601e403b951298e30d0494592ba83af535c63481d722ea4b4c33a866d18e1075e01e8c690e561cdc2ef85e503ae08740ef82d31f5634341a341d783ae535c6968221210a3382696cd2d1a320f546a141d7a9ae31a433a85df0cda179489b81d7186e31c638187c7254e545c67741d7a26e535c63481d7210a31c40eb91372a5319d43368c6308c65496a758706aa2f19d433687030ba21c1283fd07f03f9544e8078f8506823902844c49d08190b662ef85e5007a087416c81de9ecf17842f18539086934362f085e5053e4524807872b0e6e177c3929175226e450c19480ff032e3d9c84442d7a01e1cac39b82d305ae09bc7d58d0d068d540e336867529d61c0aa6bc5df0bc22f2aa0ac5df15ed416e82d9066a2931cac39b85e10bca0d2414f91809a1b1cac33e87370cda09fc95182d305ae0d2c686813122914a8e33e866d04fe0b4c16b8faa98e7340c1268c8c98db31cc0e18b4498d331a46368099254531a63e58c68a8170f0c6a64c698bbe17843248c6d18d235ba9c6c11d01da4e32990c6b30f294c6e2ef85e327151afe2f085e30d7d4a8e5eb8c698bc231a263dc181068d31c69538cee98d331a4319862518f531a62ef85e118d231c28a4c1972111343639587370bc217940fe8f6699c3343467051378bbe179413490f9843a077a842cf851f5641fe33a867d07864aec0bf82b29f0b1cac39b907e98ef33bc98d8cda98db421463680990f9531b62ef8c6d0bc23e1463b50858bbe1784324507f868e06041a5501f8cf6177c33685e308b6400e25384109ff733946448cd101aa04fca6b4fcb820e4a8a7c2cb010c4e35ba720c6750cfa3e147d54dc3a292342a691d367187b118427c4b2b8d9a2caa5eac46318c52f2e5848af70c4e2bfa5d1c6730cf21c0a51bcaff161218ac58249758a9210542a0485181de3f323cdc461200515067f38f930c1904ce5e581330b2a1502099c3b91f9605540ae80c920fe)))) (q (q (ReplayFast.packedGroup 6 0x4fc08c82fd25d233ec02d81110412083468988311ab1016e05285e10bc610ec02d8b551ab234442218d4f1aa6205c2198801095a12ec8af8c9a830b029407691cd0b9a14646ab4111814a03b466880f905b22024672813f02320bf49748cfb061234dc0888d13044609bc16d912f07450446672813f19a200cc06d87e70ffe044464d932505160a3468383331a95044601c81130e6a1cdc2f285e30096022c0168199022102fe2308566814b0b64419811300661cd439b85e50bc602fc6838047043202946898203030a339409f83d31a9615b41458c9b0096064435f8039011631b401646bf8322061405f8d07014a344c10180470d7e00cc64488db1ff506460528d13017e341c019804705b220cc10c8203030a339409f83d31a9615b41458191193515b66aa8bd50d7e1f9c3ff867b0cda0b3c12488db19124d3464d932519a21284a2c41859a06029468980bf1a0e06146a582890cea19f415781590cf61cd433681ab09424ec42b682a89a07029468980bf1a0e0b644198219202a03a40718d019912326c46d8085013d061605f8d07014a344c10182d91066086402386bf006605ec6688181030a32f464d813721c64d2246dc5df0bca0924126917319f5029616c9015014a326c46d8c8916424e9246dc0a51936088c16c8833017e341c10c80470d7e00cc33a867d0bbe1794392914301d633ec1008d0104de236ca7a82db19a20a1c15b80891a06339409f87e70ffe02ea681c159035644b41de9221075134062f285df228633ec05280bf1a0e0b6441988090cea19f469b830926260924938808d19a203e408c813f026e339465e8851066a0ada0f4c0f91a05029616c8833017e341c10c88090096342c67d8d0119ca04fc052803901163e4407a8d0d1a6e0c2408c40a5817e341c16c88330432342c35f8d0119ca04fc80a8c8903d2092459080a483d333ec10080e504460b6c14381e89a17012c11182d9202a177c2f2803d25d2077c8a182fd049232248ce930b026e33447e58cbc9a0302fc97f42199aaa177c2f280df01a603646898c9b191234348a18d1d1a6e33ec1249312817f1afc6aa82191f5602fc06f80d31a260a8464d46bf8876340205fc0bf067232f409b8be300661fa440b9316817f08647d582870bbe1794685881710023b7c68982a1193653dc05f8c89095a12bc8a18d5319f61afc1068d589dbf0ccc6a585df041233ec7a68319079634da16cc8131a160b626a7ccbd0bc2178c21d8d0116aa35642218d53086a148447c4cf988761cac39b87310bc21c946ab844114ce33e2680c5df0bc24d848224bd58bbe178436d86dd0c92356216ccd0705b234021b2c0dd034d0b6616c813f0306339216cc3351a9620f401985df0bca353c16c8d591a2231ec7b381af19f600f4974821f03be0c647cd8d3706ca326c06880cd1dbd0d9602685e10bc63f2c6688365152a181c6a984c30a8a10e216cc2d9066a352c0a7804d008e20f45ea8cfb035e3d9e8fa819919352f5611385df0bca00f40408bd5087635543f180d901be3b7e64491431a25353e10182071a2635346ac42d9829e01342ef85e100f2353c1008203040e33ec6898d5905b242926a7c0cb00f2011c2ef85e10fc634449b08d589a03204c6804d0b8672340698b8cbc98f7011c10387e297c7011c0228d07067232f202fcd5b00be05140a48ce50b9e355a02fc35103ce017c8c041e9808e340202fc05f03d200ec1028047009a03fc7c8808317c631ec680ccfb260206bc84f4c7b8bbe17948a18c89006240946804be383ce31ea02fc2050bbe178421d8d5b1a16353c65e805f00b610ec6ac904517c6110c07986ff0b96354c27c84ad0976326c05f91cf0ffd07a61a8886103d135763138d589a9f177c2f0843b1a22342c6ac4d1188762f8c2218be19ece354a430c7370e4a44dc194917483d332bc0a092f1040a079c0238cfb035e0c1c0f4883d105e20cc4308be106b634446a687d70c6e35626a6c5df0bc24c446ad4d3d81b603441e78d3c9a8f06146a54d1183ce344465e8c7b98f633941e880cf1a96065c64d4c7b86a231ea6a1c275269934f66728d4b030a326a68ec08b24e134461a881e7024a4602686c08b0155342e11286fb0c99342696592e9195e0bf4681c13f023134065a28249013d33e68498d5299c30f6c6724ca984362f52653c6270c4a2c02643c6e11f121882639cca7195105ae0b5804f0cea19f41de900502d71cdc0b54093807617942f18093020200b2636c1970221318e6318d5c982f305c6734c6998d2113c2268d6298d3455c6b44c639aca181c6844c1799b2181c6774be38892113c6ab4be199f64ccc6834bbd8cea19ec33684eb246a1c125aec67b0cda2d725d6cb0b16ef1614576416b82d6315a468c31b255d17a62f48d0082d7059c0b58f909063177c2f08463257d0a0e88488d1242d0a06336929483af075c634828117c22ef41418b2716ed0a0e63481d717c22ef4a6b82810baa295459382830df2346467782bd07a6502c53742838bbe075c2ea8a5518d22ef457686750cda17943828c3717c62eb44188282975b19d43368c690e0a2f8c0eb8bbd25aa2eb25f1cc6903ae2ef49664be1a9ae31a45f086ff0df635940eb87c305022bb459385b919dd2d4e2328b5297c319b494a81d6977b1f0c33a866d0e4a2ddc94d8706975b) (ReplayFast.packedGroup 6 0x177c2f08d59038a4a842bd8af50c4e2bf21f5c57f1e9107166ac82a5022219ec2ef866d0bc2071425483750af2437a1bac5df0bc24bd20e2c5d50cea0714308940329f107162ea8005195e19b4392879d0f4a0a9433d84a1177a1bfc7898d1300424d6c69281c51aae4f7c67042a5854a356a16cc57715d10a961528111000a32bc33d866d0e4a2ba43e385d50f4a15e4556829f094212a467284eb0dfe3c4c689802107b64d6c69242a58f96356a14fc005195e00ec0a9817d0356061c0c4807900ee019407480ef1c824c5212ec1990a91086617e8f06838b177c2f087751ab205e637c864882232b549f08005195e17540888ce50b6e16e46ab8d5502ae05e49c68c88837f4bcc78941798cda19ec04e84a929b504463368005195e19ec0a981ab01d203c486d8b211545024e0a993e880bf012c049405b9aa6003e2f085e31dd5001ea9a855a800b001402d8d250226083c1058d1310c233ea002c0071aaa016c6928141000a32f407b805f1912044408c800f01be4524689411180b634942ef85e505fa0c1c1828cfb1a6e09d40f1405f800a32f407b80071aaa016c69281410bbe0364007811905fa0c1c9708cfa801f03dc0228d5500b634940a080330bc2178c403880d10221fa421d843f1aa64e5c21a4005800e355402d8d250282044c01987370bc21c94026805f0222219c40681bf000a326c02187e3106605e467d832b060e097408c8cd101ea003c0e281c9039632241268d1314fe0d6c6a68d5c839717942f18039181905e60038d55037e00cc02f805b1a4a05040028c9b00861f8c80a8111101a013408986750cfa177c33685e50bc600f44308d1302f20bf408c80f5001203e40168cd1011a322404f8249186e3cf46ac87051a0e0ac436e828b14d105e602d811310c2344c0218d25028200cc2ef85e51e9a4b4c0f18d071ab209244bd4005800e35540df8111101a017c026805b1a4a050401985df0bca072c689800519f600f47e58cd101f2046417e83051e9a4b4c0f18d371a0e3564124827518f6322480a8178800b044440681cb1a26001c6aa81bf00be013402d8d25028200cc183825d02323344002800f1f961f8c01c8833191209340e241cb80b63494089886119f609740c58cd0837f034c06e8c9b02fe3392088c0071aaa20dc08880df01a608646898c9b1a0e064610b82a11f5504460038d5500be016c6928141006619d433687e90092011c0218d531a0e326c088807f08ae11647d58d571ab20a843ba8d130e0a1b7458041118066001c6aa805f00b634940a087e90086326c0248d530bc2178c261843280bf10ec225843f17c2355a003c05b1a4a050408980330e6e1c94052805f19a203e400382fd06560464430880d1a26044464d804301a21fa41ed8ce51ab603c42e881ab02b6053467c411180b6044c39b8725000e0cac4308d131a4a0f6c1e78d4719c9001e02d8d25000e3394972800719ca017c66880f900b634940a081110232203441b811310c233ec0df8c9b011206420dfc5e10bca0f446ad8d4b0dfe0a7c15282dd1a0e09248a24191800e339402f8cd101f2016c69281410222046440387fb019e4c941438f23017a16cc2568d5b0dfe46ca003c05b000e060c8a44007832233ec02f8cd101f2016c69281410222046440687f51a26001c644824d02f1001e689819119f603c402f8cd101f2016c6928141022204644068809100e029426380330cea177c2f08007147a252c53f8a7d28064d3478982d9037e326c04193c90f9e034453c846f0fd215ac28c841707d61142003cd13032233ec02f8cd101f2016c6928141022204644068837101202942f08249039645148f98d07000e29fc16c8ca91ab10b6602d8d25028200cc3148d3d0fc5064602f8cd101f2016c69281410222046440687f50226177c2f2886103c6344c1248179191209d41ea8d3682f3021c06b809e8223017c668805b1a4a02940a0811300661cac39a87370e62177c2f085e50bc61c94183830519f634dc01e886103c24b4c83a81e31e9a09d4689807f1ab209246838c8901ae011c98587f30fce46d46888d5325c6424202fc05f19ca03c40bc8b2680bf017c067855680bf016c6928141006617842f283d707a20f6c6ad8d371a96344c37f913729ea0a7c67d8c891a0e0c1c0d7805f050e0b7412487f7177502962ef85e103fe084c1078d591a261bf4231864c80b70b6480a80a50222344c0c88ce501b615b409f805b106620241e983d91a9634dc1ba86bf277e3c6412485d519f60e9c17e88ef001e046235fc05b0222344c0c88ce507b234dc1e98d4b06ea036c09f82d91012405433e866d1912236c04f919d00120bf4684827f074515b607680e71a01064605280f102b206ac0bcc5d11ab5044602d82d91012044c39b85df0bca1c940888c89007202348a194f519f634dc19683090322339409f811901ea03dc7c8804d1979044602d811101aa033467281791935044602d82d9202a044404f80850aaf064c64d41858aae4eaa088c0a50492044202dc05b05b2334407c80a5101204640a181371aae4d6465e405b85b24054668805b191215b40c28d128adb035c46d930a830b061467282fd032305647ef418599a2016c64480a505b24054986824911b6344c088c22301e60b9437f8d5a80b7334407c8be3014a0b64404818519ca)) (q (ReplayFast.packedGroup 6 0x1cdc33e831b07021c943d282fd25961cd433d85750006155c35f856d269a0b4c698859927c115b66498c950ada326235fc19106724ce464743338e6e19f41c08cd3198e33340a3856d19920ccc1e68cce8adb00d42b6411183ae044496f456d808e40241cb83891535044602d92cb000a07140eb800325aa4a6400281c518d2000c01f85e50bc635a40888147009a03fc2ab802d0116327a02dc005038a075c634800325aa00fc2ef85e10bca178c2b6875700b61afc94c804d01fe3354016808b193e135c2ab8287228634646188dc280b700140e286750e6e177c33685e50e4a1c148a183270156008402d47578396425235fd2df2532044600180050bc2330408893770a423c720e5c1cb000919360a38139197d15b60a381451a55155e0218003000a178426b81a7050e208c41487fb22be12b47a885570fd200d467f939d19f9155e0ff8fab19e5135e7e993248823037464e411199aa35946608df7014b35a498f8d5e800700140888003014a072c2e481aa85af1d5c56840a58bbe178c03c80a483af4c6c0024003800600142ef85e319224e2c9768cef0822335c1068035009600fc674844d09ae4a9467681d719b631dc2ab80df0ada20d49ff8cb901fe3e4404582d70672336410c91448adb037c45492a519da16d426c848709264db464141d789ae33a4025803f0bca178c2b680d91906022c01680ff2292135c02585e30bca00fc674856d01b2320c045802d01fe32e49528ced0b6a0644072805f0e561cd433e87370bc2088c7a1845319ce305c2a48523185e166c0ce81d719c60e0c314c3b1152915b6208819109ae33640238cef19d2113466b820d006a15b43f2884319b233bc10685df24f2305c8aa456da54a33b409e93188aaf337467787750ad91046677855719ba084c9768ce9089a177c2f285e3254a33b40a487750ada450c5a28c830492104493c80d9090e339c0248f0a8adb19d43368c770e0a2c022abd2cb09ad0446001811119e110361138f428223061c65040a5881a19ec33680f12459000e00286750bbe17842f18003095a3d4405292cf08224e2c22d85570222172493492988aaf35942578d5e87d704dc89542d982a60b62052c5e1095a3d4467384af0149000e001800525da177c2f18005271602d433a867b07d613146af85df0bc2155a001c0b5000a19d433d85df0bc21054001931b25da13146b285579576155c55c456b9086200a237c44127d902969768ce88007105421f8005000611bc33d84150cea02d426384c5000a177c33685e10bc62ae455d80a5094e103454f845f0926155c64640a5800a19ec20a8675016a131c26280a50bc22aec2ef8ab90bc64e2c66a85578c4e2afa052c0e90cf6105433a80b5098a001439587352782041c8c985d51582155c98d85491566161455b80a50b9249a429192a88aaf4a94002446f8cf619d405a84c7098a3314237895f2522135e9528ca30a3233b2237c0d3098e19ec2ef866d0bc6129c641840d010a124c050845d0ff233b444c85b509a9000e39a867b02be15d420a8675016a131c2628ab50aee1cd433d815f0aea022420a8675016a131c262843f01a6177c2f085e30006121c249840d00f2117c9aa88051132135c55a858115722aec56086250baa02cc6464003887e034c00144518d221d1c7dd441780ce06aa1f5c5df24f10b662e393e8839701f4967400380064e720e2c5df0bc6116c84441858b9a4f7a088c5df000a178c8e4840e820f013408381ca814b1724967806b203e072c0838cc280b74b3c03e811c801f1ff404f4005800a04442e08d5a800b355c0028caf237232f40e2805b001e04046688021022202942e38ce480b71484291805a814b04442d985e126ee032c06d80d51a26322405684e727b60faa007c735000a32bc8dc81c5197a355c088867b023a048403e8a67001e354c29180a50aea2b142be857f15422b442e294d0814b355c0028caf237232f40e2811d00fa299c0078d530a46055469280a523ce339467c813d008a04442d9805f193625840678184838b355c0028caf237232f409e81110b6619ec3368d5509420b6467280dd038a040402f8cf51936069c6448b2127ce20920e2cd550e6a0b6467280dd0222174c336867b0942001465791b9197a355c2d98cd10aea0aa49bb87c3038a0fae94c8d5885b319b433d84a1022200146578725278a0aa42e4879c854b310462e857718950a7e37f91d6838b17842f185210a464e246a94111854a2ba414f8ce5022207146aa85bb1aae168417041c5853e33941528ae9038a16dc6ab41c5800a071465742a58222168417095351aad092e2308564838b11849844111838a0b6408841c5838a177c2f08d5b054a192437c87bd04950a966ad81c51ab20a9494c87b91a96001465786ff0126344c1e98ce4854b00146578d59054a355c3ba8d25038a356c3dc8d4b022219d433692990f7a1c1411191611a6e0fac3ba8d2516ba0f3467242a5838a356c3dc872b054a118412588e72531092e088867b0cda092a152c005261232ba125c4a107d507166ad87cb038a0a940eb81110cf6177c33685e10bca1c9420b85d50f3a30dc98886f919f6344c6aa84a1049616e414f8ce48497177c2f08ae315ca2a9452487410d261aec85e848904960f3c76b44178cf619b41f584a10df2356a0e2c2a50222) (q (ReplayFast.packedGroup 6 0x24744658ecb1fce548451483ad1fdd14564c6869313d214545028a2500e201bc1b088db06aa28c445389af168a26a44f489b30a2a2b944d6857709821f0ca094b458a22004a518c5150d2627a45028a25129e0d9c0094a2591b6004c01c803d13be26944ec823720a21abc13f88a713c60ae459089d6940b145446d89e90d2622a41ce83a1134e26a45a289ae8a2b27a43498013007200f401f8a33140a26dc11b9051246e1abc13f8a31057214544f390d3073628944fc8b218762480228ac0130f4e27a44db90510f8a28cc037807105fa14524f4c9950d262cd44c6807100de27a417e8361038600ec01e803f06aa38cc28e8dc693d327a44c64ae58d5600e401f8b2093d327a445489eb80de01b40388073259127a63a080130eba27ac4ec839d13d20ec417787ad179224bc1a888c10ef2428c57249eb80de01b4038807316ba4b241ce874100261d7401c803f05de2d545e4952f06a227cc3bd8c7f121627ac765939e96bb09248ac8b4585de2f241a8801307622d125aac039007e54d4a6885c509452d163a080130eba1eb4a19892f11821de43bd90a30c4654d48d78fdb144d2cd646d8978964311dc2544b1b91522762572c623235e27fa349c9950d26239e2be896a8d2701c4037806d00e6236c0098583282625e42eb84010d26239c9648bf7115224f41c2839d129e0ec4117917d0b1a256a473c98d11b625e4009803d007e54cc4c290510f86239c49e4a698b06504a524cee70f260e444eb4a2d86a229a2510c241184d286631591af143d284e2eb901c941f41445104a0d8d0e1a44345914f144127f63df88fe92030e2c94b48ef8d5e09fa305c59102e914561b08355098300ec01f83699bb2147474340138026267200ac3551ba9004e5248369002a004c2d3817486d323fc1b48a4913ea1304580806f00da00ec01f807100e6145451988db0f7e194c5118567143a46bc51486250b5e13e450684cf1d623af428d8de08a2b13043c89518898341443de87c1136a28cc50e838b22a6248c45a8515145216bc5068577142e167c5098767078b15341d2c41f1ec50da652484c10f8254d4060806f00e6159c3de90510e8600ec01e803f00e20f1428a860b0d4216144fc89b7145a1e1c2ec875f074a0bbc8ec8bc9144a193c1a886270d2a42f43bd83691bc90e964fc89b7071201bc03883a48c1754d4060806f00e6159c01e803f00e254444fc89b7145a28141c4875f28ae289434e91d9074b0d841d289e706aa39ea28ac3c5235e3b140fd85150df62fba2c3c3a91151145600c85ad28411306524806f00da00e401f807100e6182c4f983c50eda02642b380c12a6a145446d8a310b0e280447786a71d8a453c7928729094a3f7426045158f0e1d0c01d803f00e201cc3298a21235e175c513875f0c4e3ecc6f28eb506d337f4755890d0a2a0da4480460b8c160264060460b803201c4039858513fa194432988db0c1615dc50c49fd941e161447b806f00e616cc2b38555007600fc4fe863315c7379428e8eb493fb16cc3c5806d007200f401f8073235e2b8c343868d0d1e17f44fe89af144a17548f884f909452b8e2aa8039007a2b8c46d8a1f163618ac35982370d5a52443704ae380e201cc5168a250ebe496447784d31409283e4608a15141d2b564f888db13f128563af862b1f65283e2aa87430b0a283c3118633235e287c46d8a2c941f0f145ad877f06a228542d68a0e942b01c403991af1d8a07ec329834511b6151450a4a6985de2f22524ca491339229e1cf88a694cf242c28a87ec9493169c038806f0eda0bcc1df912f031e0d241b0887d0b364f82007c085019a003ca7b497b8bae3e9c423908091df00f401f86a711dd252e884838d178d23be32885fc91cf070c71f430d8ee6073c177830c91b71d4ca3b48a9839e0bbc59a48a7846e1ab49874861809e012c3418677056d20de9d284af114d05c60728170901b039c40648358b7220aa418c16705f6315a406c455097613d2402c031008646f2401c07700f632cc78947f781a64e8a3fad135039e040a326c7890f1e0e9a2abc5571522193454687f7151616743ab464d95321fd454e81cf0c9a29c23fbca990fee1fd454e81cf14e21d749cf892f11823b4a3fbca990aae54d23fac5571522169c3abc577151d1afe2c28a9a8aaf073c5388a990aae19342ca8a8c8c9b1d741aa88b912163b2c45993ad1fce42c452c85e398be2a522b6c57f1535155e2cd8a9c882319ec39a93b127c10cce33d866d0951075e0d78059267d072e25c81c58bc2178c8ae419187d210820bcd249024d04462ef85e102f1041e37c84f8800b110c3f44003800a4a94001405f8fc640549bc4003800a4bb4001405b844e3e82001c0050bbe178c33680030cf6400a001c003000a071402d80dd01b610446b18d152636017c28c8cb080bf07149a685d5032219ec39a85df0bc2017c2ba927918c60c6a02dc1d700b6041c9568d68820f177c002873500b64b3c97d8003038a075c96a867b0bc2041c2ba92f90222072c18d86272a462b7218dcafd0afe2b620e5d00715e9044639292212531041e08386750e6e177c33685e50e4a4a64382914329ea0cb495a914880b7072c8cd81cb212a19b4392805b06361e9417e92cb000a07140eb8c6900064b5408883330aae46e432645578cea19b400281c50e0a) (ReplayFast.packedGroup 6 0x26744aa858f11cd0afe01388db00de01b401f807100e60afc34f8fdb0f3a073c1b0838f1ca60d54964438f871e0d5420089d8871f00e46bd849512a90afe03880730ca626143198e78804f026400ac5fd057e0054a208b35004d005600a82bf16020ecca90802711b6288c009806d00e2005417182bf007a24c4426838f13ea3e5c4da942b13ca0e74454438f802a2c0415f82c3004e236c511801300da01c4171803d007e1a2449888cb1ec227ec4968ee9109a175c119934b241627941c788a9136a0e143cc83988bfb00544c2448d807600f418183051b910dce01d803d1c6e0c246ec40c985d22e3a00ac015057e03241b9898d0eba12344f388a9070a28b448c448d91b625e41b9806f00da01c4039848d070a22a4964448d857e0ecc00a898d0eba4eb449885d70d2a3b6434f822b057a21341ccc25908ce00e401f84a9091a25521b9c0150492004c81e82bf057a0ecc11586c301921e0c01e83930cca0e643b18a330f12236c34f8a2314521a543f081c30bc21b1c4bd89f51c5638b423383730d090e6615f80150cca03249d68931109a50ac51988db1445005615f80c9002a0e6434f85fd0d4e4c3c11d894e8d4f005406482bf073222a434f80130d5226944da87410eba40f41aa93ad125e230476990a30ef226c431186c70e061f0ca9a45fd927a032415f801507321a7ca038039007a483c45488db007e17f44ef89e50eba4eb449886a70dfe12944ec922308d611a44ee85a513b51a9e00a82bf019249ac1cc45fd857e0ed4361861926950e664db8a33280e1a8c15c930f115208ec4f38a3913f1005600a80278192265200ac38500de01cc1cc893d073e009c3e185670bfa01c40378361007600fc4fa801513ad009e1cf8385057e009c15c85fd13ea275c3ae835507664004893461990ea4f2a013c69f2072188c01385fd92920afc1748b8f0eba2632013c2bf019227d456a89d70eba1d041aa80270ef10e661d0893c871f004c036807107420b8ca0342bf802601bc036807100e64b1a064c01311b21b6c35a89bf0e920afc4f080c9071e26ec00989a31dce2494465884d205a0e6449b806d0db601c416f868b007600e4017803d05921e549e886a70c4608c411685fd139a070c7708d791b8a0ff49bd811529250e3e36d89e10026268c0e7860113a22734319879481930afc17988d90e9203244548bc9070a0d44310892707660b0c82c40c9937e1d2446c86b5071e03222fec03d007e375a1c7c039007e513c25140c991b21b6c4df82bf13c2269406492611259032646c86db137e0afc4f080c917b226aa064c0c9057f1d2446c868b057e17f44d7838f135a269a1c7c5fd137e23643458619071e21b423b857f13d921b64df86af205d18662fe89af13d50e3e1c789a88bfb0afc4df874911b21a2c35a8013007a00fc4de89a30d5e18644e6860121a617f44e889bb0c461d749dd838f1ede248c1d688c112511866009874911b218644e842bf91b21a2c35a8013057e26f41c8822f20ba21b2494c9f716d22702353c013007a00fc37090810c46375c4e642bf937e1d2446c868b0d6a00f401f8929057e26bc4eb8a49204224944f888cb0d4e51142fe49e1802601b401c803d00e21abc11d82e304fd26fe4df83b30b121d2446c868b0d6a280c3ae92811ede24b41c28b1b24c223624dfc0130b1226fa4d9c38b135126be46c868b0d6a004c4548385135227d43a4905d0eba3dba4d4c3b5135126b68069068935308cc7d248d9930a16242c294131fb62552453c13506891aa64db88db135d180601e803f0d4e1802349d0010f5d198e35a86e08bd709041db8b908a2b1ad47ca430185723dda009c69300261454331873f007200fc35485eb123a3b2c5ee939f0602188c8d78a27141631fc2c489fe8603004c28a86630eba1aa449188c1124a40b4349873f06022c4c46c46a98a2a0c0434c86630e7e1e4c1c28c4911522922349c3010492004c28a86630e7e1d743c887a700da00ec01f80712182248c48e88c11d962f747f3911b273e0eb41d886930c461de43bb8355079e152c45386a90f8a0b9470e46a98d3a1aa2453c9f1143e288450446a9807a00fca3891d913c11a4e01e803f235e289c50f869d0bf90c0628a866300260c0435482950c4618ac34946a98602004c28a86630e7e1d7401e803f13661aa445389af0bfa47643118641134a26c41aa8779249a242a453c30100261454331952b0afe269ca3289ac8d530c044d985150d4216244d44693a35e26c2180c51520a21aa418086af0b122802180d0510d52004c3d385150f221f1411b86630e7e1d743c1807100e64c3c1c283010d26194c833891d1d9646bc7f38a26860301bc01d803d007e01c42fe90d30c460d844f183551bb21de46978e871c6e0c0453346a9846e004c28a86630d6a1a2c354930f070a4e6a354d05100261454331873f00e201cc35486530c32004c28a866314320a52349ca0f135d198e28a874900261a4c4da8397218224747658eff114e090433189f4914f229c58086cd002614543a48693136a430448e8ecb1fce28a42f089e90b12280a4f4cf270afe285a453c0130a2a1d2434989b52182247476586b50f2a188c8d78fe714511a4e28a8749007200f411b905116021a2c34985890f26280c1c292368d2714548288b010d16004c35a8237124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x592510c7630eca1d74510417985de0c9a005c203239e1ffc05d8009001605e2512c15726f903360668fd313991b46368915b0856031c1e182b7048608fc502802d02622ca2511c21d064d12ee22a84bb27ad21c611786b5059221c4a394a21826630e250fc23307161ae4161868b28d221cc4929411143b1c44310411382260d441944215842a4662322c7890d8e1a7c34241f383e619148474a1988c613ea1fcc47507f1095e3478256942f00c401a82c904a5283e22d84f48f3724447c99096861f0c3c832825a84af00c401a825689631d9c20f86bd08da140c7ab84b08027004c3cd416b802605aa506c0132205282e0098ef49413004c87a4173802605ca502c0131645280e0098f009403004c59d49ff802652a24fcc013168527de0098c4c89db004c27649f58026402a4f9c0131ffd27c60098f0e82d3004c0b449ef802648e24f6c013223127ae009908c93d3004c7cc49e780263b1a11cc013047127960098ec888f7004c23d49e380263e72399c0131e5900b6009802c8103004c04042f980261ccc17d82f9047643d24f0cc251f2652aa4efc8ff1875277600984611fe5104e09d812683b301fc24e935103b2104a237c04908dd186e3b8861a852f1a2414b49b78d9626da4edc78f219d1fde02187f693b317948e849d784022f0a4eac5852a6d26be1c689ae931b04dc4c649378daa24da0c8c43d032127461cb90f682e30a840b849cf819e4c924e6c0cd29ed27260e790d6938b073c8644327839e0c9a196c1cf06590ca60e783288eb3073c3ac43238e461c943938721064527060e790aa937f08249a149bd8d42529a4ddc6771f8526de2398eee86170ba418549b58e9e41524d8c1cf1d1126be3a78b9e8bf719c42fd49ad8f0a2d424d5c7451c61269e347923a934b1d04a1a49a38eba50c24cec46327c926566088002931b03dc08c498587e24e2a4bdc97312f3184c8494973839e4d124b5c26b1db5258e248858692b738541e88e7c92ab0e7c941493785ea0f1c11f81f5126e0ada4a7c39d1891252e39087270a9125261ce92829287051c0a2877a927b3f3c837822509ba1a8436584731dba128407583fb00063ed462282da8657073c1954939a032001a49bc76d03320d3a494c0131ea63f1a493c4a9094e116c07384f891cf19147ad465380264dd202fc03100bd135e06784d68beb2bd45858b03288229b2210c395072e28f2006c801112a02f400684208627087c39d8313233e17d432993610d8e31d246dc03101b21f92454c15716d521b63b981350a911fd620f916a8f8301e403b86508d4f004c78786fd0c95180606386d7207d0a7e230829e8b0f03549bc439b82ae1fd21c7c6890ec2154491e42838ec2154490240738e9e0e34117894b20aa0f3c141407180261ccc7d88fc880df07eca0d861a80db00940148174807f00f470d83cf1c1900f61ed94f28077039c8d14039806a448a013c13d0251006626984cb1781005e1db86cd04820aba00ac013009a409a009c019002a004c1c785a70b3627142bd89c8802b0e3c00a80190076005ca6085a70f8227b42bd89ee802f26340138017007600fc86983af046625e401382ef17920d4400c873f071e1a8c1c586c900da00e401e803f00e6419c82d8923123a0ae44608eff04fe0dac34187190ef2188c81c93eb0f8216bc997403b930a00ec01388a9070a00640e78a0d00de005401f89a713e627d4869934713e22dc4492403b85860ebc00c838b0466009c0e78a0d00764542037c249002f005401380170b0d00ee013891d124e3bfc3ef836b07ba0b9c1a88bc8802b00544ce8027039e00ec01e8ef907360e1400c8781002601bc036807100e61a9c2d785a7258e24f44c2895b12d608ac35c846d0b0231ac4aa860112f11a9e3b683bb175625cc2c280188983364c6e5828f1ba112363e094c086e74ee48d843699b4e398c1478e44818336ec757828f1c99009e4f5806f00e20d840138015146a0d5400a8017007600fca758368805f1db41dd9030804f00642cd8585018100664ca8017803201c400b88a900de0d84353803b007a418c24683728033004c036807100320b8c00b838f23fe40f4353819d004e030403780730ace22a41b0824911b600ec01c802f007e277c4f289390aaa130475b8de71b1a36e41ab835907fe033497b40198026006443689cf0d4e005c01c803d1cba35fc1288e2e90db005c353926a8033005c01c803d04f61a9c0378071115226d41b089a506aa0dcc73e4017871e009c46d806f00e6005c1d080190f7a159c060807100e6194c009903d131a250c4bc893d130a18cc15e85551ce903060608a1c8033005c0e780190cd61e7200cd4c3071d005e353801700e2004c00c81fd10d923663ce86ad074521b61c7876d00e201bc1b0886d0f3a1ca4a65486d871e1aa63b6866b25251a9e35385a7071d1a9e0138073071e1ef40368039007e1a9c27c84a30d511a9e2d7838e80330e3c46d801900e61a9c3de90b510da16bc218486d8b5a0e3a3cac68916cd1aa600a94e08d4f546c1c745fd85e60d3a1ccc74f21f50afe0e7921a804f2cd400a8013004e27542c79484804f2634009806d00e20afc1718fdb12aa01c4037802700260afc81e910506c2005401f8073133a25242c9840106aa158c7428962871f00544ce42bf857e0b0c4c28fdb002a) (ReplayFast.packedGroup 6 0x33ce77b89cc977b10fc5de467f8cde19fc2524ced87d210f4212403d807a39641e88e64801b23e4006881699cb03ec6934ce39816128a661ca0506910be639b82f89967033c0d34837887e20da3a3c6910e8d156e220855a89171a342454c778d1650f2637c3b71fd131a61009154919b0ecc4664a6581d22992631c76d18dd308609f8c628ab31a7c2ac4a3388b628ca322c5e10c89306e10093f8963f11d458f429f8b960a7a494cb5112512ffe346923294031d4c60d406f8ee201ba02fc0d500bd20de06c883691a31e34500476b9842132c5ff46bf8d7e2a42060cdbb1b1e0304007408f811e330a36ec76b11a231a43b5815d0db650242b3845d19c61b72634c76b184f057405f476b8b424f849b3907919ca42bc3b586db184e1b6ca458cb3282616e46348c82984f11842d591d48ed733ec2d08bf10ed633d414087890ee60e6a3b5cc2719da33d40ab940919f633cc2d086db0ed633f463b85df0bc24a9ca6e928e99fb1e241cd4c27a9b233cc2d58cf502ae50243c48cfb0a660e6c63b8aa5184e345267dccf319ea055c5b584a299eb33e46798ce50db642bc6058cf499f316849f04cf5a9161b72679c5ab0db6348a676c0e320f133a607884f8997f4d9c6918c008dbb32fc28e86dc8c0f00fc3038e64987b039c61e4ce782b6159a672c6db19c716b43e5476b8ed61f2a36eceb90dba39aa513c089144d331e6cf918b1aed0d962dc83649987330c7894c0ba15e117466394c897071b5c5c193f295df2bbc6054ce19efe3e1c3314cdd8d164e6a66dd1fb0dc53366344868f1495335e8d890a91da5302e6058c0494cb29948f34cd5958215fc55a4cd381a6037c6d44cd181aa028259ecb3d1495236646c83a6999f1a2c3468aae999b378c28e8eb2999305742af46dd8dba3aca663c4a30d5642bc2538475081d33169368a3f072e2a6a661c6af04ce1a12068c0d11cf1181e70383d11cb1034672386071cdd002e068800a997f32fc6e946a98d521e72660c59b05c132fe6f486dd1bc532f66e9851d1cd532e6137861093f727ec73c429385860a4a659cf1f1c0d02be23986ab094d002e09d800a811b02340574c2785860b241ed8c26990f16e4a44477f9c121dfc6434cb1a35e2ada657c66d0cf61282654c42114a60e4c5424ca385de0ca21a3d27321720d1a635c04518d5328603f8ca08ac701e403a8562994301ec2b14b5d872a2a6a112c22516b930760ae92b50ac92fee13182730d092f965f28c1d17ca132c5fd4c01a76a02b2338c67121b92cde3358b3695df18cc3158c00956f1b6c5774aa58db62a9455b84cf153d2bbe57792b2993f115c21b426584ca435264ac78b282e52cc64a8f408eff0f6c1e98e7e8efb1df4386877e86570bbc1954c9d85ea24a263cc47b098931be1dd9124961b0b241618b0c97cf2f9c5744c6798de31e4633474b8e96188264cd27b036e3262635c04918d5326e8dd81f6940f19cc5034c93808a324a64cc5e50e7532561f984309927011c0218d98992320cc0e44c8f809e085c0404b5d80962d72646cdf91afe258c7354c89809e0202643ce5507a2397a190c45b06411b9e23285648dcb1b9c32a86e4990716e47394c7f8d161cfc643432181da0c823a3d0670e8e40a263dc6d324e931a674683db1c450ac609f8c68812b090c04a82b098db16e42db8ebc967b18cc3128b3c98d7010c6cd4c69828604dc6f54c638272051c6df432186424d72002c0490009317e144828d1b2131763b682ef068d313635094e89897115c29c81510ac9310640893168b9f173c3824c3b8a42064261cc66d0cf612920c8c4af273a47bc0c844c981b21f5c3f387fb0fe64dcc26480a0862f073c18b873a986f09ac84146438ea61a94321902293ff0bcc4ff4be79602134c2678be68edf1dbc2a44c2fa28229c41c48a3c80170a2c0054c279b02003c6d54c17827a0ad2608cc110926123c6c44c119d6612546c54c0d9b5212bc7374bef8416083c7174be38f0e08cc35c9455297d0c5618a8f2a87230e4411786991afa0daa0d4c1a905b5276e0b589da97c3073c2f0877123412f564f18f808ca70e7c7c5415982b203c432940718e6e01c25e4c6d321f9156e09e85230ab5004e0258012978f087413482e4978706d40ee48bb81f6112ca9a88ba9783084c019814123692ef6257939d23de108a5ddc0ed08b64dfa083c463020d2ece2228f1509a92eae073804b02ba194a27ac0f30dfa118c27a4ba783663d3c027845f0bee3cf413689e326c91d6e3a283550eb52e967fc83df173f04e40a3852696e31b5ca7d4b67833e031c2d84b5d81ca02025aace0d1d1e16ec7464b51809a013c1a24b458c4648625a1c04f043602023a6c74d0ea22e9a55bc4d309922af2552cae7154a132c55b48d78732235c770401980322ecc2678bae96771d74a844b358c465422591c2e9070e0daa58dc2b90d25040e5b081cf00f6087c081832880e70ba40394b138e864ef2193c741111e23042f68779037a0d4419348d3994e234c901448b8d6a08bc16483b1071241c4438917f11e6122a572c75115ab0ba468d4a6d80fa4362533c2e9142524160f389048da307ec3684a49897216c251cc74d0ea22e9251ac223043e09ea519c49d081528c601880d70fd122ee09e855b1176009a516c38123d21cdc17d8a08945350dc4984a2781f6)) (q (ReplayFast.packedGroup 6 0x1b8c04e8467293530e611983b522fd30a688e89f0983f319c63e429384660ebc14946d18ee21b42603c59928251b4663d86d08a573b142958c069833107c4e947518f0e0ba43a88f0898171d748934a1f9e6e10da17fc8c10e8a1a2431982ff142521861d78a1e877b1d14913416b82d620c41de8861188915660de855890c330cc430452b824a14aa5fcc39d0b2d2fd6597834e93b711cc4ed4861890612044304bed93ce5172430c86100592f7e3a4925c978b13fc5e24bd383ce0d448094bcf8c5631fa484c73f0d161ad4484482d89fe20b25e6c241209d2f163a88ad497871b34169944c97630e7c7d7436d87620db43d74baf92b63a4a5ccc47726592e5e61082b11b812e5611194609727000c1fd8c3896f727bc2ba43c996f6384c70c83c91c1506d60da90f8971b116c8614b8b89ba1b2c9b892c29703117c5a145058a0a2d8c70c83db1cc1286607986fd14312dfe33986790e090f368988e5d079a39920f4c0f925de07a2410ca271042457a5bdcb7b1d220f4473d4b7b879a0f5c7404b6d8cc2242a4e0c63313812d662a68ace8e5f03b4a0190c50e5d2326281846d11912d269398bc328352ce69e48f1296631aaca5a4b2d8e424f0a58ed4631c0616d47024aeb81da464a573c07929a50be617c85b50b6e385a533c4431d7529760e791a093cb31b471085b51c49234e35988d291a33124188470ba9ce49c22b9cc411045152e36688d089ef15543a1851e85f33a9c2dc8e1882d31d7452e877880fb01f4392866d0f4a4f8403e81691fc907466b685b719e102c635a84f70add01f6a0981d100fa02c42a584f084a315dc53c40b183a21e2403e870b0d3e49bc9228729250616c417c85730d9602c44f28bdf238a15740ca908706220ecc2db825093cb1a7c93787a3250615740ca8b9b24ce078c4f28e131b8238041848c0a93cb302c67d83930b062902385c9e500f909469338d751c1e078c1288dfe8a9719cc7b2407d83a201f42a5870b0aee2f4a385c54b0aee2f142a6932325062f345bd8a67163a070c1c98e391c261c2c7f18b3894cf2dec3b292830d5a13c45e79507121642ec76593ad1691152e2a5857714ce0e1c1c48b9917ee2cc2533c5b11916160c5fc86ab09ba13c22a5d2830a961aac3d284f10e421cf40e7857714ce0ec43b287ad125e24b446084ff15aa2e5c5c98b5b1f8a189c5ca454ba64615dc2a54ad585d20e1c5ac454b8b06152a533cb8d06ce30a22a5cbf506ce2e0214dc78714cd01f614d8a9d053601f456a86ab1de23e2c2788bdf29aa152a56ac29b1523160c558407d953a3ebc5ef86ad09e21e8c3938bf700fa3bc4a3e854b99f6384a03ecbdf0a960e1c2d28e1319f6322c0ca86ff00fa15d459c91ad043e0d822a5c58317150a6e14d854b1522155c51d4a918536152c92281cf0b4a2b9a2a5c3b10a9628ec3558ef1039e13c46178cfe8a970ec4922873d039e16945488aeb070e0d9c5f68b2d0a963062548ca9125b60ec456a429b9f5e1ab4278829b0aad2b9e573858317612b9e573858316f12b9e2c1876517722ebc9d7950685373ebc39e8bf707622b9c7788cff070e29dc3b283b11506153414d8e1895cf2fdc5738aeb06ce160c5f64aeb8b062dfa573c3b11f5e1cf45fb8a911a360ba496d4a91870e4b6a278c7cb0f450a6e1eb83cd16da1dea0e8d3e113ca0a6c0e893e115d613c45d68a9107622b9c4968ac70eca169460f8f7c95cf1f6c573867f8e921882278c67f15210f6634586b5187d0a6e9f089e503a21f2462f8cc503a21f2462f93e105360e2c35f429b99f2169427886af08ee1e3414d8e270a9a2b4214dccfd07b2338c14d91b2999b1a6461f41d183a2504a1c8cee90fb60e420e8d3e113ca0742272c4eb09ca02020e8c1d10f8e331462f407d80fa516a59cc5b71671322e66685b70b723a620e8d3e103a227960b789e483a307446454cff98be383c67dc5b70b723a4474c83d30dfe396a516c3d71d1d07464ea93e10f8e33fc0e846f189ba4f5467d8edc83a311dc351878d1de608e439c872d0a1a142c33c8a2d03a233e401686f121e133fe5e887c727c204bc0ca8cfd1c360ec41d98a5899fb16dc1e68eac99f719e4131944c99f351bc71385b51c4507460e88b60945b240435f42f98b621e3c11d86a305f228b40ca90ca99eb11b4462912099c7381c2db8e76999b384c2da8e1099171f1c62fce9f0b6e385233fc38b15d512ae33f84ab2919302e539857914f12fa62bb8adc97cb0ecc83093ac940f317c6e6828b1b29091e3508683048e281c25484eb1e2512560018495091e322a5a6c75d07620ba48ef8ed2964305747ef471f8ee61c7a36ec6a10db9102635084088ed70ebca0846dd89561c1a2d4c3b107662d322a5c6c10d3608bc90b917d10ea1c5484c4019803216b436d87cb25322f5a00cc0190b52006467c878919ea1b7436d854b0f962fa43b590af04de47c4a648c1115622a9ca978aac803316b42998cf90f1233d436e82b90db60e6c590826f073e2f943e5801897cf0ecc6964019a15e302c00c8ccc97cb1f2c6714b218db62fa436e428d8d12490200cc6db17ce0a3400c8b2117c91ff69d287fd13992fa632593671fda159a3b5d11d2802159a146c28d0ed6133c5f4429b85360a9c3424cf58db61b7423085ab25090a36269876a8513392c144828d1b45) (ReplayFast.packedGroup 6 0x2e5a13cc00304f129760018d18862f000c18b46f180061bc2385c0030e15287e0018bfa8e5f000c3974a0b80062972047c003011d28260018dce84cb000c13249c5800652324cac003193925ee0018bd4812b000c04a493980062e9a081c003020524a6001892884db000c136431380060c4a186c00306190e6e001839a9237000c8bb4917800630b2467c003141522ae0018b6090e3000c504486f80063ed239dc003188904be001812e812f000c04b473780063ca239ac00323e11cc60018f268e57000c5b744e9800613a2392c00327ed1c7e00193d48e03000c4e244b7800612da14ec00305390436001810c8def000c37b41098006042237ec00323ed1a5e00191c2857f000c15f468580063d4a2a1c0030a8514b6001852c8cfb000c799467b80061a1233ac0030e7519b63d48fe70eca2b2a30cc8ab275117a634c869714811786177834a8bbf233c3af86b317f917563ae91648b9f1ad43608abc8b9b2d44661459f870e3432264c6c318711256361861888233b0c50f437597161c22123c23b048d01be1e1806e86671bf461442a5871621ba14fc1350e3d0a061c38b4c814b1ae4052425f871221c20dac25f0369074602184c88397051c49c411188b225ea037c23700dd02961d78f5c8007072c00181850149000e00181d10396029433a866d0b9e1c02001c1cb0222029400183fb0cf619b439282810f4a46dc0c291cb0952125400c8aaa8503044420880a483a3044496681cb8222029433a85df0cda17848e4928b0c9e0a040e58093195a1c120e5c111014a2c9c08880a52392177c2f0928b0c9e07440e58cb48503044405284112392177c2f0928b0c9e0a043e5829f03a229b46b48d650b6a504a14fc00307f632bc19985af23a9072e28e800282230444052800307f632bc2e885cd0395044605281110b920a02088cd4d014b0444618811100ce01ac052856714f5044600183fb053e32bc0888461014a4c240018ee500060fec14f8caf022211840529309054a188c00183fb053e32bc19980ed02221184052872b0e6a19f439b87310bbe19b439290e10ace05740a883750f4a0ca49f08c991fca452448d43758222000c1fd829f195e1184052856702ba0a941ba93e105024a6437f851d18e50dd6170800307f632bc311833301da19d433d8fe527922ce42cf859d29ea32fc2ea87c71fed0a9600183fb053e32bc0888461014a4c2400190e118e2147465a429f814a074408880a505c24d9c8708c7119de078c6b284612976159c2ce815d17e20a0414f92a683c716e4a094111814a000c1fd85df0cda1c94088941306ea0ccc2c285770a2e29ec9488fe5054a1e940f185e915ad0a962ef85e118a60a943138c4686eb029408881d1a826160c1ba8aac822304440528cef1a9e504a088c0a500060fec48b8caf02220744a094917814a2654088828103a2245a4cac0a52582504a052c0a50502171405282810b82000c05285e10bbe1c946208649132a145c6b4499580060fec6578aef0a2e2fca052c9950b7e0292577c5e10bbe2bbc6018ca7181126565a986750cda02942e0870100060fec6578c1f132a2f5a60fc0a50b822d4c00183fb195e3f942c585631aae464c6b7849506e92d4e05286750bc2177c324866d16a64e525f9c48f1ac5029605285c5196d26562ef85e1183e26542c4857f17e532de00183fb195e54e20e5cd53000502962e981cb0b22165465b91b91ab2177c2f086492532029416b4d5989ce0aa26abd51d160d27ce079846113e532de00183fb196d35561d88a989aa7145c6b64d4d8cf61cd49d882a894f7353400145e58b0a29ea0f1c5df0bca09d419281e29a9f16dc6b44d4d8a2e3ce262dd0010f5930c600e806702392cde7a28179068a1dc461845418a8218a2379c76d1e8919c637586f284f746e40cf41e1966e09ec3388f7303c12fd65fa83489143316c4504d4b9d3e16d474d4d47a4b61e7269ec6c70c9d34dea678b989a5f1dcc1a54d2d8eba48ac3bd4d2b840e001246cc73913d634747de47a191b21e82661c7731985286e50d8c149a4b08ec8624191832239ca144c2891cca391c1478da884ff527c27386c70dba09fa0c8ce6f1b5239ac0c88df88dbb19cc825427f8e121a8c36e938f04fd348e2da85b91c1534760dc94b8982b184c60a4d198dda1cba610cf79081d2e5e3c79494972730845c9427984ce09e43424b9385622e5c09e8dbc8957039c79244338b7622ea0e2c06d086611547a884ab038a2e4a68ac45509f12c9e336867b00062c9c1fd90da9a27070c34a825a882f019420b4d1186aa1d745f2416b82de05aa686c75d06aa0ba41d88b17237d342e7668c7c9a1301a4033836116a1341e35589da9a070ecc63e8ecd224d29b653693e8874b1d9c1d24b9b8d5613c2090cb9b024214347794bed82de2fb230cc3b50c325042680c849121933fe3c186c304563ea267ec0c7295d33ee7f58195222d31ee11d8c7a8163140c058443987ea10e2678d0b7094211e479d80791e25338e1dc93ce9917166ca094c7f85e614aa5becf9b05ba399225ac6bd083e228c47084b516fa309263ec3b31fa931ee1c28f6498db2cfc0fa82691dfa0ab259ac8c11669319e1d18f8a98bf1a3c16485151ca2188c4dc4b11845e08cc5884c418d3e4a325e2c765076252ac5e2892c919f233c7714c3fa43e))) (q (q (ReplayFast.packedGroup 6 0x7fc03b91931bf214ec09c813f14c637c229dc0dd006a011c3eb87fb273a14ea1f3ce59091e381c0468e7307ce087c717803503fe089c2ad837500ee01fc03d87331c8e011c27dc0dd0fd220a41b243e7831604e40a38634811b3964113855b06ea123c703821f1c5e00d403b807f00f61ccc723804703fe062c1f68e6b13f6023494f91d5090e127c36d94cd11ce1b346988da9019e13ec8ae841107ce100c28b883b1cee1f8c29c81391be113ee73c8e6f01a20fa431e88e30805023672c821f044e156c1f689fb1cd60dd42478e071cf201dc03f807b0e66391c0c584ad011a13ec243863b1cde0fa4449934e8c7739642ad83ed00ee062c2478e071e4a0236256821f044e39ac1ba8e2f006a01dc03f807b0e66391c0238e7903fe062c83786cb2562023431d91291bf236a48af87ff11061f9c9a78139028e39bc31acdf1189639da1f6c18b17764aac365891a86eb39e40c5844d0892110c7398e6b1cde2eec95583ed06e9156e72c848f1c0e087c717803500ee01fc03d87331c8e011c1138e791afe156c31a819b032a06746f88df91b5220dc226844f0892110c7398e771cd639bc298824a906f03540ff807700fe062c3eb91eb00be1fec739848726e612b427946359c0e04e419a8df08ab7123c7038d7f043e38bc03b807f00f61ccc72381af03fe39942ad8da90c6a06646f8463583fe01dc03f807b0e66089c10f8e2f1c8e06bc2478e071afe39942ad8da901aa39e409c86351cee4cec40b91630fef064c6fc463580fe01ec0c585668ab70354723808526ae1ffc41f91f4891f4a2c0c5c48f031639dc0a1855b1ba5062e24785c31c0e051472c818b1be204fc6e98d1f09b30cf41cd403d807a381a247c8371c0e14b45358e770b7e20dc7038a6b1cee062c6f885b31ce603741b285351046209441487fb1076225c5b284ad033606647328da9181a4c949b790b7050e0a3c01583e71cd6391c24787f7088a100c60a84d90c6a39e25b2c8371c0e39cc1b288230ff603740c58df122be297a535c18b1be21464531d1b91ba522f62318b42906f062c0c18df08fa3084c002463b81aa033c6bf91291b51156e531818b8ab6062a2bac573034d156e2e38e730ab6061c669455b8b66171c0be85c31cee15d46e98a6b0a2e39ac739844b02a637e43e88e6f0b2a2d945508b6f1afe00c40438837014236a43f987f90096038c45e93ff1132156c0ff84d90c763e8473c4b6f82a603a409181bf093644149e282d696cb121c2498a651afd1f462e3817d0b8639dc28b8e6b1ce6114c1f68e77089637e42d9859527024cd421884871b5212b43e84a6b9ce6148c7378df9030e36a45358487091e2022535c5231cde148422587d1095a42dc52dc5171cd50fce01283f3180121fe99590b71b52334c9d04809a70239aa2bac5190b8639da0c5ce070aea16fc4048e771cd616540c548098b7e145c73b45759c0e14b47038e7301ba16cc99c453ba6da36a20c5c45b031635fc24e803d049639bc2918aa10b1215f486193e310fe15d48578c2a8317062c296c03d1bf1062e0a385b701aa069c28b8e6b1046204401880871eaa121c0c58df101f64ddc8d285211cde092e25c90b68317296c0a381a710461fec413819b1cca06642a38da9258a4d5c72383391cb24f4c5f791711cf100f60c78df114d6062c6418ba70b6600f40ae8d1f039e0bbc296824a831700f45ea803d16de04fc5d3803d02ba2e5c29d818b1be226344048825034e32845b2453b839e347c29083eb1be214bc29d82ef0ce92f5697e8dd2974f063c6f88e770b6e051c5cb803d032a064c6d480cf034e2094404898d1ba602441e64b6581ba033c73980131b51062e19a833903162d947324b9785fa00f45b7c1951cca29ac6f8833903162d967238da916930ab4147801094d700f47958dd3262e374c09f803d1022208c1b285191ce639dc0ae84610b7e159a531d1b91be100f60ca803c94c3465c01593f08987112c21f84451cee39bc73584c30a6242da52fc1991b51296e22384411cd639bc1f691949237347c076849d1235250e1c98421150907462bf896e8087021402180d50062074496246318dae1b4c7a843df92860d641ef4419883218c48a64a59a19a54222e5c4610b96159a4d3c48b134d295e1c5867e94031a3c164884d119628024d3c6b50d1e0e24117825f059243444d383dd0dc60f84105844d028a017a50ecb4924e6087498349458e7e1d745b249419dd21f6c50e876a8c9f4884273949f0ea626f40e687090d8e4e2c22f80250c9e01dc78949118eba446c8a38fb28c731b1c81b86390e0520b634f878924423e2ca4f8753122e26f23b3c5d90ece20b448846698bae18cc3344011a4a2298c927922914c229645c58a6f076249445319215128a250452b82fd039e0c3452f87650f5a24bc4968935116222d477487df14d6296c23b86ab14762fdc1c2921306d61c7417582ed174a1584781854d23c2049c28f881707f60fa425084a9002203b40418f1294d749445b74a5794ae2e2c5378a5906ce29aa5c5d25114c6169c92f4b6f8b06298a5b0c56b13992d1e3b28f8d0a062d1a5a9c6b71f4d2d4645280b0969b0d546964b3988da02c2593c5d515a61d845844a01934e06f4500467d8d4619f2577c623235e2b6253dd001250119c60998a8a8007000c3384a6d8006) (ReplayFast.packedGroup 6 0x35c401880bd1b2e23e418288171b5e09a400080d71462001421e8dbb27e236d203dc2fd00f502f617e8f3e816b01346ce80511b6e148c046cdb90a420c7203dc067003a49fa01ec2e3000100e6023909c802723ac64f400d817a1fca000c00d1c0e14b403d8da9007a39cc073800d1c0e004c6bf80d50062063480a80011cee02d46f88139008a062c07d8587090e12ec7378441234a205c3f4819d097a4f641e68c5908b639e4735851b0072081c6e98e2f011a391a01ec013031a40540008e77016a37c403d8da9001a381c0c5803d1bf2323421985210a464cac737401380f636a40098521000239dc05a8df10a4639bc9958a5a8027004c40c889b000239dc0068e07016a37c409c818b007a37e42198e7307da39ac22385b7000d06364098013801a381c05a8df100f636a402187f680030c8c0068e071906003403d8da90002004c0ae860700f606746d440d190aa339205ac07b14bd00f6006803c80f70034703852d0316003470380b500f637c4068807f8272033c1e38043056a204c256807e81a3003403d8df11c0e04e4067852106e902d6068815f016a003413d40d181a237c403dc07b033600347328607051e0ce472340d1801a381c06888231022010a068cdd301f20034703813f0112033c0d380d1103e15dc0b240d1801a381c05ec815008501ee0068e07139e1ffc40a807b008637c2046c32524e6092413a930d1afd01ee03d800d011a0ce4303408d868201ee05a801107860ab2021c13922c500360c381891b5239940068b491c8d00360068043017a39da006c07b050e00340c18df102fa37e407d81871b52023473b813d0a4639bc22a8e7319a64e42046c079031641e203dc1871b5205f46fc8001008639dc04681fd0c0602f4230845d08ae01ea05ec00d0a42062c8e0408d808639dc0068521030637c40be8df901f6061c6d48045031600ac0d681b31c5e00d40fc950d1cde4704044846108ba39cc735939d07d240aa03dce6f1ce639ac1f48bbc808705f46fc81831be203ec09e8285001a14840c18df10a4639bc09e817d1bf2061c6d480010316200403d91c901f6062402189df024e204c03fc81d0b6215a4513407b9b5212b425c915f19a639ca021c02b03f210d2006c17d1bf2061c6d48089030637c407d81891cca003473b8027102e20040218e7319a64e749ab9325017a39bc7238287095a01ec03f8a1b02fa37e40c18df101f6003473b8027102e20040c38da9008639cc66981891cca0224992828700f616b40c588bb017a133c38481330b522c1203fc459085239e410a933b1c5d01ee0be8df9030637c407d800d1cee009c0c580431ce6061c6d488171002022466980bd095a062473293571c8e4e74737887f2392347c218843707ea185c5058b871c39010e00680431ced00360be81891cca061c6d480010316056c03d800d01e202046448e47055a0a3c4e589c30b4215dc4e3400d82b600040c5800d141a14c4782400d830e39cc66981831be205f46d4818b1cde0644068843f001a22a46e9407b88c2117422b81908087062c04985191ba500060c5807700f606ac29d80011bf205ec01e4001831a0234021800100ee01fc0c58197093e0c8c2db8e7709723c9429888e7086d0c8e0c59412832f00040c594131ce6062c2dd8e770a62474a01dc08b093212ac395803a811b02341a88197091e0f9a0cbc18d1b52151c6bf8043090e000404681ff00f601dc0c5814523163d5402f84ad099a39cc68a86a111ce3d447358449088e39e44ce8e7680870004046807700fe062c0cb85471b52123c02184b909e5010e70380cf028a07fc03d807700fe39cc1918043015a0d3401084ad22be1ffc3f38033023a374a021ce07008635fa1a6ce07016602b401284310a420d342a28df0869b033c07d8d27102e0f5c1a68e5d04ea38ba191c4451011065e03d80770316065c0d58e06832f00040c584bb1ce64db46bf81ff033237c426191ea800300040c6c48f1c0d00062ad8df9031a39bc046835103fe01ec03b807f034200046bf83231b52102c739843f23d6065c6f8440b80fe01dc03d81ff011a39bc0c6855b1bf200046bf83231b52062c9ec432381aa00c40a2840b064639ca205c43f00850c8e024818b09e612b48af87ff0fce11bc2ff4001831a0c8c6f8800100ee01fc0c580b3015a2fc4012910508163c1c65e4323824a02340a2855b1bf20634737936d064636a2000c08d028a156c6fc818d1cde01240ff807f031615a42d2929f1ce6320c21f80dd06ca4b14411881b0001156e2ad817d1c0d17fe21e8e7716d639aa2adc195034214ee04683510c0d0636737808d06a214ec0c1855b1bf20634303455b8306381c0468145090e0d440ff855b0bfe16dc64193591ced17fe0c18e071eaa069c6bf88230ff617fc73583ed1ce64e7452f45ff809200dc21e92c48ab7060c70380cf1b52065e0cb86068a7739bc247808d06a237c409d8e07007a37e41918da907cf067430343239be2033c1918375a30e15dc9bb43239be2062c290852323a639da068c187181902360ff807b00ee01fc72c8733043e089c2478e070ab60dd404683e71cde14ec0688e7301ba38bc01a8e47008e062c64192c50272051c09f8df11cee374c07f88a9064627ec0e685ff0c3a315229dce73044e0dd410f8e2f00ee01fc03d87331c8e)) (q (ReplayFast.packedGroup 6 0x441d9952105f214c48d982c30b6e39820e9c18f0b421ab4243818d0db613c42b8806b0c361cdc483816d00562c7c1fc840503a61ca481d41d38f1219d41a787970c1e097c55b8ec082db05b41a6836918d901ae36d8487031a2fdc356826108ee13c41e1819d032a026c779806b0a1a142c33c86d9005a50bc13a81d309524cf44dd4261890e0b3c5fb940f075a54844968ee9282615dc13083c300210a9e36c82a705460d12167c18d059d0ef62bb8ae0859f152c2a3839f153a1e1c1d08a8705d22c2429686db059e0264a76858b215e1ca45708af70a02175c31983bd0ebe13b457f454b8a8e0e7c54e878707422a1c1748b0906aa14b456186db28261f2c26782cf2a6a00647478ebf256a4ae427c45478db62e6c04c8f8a859f2c243a18ac30c362b4c57f8a370ecd06363c485150e6a0634167940f0a590b3e2cc86db0f96441212fc25f28250636a07818d0a29098653c8a8f25ce23ea0c6c6b50b321e2439a86db0f96441400894130766063429d892f125a230477485470e8654d450a8b4d14fd063635687891e621cd400891050db60b0c000826126c650047a58f111fbe159c0c6825f059d151e541934b153114ee9408fb915f514c6a8089348a5b29bc54e8b09298a2a1a28ac51517ee29ca28ad40f15622ab41b38a888a1f2ed41b38b8489e71d7488d840da28e2c4a16ac77314150b3e7138a2d1d3d035e1c280d680371ad400d41c18e821d741d8838705d20d542cf8281285a032458b82d5028e21e448581c107ba542406d8637059d0aae155840c89db04d459444e58d160e2c1d782c309ca21ec47a83e10b7252fa272c38b12810f5636e815917450c2e345873f22da107c46e88df0bbe1f6c47b862107aa394216ac2e907620e1c16a830a899b1c4438683892439130e31184bfa35e004225dc139202e04aa247c39f189112367658bdc88ff0eb4a71447b80ce1a5a002c00517d911be00289f282b300140ac4455800a31e2219c00511b10cce0028332886300145bd4429800a152a20bc0051da101f6002807c881f0014a33440d800a2652205c00512f5016e002805a80e3001403843f1800a27721f6c0050d4d0f9e002840c83ab00140ea43c5800a233a1bac00510e105ce002817286d300145024361800a17ea1a6c00514050a9600289fe848f00144fb4239800a13b20e8c00513e106b60028fa082eb00144f64109800a27aa040c00513d101fe00289e680d7001411c4069800a11ea033c00513c501960028f42805b00140164051800a0202027c00524ca1e2c3dc87b30e021a844f785ad1f361ef40e786c9009e3d1c028948e809f001438082f1039e0914120824707e2143c342810906be0d745fa84e5009e01e483d913d081d0146536810d07ed013e69291dc809b0f446f6404ba51647243284041873e0e0201ec6b519b5007635581ac803741c44798514800b001400d83b912a1006e00d803d133200741c38389129a46ac49f401d800a00741e389a0803b264400d803d1332019c034875d003a0d441b081cf0082004448c8faf127d01061e18004803b001400e83c3128d00763ae801b00ce0074064894d023a328a00dc005075a00f44cc8065009e01040268069070a006c4a883c70786268400886c3046626443ae91830f5603249d68b8f06de211c479894d126224bc496871d05ce0e8442988b51dd224fc16d82bd1fe202d448c8c7d000226241a887c31a5e25dc03f90e712cd006e1dc800583a2254401e89990f12019c028801d003601ac4c8800512ee105c63081750b4e16842d285711342259c2b2895f076234242a88be11d46107c4c0400583a2007400d80050c163182002c1d112a20144025859b0b8e17242cc89a112be0ec47528ea9095e00120e8c03d13324f3c684403d869a057c01e895102de074201ec03d054a26821a6c03d13420d344c486b50d16013c025804d06d225441c583b11366251c1e184bf055a0d4458d4369807a26843c883b9225e52746308f9b00220684466893e869b0d342c881d0869b25dc1ba895f069a0da21bacfd90b4a25642bc896e86d3259c4bb803d13420da44c08fe7125e22d43b183c4869b16841a6436980a2013c363915a807b00f44c4848d12ee169c1a6c57b12dd00f64c8873f240e26043af862b00d21b6c03586510d661a2c032804f009601341a6801105c60b0c01e837324820da43da894d06a217821a6c9910e7e481c4c0862b264224fc359804f00961b5411b90ff056e0ae41df8bcf0716254201ec6db00ca01a414382c300790c963608ccc86471adc92b431d857a293a18bc2c300210c162808750856b29649a542858b0a504a13dc4d308d62f8a12fd53516b107f635b8469099612ca0eec9730ce9030e35984cf018611fa0d6c6b50d1e0b2411790710712097c4798c3e835723fc5c541978d8e06463e1882c831b3edc8868ae71685062e16e800081af08ac50040bd83ce243a05ac6b50762269c7ca408d88d602c203dc5f7130a0c5a002c0051b5a019c034807b05fa0d8203dc07b1862365a03dc04d1b3a26344038811026e03dc0288db7234e02340944005809a367405a800518620fac6cb401f87aa0002002c067003a007c03482fd00f636840ee800504ea36bc182927c800b01a417e801f00f636840ee80b5009e01346d182051b3a04ec0288db70a8e) (q (ReplayFast.packedGroup 6 0xec55041178baa247a083cbf7148900669cf8ace801f041c56588cb0d6a1e9c2d981610c46189456490231e3a003c5508019148a045c0978f7a82c3232c47086b50f4e16cc90c88f11542105400c8a450d1e045c36f812f9566131c2398b70820f232c08391af168a2a8208bc6b5099e3dea083c8cb020e291434781170b4a2acca3c91ae822f228c35a8ac50da23b14559841524a9041e3d3803a801f232c35a868d09a63dec5228237292e291435688cb09a61a34451889f050e1ad4565942715921d4c2bc8ac50b4a2acc23481fd001e2ffa039c07315ee01c45708107000a2a72083c07315ee01c45708b09150e0d543c486a105d20e1c08b8a55020e235c1fd8b98822f01cc57b807115c22a1c5848117025e1b1c57f8bcb00221d7c15a4117822e2fdc543411785fa01cc57b8b090f86045c0388b270b422b8208bc35505fa01c45898ae1121a04bc2748ee900224d2c54e410786aa295452e870b072652f457f86c70e0a188c9068719136901ce3c4928300e61f0c9418aed0f121a8408b8161033e15dc57094b508ee13ac08382651ef1067e3c4827504f2126ca634161a5061bb437491c704ea3de208bc7c325060e145438b0906aa29541d181170d8e1b3437686e9238e2bfc1888f79013a1d7c15e81bd04a6340458941178f864a0c1d181170e62484208bc7c325062bb41bb807f077901ce35086cb09ba1c7c88f8c4d04ce245c9a6907d136e16ac89e93890e0901c60b08a9d150e01c428085e70e9a07142eb8b0900e6295408b819f02c506c63f6890b1625067e1c384e70f86065c5e18aff00221d7c1d7875080e72c244cf899b090e070c34a80731681058608b81610132058e2bb941282c32c2403881c502c254d4a078a8716120d542f38a55038652f457f81f303ca38dc7af8e4282c32a1c58483550bce194c416819714aa193c3668bcb03863f8c8858fdf0dd638d2038c071150e06c40b08b05161646c449288cb153a0c44a1f8b0882c32a1c0e28b0500762c1458489ab14a901c6038811702c22a1c624839f160a2bfc5d48a5480e3071408b86ab02c2276c12087890da601c433d8475076e07ec7de942082c306c454e41178afe2c2a08ac78508da2d4a039c0730fc208bc1c382e90a02175c3c282c5058e07bc46b839907fe0ff442e8857022a213477f87ed022e344c1b881d3033e05843f9883f02c61f520f7c2c7058a01cc34a83cf06a6485c08a887307fe4f1a0d8c1c50ad22a1c5828ca5036200ec52a41b18fc201cc5d480110c4652620b1c1ef0fd50456117838d05d2070c34a85010e9e1f9c3eb87f3105e074c08a81f904b6212c423888f05363bfc1b881630fc207bc2f881b107fa1f3a0f7c60503dd07e60cf80a083a708bc1c682e903861a543a789af061e058c050419f871a021c0cf41c58afa2ac20cfc22f05d226bc1b88873205a1474770418b947a0d54528416d94f2291c3328adc821f54544bf410d94e629043328aac82130af452a40a9873a0bc4193409b973a2a5204bc71d0a4d010636d82c9031500ee00c8595003216445fb8487059e0634593803b12aa01045418abf159e2f1454c4041a5060e1435a87a9125a3ba449788c11262238442986ad00820d9c53a8a77076245b453f87710c36004411982c3014a144c5e9869280832554538875b151900ee35a87a9125a3e8c49789310f0600ec5418add157e2bcc567850108da284c4278bc50ade0b9c1148a9902be0102035c26723b9019e1618a7a807700eca998a7c80771ad43d4892f118214443ad8ac8804729e41aa8adc80331b6c3568023003211dc3e58d468033008c243818d059e504c0358bf70b621dcc09a80190076061c04d901b114e0d240f3873905ee0bd44ba886d13f20db201dc487031a16c409a80190ee6008ca09806b0db62fdc3568789033e019c05480a71a6208dc04b81d3054e350c0558b3f0212097433a83c500760cbc8f68f5107e5025e09a8773114e0d2459682aa80cf01ac243818d004616c409a819f00321dcc16794130db6025c03388a70692079c407873912ea097455d84ab0809019e04b806b090e063401185b1026a067c00c877328261b6c5fb86ad0f12074c153810d04ba19d44ec84ab1ea20bdc03384a4821b04d43b98739069e203c68e8b2f018a10ca04bc06b090e063401185b1026a067c00c877328261b6c5fb86ad0f12025c0e982a7021a152439c8509069e07e40338926821b1ab43c484ab0a7a150c4ec82f7081d025e09a8773114e0d240fc873905ee097403389f9047a3d02011c06b1bde121c0c686ad0f1205f40b6806d0b62063c0c987730032008c45385cd06922cb405380970e7221b430a81c4804700643b9806b1bde008c243818d059e504c36d8bf70d5a09243c48f2b1726074c1c282a7021a2714087806704c212a44dd8bc90c620b4415680cb18d6079c1fc83b10ead0fe6a90893111c20db43068f35088618bc7858d850a3235ca1b6c57715b10a9e3cb894b2572345467c41d38db61ab4278401980d62fdc00c8faf214e2cb20b6c487059e057c0358def0db61ab4278838502da004477d8557207505b636d8487031a0b3c1fc818f0b421ab427883850ae211dc0be815f282601ac6f786b50c361cdc0e9816d20ee33249b38349054e13e4173836d15161016267877e87f31c8481d42618db6) (ReplayFast.packedGroup 6 0xec40fc41f38172006c311801d157e443429d40b9803a1a3c09985a115322b741c4822f08da487a00dc68f0592198c47a8fa311e63b2c0f9822b0172006c00e825d82662a6205cd0970d6a02e4120912f28ba057c56287a908da1c5a115c1f30d1e0b2433188f31d96006c0fc822b17b22aca115c6b50da219b20fcc5ab0ce107ce34782c90cc623cc7659107002107be0998a948387232c0e1401d83de00741c2825c803b07e4319875d04921ad40f9801100824eb4115825d1262280400e41f38c4632c40fc862b0c461d7434782c90d6a3de40de81f303fa3df4498884d119609541178c5e83e707e43118f790c5609241208949076e44bc8d7815f0266517450e81f315b22ce455d425d83f218cc941801c83f307e412486db0f4e1f14020862b0c4633140fe8945047b46bc57e41fda35e18a20fcc249047a07f44a181f8847b092436d87a70f8a0edc02041fd84921b6c3d387c50082510c1c281f984921b6c3d387c5008218ac311868f0d6a46bc9cd8afc83df1a3c1648663091a23ca0b0d1af155104be5f091af1d8a13b436883f5283d00760978a9309160074553412f8eba1a3c1648249025e0d441aa8a7d05e60e749e78ca302f20eb48dc8f3d19c20d2c3b88ab6825f1d7434782c90d6a04bc53e87450cca49040088623196104be3ae86b524de4f3c35583ad154e33847be8623156e24c449788cb1182399c55c910d11722b2208ac0dd190d000e65c86ab015611e401280eb04de431437b800318421282038caf700e22b82083c5b316ed017e00c8ad30b3600645698ac70b4e096a00cc12f148a02e456681070d3e2a3400c83b102c21f0c08a847d00be0044214815f21a221d449a8fb90da22b2a02fc019095a017a0f4c6c30021058656780b9159a041c34f8a8d12c225940b0879f1e22073c56481c114ed0586097810701722b341d1869f0cbd04be05c8acd151a041c00c84ad025d041e56882d70193164414240b982c229dc54680b900220e1c2ea80c881732b3c05c8a8d03e6041c53b874507620d544d1410782c202e60f781f91489006655980b90baa0064550810703cb0ec411783890bf100661d886c11efa24b477481cf0d3e4884563811517ee006423b8a4500224d7c21440b983fa29da02fc05f01722912097ccfd0172004208acac50aee2b1a05ccab30baa2b3c05c8bf714ed02e605c8ac70e8a1b0c1d98555169902e634f87c32082188c9d691472a11017e567805f022a2b1c2bb80b9158904560e78c4081731694559405f8cca29da00cca45003224c415e85b3148a1b0c3d3885300be1a6c34a8aa115921d4c08a82fd0766441c7f8892f125a24d405c88b11dd21f7c2bb8a3b26820e145678b27151a31f4488876b06de188c38e81e920460fec27b4115822a291202fca4500be045653b8665159d017e522885307661b0c819884d04b61e9c5938acf03ce0ecc0e785b3045625942c1891109e62a84311820706b228ec8479035070a2b2c54682591a06106402f836e81af2b3406b8ac7022a003c5694115959a035c56384cf0d8a04bc5228f7b11ee232c56788c1022a2854565412f850e079206bc0d70b362b4a06bcacd047a1e9c3628acf076651049408ac912624a0c46580d72a1604ba11ec7a707660a1c56682c300020b74256803b1542547c3468e670996359c4798ea9169e0ee454641fd86ce2b3a0f2c0110f4e2b3c0f281fd14ee073c1d0823d14762a8212dc577158908f600881fd14ee411c54682330f0e0b0c35c868d24a608f44798acb0bb22d7c13d8ab30b462b120fec7a703ca5314a728a8c83cb2b4456981fd151a079436d825b15a507960f287db11ea0044611823d1595096ea8788fe83fb2b440f2892311821cfc36d9047077629dc1aa8ee31596543c47541e58d1646c49a38a770716411c5464115924a291408a8ad1072e454a08aca450d9e045454681e5159d045656781fd022908f63678769002253144308a7717ee2b4208ac76d0022531453b82ef04660b0c124868f00821edc12d8acb10c208f4568871b0f7e0454563425b87121a3c3b683af058618ac728892b11fa079c3ef83dd078e517a0f2c6db2226096c5c581fd03ca1f3212dc59b0db6092414382dd04563304164868f158e045412f8d16822b16bc2d38ab3158a0c8c08a88f2847b0e241d7876b21ca21ca0fec68f03e608f47ca81fd11ea1c54389875f159631bc546822f11da16bc2d38ab308da2b1211ec6b70b5e2aca0fec8ff0f7e2b1c0f98f9511ee23047d941f9959e1ad42ea81f915a207cc00d8f95151a23dc4a788c12a1229da0f2c1e513fa2b420f2c1ef148a0b243478acf13a224944658e5103c907e6164868f13a224944658e5115964f3414a41ef959e123c56881ef15a60a540f9c6230c5646bc56541ef8e7e0efc7cd8a7723620d5449188c11dc607966378aca838724c400885d52759058608b8ad10d162a344d9801107b2291411b838b07621ad43a48a571f76249456588cb292d045e5468bf7148a122c00e8aa0801f045c49881610022003c2c28ad082c31e9c2d986db050e058454683b9038637bc52281d38f9601020e1c161151a0ee41438117125a1f6c3d385b30db62b443e491b105860ecc5be8a7682c305842728ad082c3045c49a87df125a3ba449888cb109a1ad43d38965058602d4929812f948a))))) (q (q (q (ReplayFast.packedGroup 6 0x46c78d82fd00ab072467b405380ae015402985dd0bb64d5c3e98d3301f605ec665414180ae01742ee85d902ee06040bf8ccb1a66325c04481411a0a07b42b593568283320419c83431a4205041cd8caa837b07b468241738ee20bdc33a40b5816a05cc0de86b703e21a342c48b0b160e028449888cb0dbe542c00886230c5608f20b9c0b5090e0aa405a848713aa163ca0940b5813a166c534409d816a06f40f88173013906ae00d8a50813b4a0c57985d716121e0c23486b70d1a10040d58497013a006c0508a5112621ab446588d50dc608a4a5641ab838622720b9c0b5037a07c453481ab0d6e1a3494181f303f21ca42ab801b014224c446594370dbe542c5258ab7002215f435690cb1ed61b4c0b98ad683f307cc94186b700360284514822a83e74a0c0f98faf00360ec48fc8a4a83e7073c0f941ab81323c4411640b594d206ac2c780b50afa2b7205ac1ab0b1e02d43a981bd290615f456b41ab816a06f40f881ab0ea607e4116d48315ed07e63a981cf003602840f989310aae232c1cf8297149507ce1d891f906ce29f20d5c0b50ea61cf40de86b703e21a3436d8af31612100405088d3126207e457d40b594d201061c281bd03e2010405a859b161102d623486b70d1a006c0508a5112621ab45d8889f1146232c54c950b1cce1b7c90f82cd0c4608d425f8ab717fe027c3f787fb017612ca020c385037a11a435b81f10d1a07cc02080a1099224c400888cb0dbe188c31580b517ee0d9c8d78a7e816b028449888cb003602d4526404188d21adc34680990f3a42bc356804114aa292c3ca81aa80831e1c020822f0cd223fc57b41f3837a07c411680990f3a1ab41188a9d03e628fa118c0990f3a1ab433590af08d20e741189505008223d47d1825515ee163c2c98f8315ae444456442559356444c54342318f3a1ab4335911314a908b635b868d0036028449888cb2a16399c36f80110572188c315822d147e17ac526422d976226e2115ca931762292a106c57903df291c00d8ae0837b2afc1068ac303de08342c48ac115862fdc0de8a74841b169c55a8579191507e646580b483a7074c8d841f18b12132c55f84cb158207c453a81f9037b1d7400d80a1148624bc42d88c12a12188c3198ab90ea6478c0de84e317622a2a0fcc4cb090e2a942cd8ac283e3132c5608487154a07c404c8ac3220a290c0f9c8ff008107c62658ac117ee07be00e8a4283a724740e1cecb0141045654f8c25155103165608c2515f902be1e186db0f4e031c2d280af23120ae408a904d03860ec406287350b321f246a841c38ada2a3a08ac473018b301c050893111961ad43d39253154614542bd8aae815f169400d8a47147e02bc2398a410af2301a057c3b10da2006c52680c70b561b5c050892d1dd21b6c3d38599282615e42bd8a4114a61aac3c4867b04522c8c51e81cf015e4fcc3d88f1d0c463cbc59e40af8b32031c36b83c3050e1cbc05787fd0f9636ca057c7cb1b0d028605082f30d6a441ca9087a900220eb47eb8a2081431ad405780a107621eba05ac6df297e130a050c01b147e02d41d683b3002208dc05080b98da607ec76284ed056e10b40628368816b4a0454c40af8d6a3e3402f40a1aa4200f67f386288037006c496803c803707cc00d8bd8807b1ad40fc401b807a1f6c860870f072e212450b90672362006c0f987650c46007434782c90d6a24c4497893511c2232c45a87df1ef602bc1d98011016a028405c8ff907c902e6164868f003a006c01e839703e61d9442487db2362419c50b89350fbe1ad449888cb1ef6188c47080af0766004405a80a1125e22d4860870f173d028605c8059041a084c12a825307ca08c424980a10fe20d9205cc44d022a0f941ad886310ce21a441987e911b607c4129822d039102d6a8a91af12fd02be1ee83e1042605144328364807b02e40f7822b021e2f64498892d109a232c77481d3007a265c05a8a9a807b504c34782c90eca00f42698bd912622134465892d1dd2095c26781c3098e0974355878908e61a3c1c280af013a0964a7e822900221b5c33d425da8261a3c1648765007a134c5ec8931109a232c4968ee904ae1aac36d87a709e1095e54489570169074e08782490db61e9c0e9810f28261a3c1648765007a134c267801d04921b6c3d38257018e18047bb82170c9653c47a5825d0f9216e4663425d9a0e2ab212bc10f28261a3c1648765007a133c00e8abe8387257405a8a8a821f08ac05c801b003a1ad42d9810f0022070c7bd95270d6a0ecc3b293ad1262214c7f880d3109a095c49788b5089a243c10380470592140c12e839304c20f8c7fc930284c34b140a381391fa109762818765275a24bc45a83b311022e94962410f821e16cc3b2801b003a1a3c1648591189244bc1c2815f15ba198401e88470d1e02c4333848908e211b4a3981f1290d043e12e8931125a213442988e111963ba4087822b003a0b2435a80110766514405a8a98821f08ac00d8623003a46bc54c810f016909763b2801d0d6a35547be422b8d6a21e476581f99f1a07ce05c81ef803a2b3a05cc0b90036188c0f98931125a24d442688cb1dd21f7c0f7910d12ba02d433841ef83f207cc49a87df125a3ba449888cb109a25fc05a81ee83f307cc49888cb126a1f7c4968ee911c2213400e9515016a09720f9c0b903e6) (ReplayFast.packedGroup 6 0x121c02c8d3b0922321408e839b004202b43b985628017055c0058d3b00b3172c6a2400b80b234e42eb85db0012002c201848702ae1244642919b19964db464b8c3b270901660ab8c810a6e0e6a005c46502ae17742eb8061088a10f469d8d3903a2343c0058cdf025a03c441e80511e4220cc67b81c9038e0bf4124824d10063212005c15703a2343c0058c9717560f6c690400b82ae07446878465008e32ec02c83e7168634840058d0480b317742ec80ed190a0164682828b16c207aa02cc0ed190a011c65d80530c26016427087c080b3184c9fa8c9f0056148460a828719e604aa004c88d110e210c3fd8009087601842238445089210f469f8d3b1a8234e402c8d0f017632ac02e80e701da325c64289cd26e60a1c14584ad1a0a4fd40158c1480bb17742ec8157168606f202cc009089235042228d3b088e34fc0e8815700871474655400980ba337c4438811111a20e40238cbb0012032c02c8042801303fc655803710ee002469f8047197601140298c8100c601d4687820f040605ec6904075808e32ec022805310ee00dc03181ff001234fc07f8cab02ae017466f888710220fc469d8075192e064c021c043199501d60048d3f01fe32ac0ab805d19be222c3f98887112200dc03a8d3901be03ac6428963266e332a03ac5db0bb201d207fc887017720440239317197501d625784228013002428d8caa801317640238cbb110e224409a8d39006e21dc02e8cdf01fe332c40887fb111a221441c804500a6044403a81551a4201546a0805900c6082c102820f19ee341468781b3182a0a1c1508c970826002405d41358a4633b202cc5dd0bae016406d80d51a1e32149df896b0492071c67b4111a3360444665405d910e00dc02e40df90ee22340238cbb008a014c2ec8457141a07fc03180df1a1e323c10e8d0503ae33da096c5d9088e1114224843d1a7e34ec6a08d3902b603c445e8f211a0a31a467b4111910e03fe40880471976014c8b140cd8b92351202ec047197601142ee85db02fa061c6658c9701f602243e7405b844604ea024c775089e186402a404780a6017469f80491a0a04440a783351a6604d469a804703fe081c1018d411a1e06b40e880ef01ca03ac69d8cdf192e32142dd828f0199011e07f8cab006604d469a811100923414023805d1a7e014c2ee85d903da210c02d821f0272343c09d8d3b089604b43f2413b88b603cc00a41398222016c10f85dd0bb2012468281ed105e03fc6558033026a34d419a8d33008e017469f8053280a34ec22d89f507a6337a02dc5dd0bb2012468281ed107a20cc09a8d350222053c02e8d3f0bae33dc60d824900b6112c2278d3b1a8207441138d0f06420934642405b8bba17640248d0503da20f441985d719ee306c088833101fe0cb442288ad108632ac01981351a6a053c02380530fca032c02d8d410c7a0b2ca528d0e81ff04440248d050bba17642eb80ff1e0e476c17e8cf70402464209ac135237232aa09ac05d0a3634fa088c05d1a7e46e465581110a3634d2088cd210092341410285dd0bb207b441e805d1a7e211445680551a8246e46558ca3106604445308cf6822317742eb8307039101ee22f817900f608842fb939280ab17642eb87750426113c31f4049868234cc19c8d21067e017469f80530bb2175c02a8d410eea084c227863f115a2214435835b07a20f3c17e8cdf1a1e3c1c0a680ef042e32ac028830719ee24841358c850a3634d4229845b1a7234ec02488da80ab0d0469983391a4204e409a834300ba34fc640805514163c1c085c519195501561a1833f19021c9c085811100aa34e422c89788223044469d812d81ba034c09d8cde8223032c09688bc80ab017469f84410092015419c8d2100a632042ee85d7022234d449c817919ee3c1c01a8cab0fc60c1c648411180ba34fc220804900a6176c2ec8037264e018c4338889084a153c28d835b043232aa02ac21b067234841a18341067e017469f8c8100b20154105820f0e4e042c67b8d0f036624e47a78d35026a04440a18d3912420d1c0ef814b0be607440a080790c8e0b7c0b8829908aa24a433d81d50909050e136836107ed05062ed85d703a208940288d3b192e03bc07584af19be32142dd8491176501760a8805d0282341419c8d2100aa084c29793851a81050602e8c81040a080410381411a4233dc6a087730a5e14e419884650625050610282071a424e1c6a0405da37232ac019815100a617742ec805d1a0a011c0f6882f1046050466f81350332325c06787d70876157c2d98053196505062ee85d900ba34140f6883d008e46e465580330bb605dc66580f902821f4a02ec33906823484699805d19be05dc66581510bb617641e78d0f01de085c50683f102fe34e469d8bbd192d04e61e78d0e80bb0d04699833907a2348202acc81040a084c1058d051a8233dc19f834303b9014e2ee85d900ba014c66f813f028a04e46558d2119760ce47838d05231e01520a0c089027705fc64b40558bba175c02a405380ba17742ec85d700a634fc0a1813d029232ac65d8d21067234140f6883d10663c1c02ac2fd063e0152029c141197604ec690813719563204029817b9a0a0cec1cd405380ba17742ec81ed107a20fc3ff805300af061c64b4053906604ec6908137195601742ee85d700a602240428ccb190a)) (q (ReplayFast.packedGroup 6 0x15ca098bf700b202d42d2820c80b3073c3ce869f263a0e74a688bf7160a2a5c52781e5157a169402c405b80220c5c18e4059955615e456d4057839e1aa202ad22f189d014e37a870a80930f0c05c404785de04ba022c7411e2d010e3a18a388073223c17f40279a6e52da010c08f1411004e74183031c790036a0c8b088017002c74f80130a32376a005c00d0042385401385b3001637d40098ddb026e15d2010c5c3001b004c6ed800d08ba0112006cce7001a3a6c0f18e14801b11840218dfb001637d40098ddb27be3854a098021184e39f41e8800d1d2606746d780890a3a15dc2c18e9510424de401c84ad253e360a021d3df008614840098ddb008e01246c1849d00890126243800b1bea004c6ed80f7026e04a44099015274a0152023c0430a42002c6fa80131bb603dc09b8129102e200440990151c2a011c23080531b0603540248055832636ba029d29f0b3a2fc2024c08526e6273404f84ad057a52ec0798e5c808f010c2908f1108c2004c6ed800b1bea159c870815d07d6418c17e8f4d036e34ba021c46102fa06547498cc912b5004e023801305b23a6a009c049008e002c6fa80531bf6004c06580ef01c603a40008daf1b06010c74f813d0896015425684af1d2e42dc74a80571026205c80a8801100a028c15d932480af014c6fd80431d3e002c6fa813d22c501560058c171be9010e023801300f20124021401380ae36bc06980531bf6022402a8049008e002c6fa85c3144a3a5400980591b064da48c28a2680b3015402385c3236d004e02a80470b86015c6d7856900264d4c8db8d828027011c02a85c300ae36bc02484ad095e16c474b81890025015e0c3804680ab015474f844b1b06036424984c71a96014c6fd93790ff2226426a84ad001637d43f9881501f601248d28e97216e145c74a4055898e352c02381532826048c53281bf039e4c743578053008e479c0828ef3009235242cc818719aa36bc2578e9702e61042029d41d008d01260238d4923ce041416a8b86808f002c6fa8e15009237ec02385b3004e4ce2024d2fd032a2eba023c0471d3e38542db9412808f011c70a80270b66002c6fa9337267237ea023d41302ae38542dc80bf1d35011628e8e94804f03740138e9a80733854243849d19a2360a010c0d50042360a013c0db01aa033c01c8e5d1b0636bc26d80268073352406d80d5019e39746c18daf26da34c424c849f0539002e0c18e15001600e42db8e9e807306640c78dfb1c2a01246d780471d2e01546ed8033027e03e402283351d260f4c72e846f1d3610fc9ce87ff1016046417e936b06723a8401c8e48808f054400585b3008e115c2af400b80163a5c93b80528017002c73e8053031e37ec02a8ddb1c2a04fc0a880491e46069c8318823104e1fec5e093591d423a6c2328221273a01441ed8daf01ca3972005c05300aa376c70a813f0066011c02481a710524e1c7508d2b001501566a4819b1d2613644ad40539c2a3a7c0a3819b031e06647498dfb1b5e135c1478e490672256a023c045008e14d474f85451d2e110470a85210092066c2ca8e9303960f4c8458e5d00b6310a024c0cf033236ba023c53f1a920b54783404583362eba013d1290492022c0708d49186e098c1398e3b096e34c427a828705a60a847508a0f101a392474a8e97035e4fec8c691e48043352406e80db019e3a6c72e8daf26da4d34357849904c612dc14e8d3080170ce4724400986660fb450c8735250d001e0048d3f000e042a004c0090b7e002a004c00b004e337c0108009192e30f46a2819d0dfe34cc1e98d0e804f002402b40218016002425e8c968013176c2ee80471976001c65580f700ba01140048c85010a1f4c40993168013002469a800b146600940058009273234d2003c00702ae016400540079a7e00840038c848043018400580091a6a011c65d849d27ba29945758d3919be332c22080d10041001e0038cf7004e001c67b80091a6a32046908055009235048cb85f7005601ec08f404980c2014c02485b723ce337a02ac05d001234d40238cbb008a17742ed802901ea04048cb8ccb1a82021c3ec8054804f0c7c9574007801234d4005845b000e08241058d0f1a4203cc20b4007800e16dc66f941d004e332a003c0610016014c0318d41089e01246908065117e001c2e28d4480cb01740048d350016116c0238cbb008a014c3f48a310196105c687406380ba002c0048d35008e32ec02285dd0bb617640318cdf01e2054ca0e8b811996341407d808716ea31a2031c061008e32ec06a84ba804f018402e8047197601142ee85db01f6021c3e98813004d0186290800b001234d40238cbb0a46092c69c405d801234d40058033195600d467b8031190a017469f80ed093a17644be845b008e32ec9ee81d9171a45c469c80650ede35042918d210eea284202ec0ed08b6055c0ec8050801734ec02e8cdf00c2002c69f93371956011c65d80530ae60d92030c05d19be011c65d8ccb1a7603742dc933880bb002469a800b1a7e11740ad85c30acd010e2e191c0801734ec2da800b19be0334a09400b9a76002c2dd80dd0896002469a80471976014c0d388231122008469c9381090e20ac2568595216d00862ed85d90a461092005c5bb2a6a2ba2004c0090a2e34fa004c043001232042ed85d702ae002c6a084490806) (q (ReplayFast.packedGroup 6 0x2a5c4c1928303822bc2054c01b0f8602a4069894f225e057c06893cd15f1034e0088ce30cca0092054c01b0eba1f0c30186bb01a603544a4926f279e1a1c1d68f7d125e2bc403280a881ab2a04332801081a7180c00d82490f86253c069862300ca44bc0af83b7129e1f0c7bc8591026628745668abd11922b6a069d12f02be03463ae80250b2204cca848adb16da2b32066c9b90021032ea8787c4817f2b8c28c80be811f331404740bf8a2e377a05dcbf7004902e61c5873f0f0e1964786934681671adc7bd40ad9ef20192055c15d0dcd027604e8abc814748947f1870281272a8c05a8ada80fb014403e86dd017101f603e82f1014e073c049933707022f3415285628127014467c85d3282501f693282f106fa0bc419680a700a2073c0498f9b1e8e510c16d81b500f248c410a82a528f6174c03e409386f23d92028cc0f012648fc05d80b301563d941dc8f9f0aba09140568ba308c601441ea8177166d014603e84ef00a2028a049c0bb0156024c05985c500f9024e17885d101e2024c8e6832881771db43c781cf05e219d4364804f171a0f047cd8f4721d2499c3dd8103136219cc37c90ee816702cc05cc3b91e8d02ce0e782a4815b0bc407980a7179902ae1dc90e9266e0ee423082f1039e0ca4196815d043e08e42b2853302e9029e1118a228147002c6628ca9181e27248dc800b198a499c59b8ca880a30d741af8050810b0034042409f8c660a32042d26b013e002c042805c813f1ab43d14095876228fa047c3a90015022e6ee83091c79021e15682890021012602484ed1d8a08fc12182f713f102166248c2e80f71bfc5e340778486025439282b280eb499c0f0407395462ac454f8b391555019655b92dd1601015e2878c04805304946314025804e29e42bf91fd150a2a0c3a18025150e00a453a802b15064e7c49a87df125e230449888e1205a005c538875d0762015c54084e72652065c3e18191238e0e141d18a7f215e2f0c0e680a701560f7c20c8a7d00220fec0008627161e17bc16089be80af009403a8a86802f005c541402b80e6504a00bc087005600440148a75004a2a1c3ae8beb126224b447087db00ae2a140328a810d9a274451e82d329de188c2f58017120a29fa032c02914ea0094543875d00ae2a1439f8beb125a1f6c0158011222a188202bc025150e021c03b802714f2021c01580110d9a06440b1402b80f600a453a802714f2009454383b31f8224b47d1893108da1e0c28085770ade504c0af8f6b147a006c5ab8a8114fa1f0c8574029804a2a1c0158a8100ae29c40148a85003628f4356895504760e7c5d88a7d15061ca423f910e80af015c0158a81004a2a1c050892d0fb6006c51e818d150a240433f405786c600ac540802714f20094543846b0d1a162454283b100ae4a0c1c284c9015e004202bc025150e2a0c540906b14f900ae0328789150a00ac0328789150a009c53c80570af6504a02bcc4d00ca1e243c78a710d0219bc02b808b074e00441698084811701943c78a71189a3b743c486810cde1c8c3268a85004a2a1c042826b120226cc00586910df6478c53e408587f6137454286cb27d609f431185f714fa24043a340658d9602140148a85010e137438f84731dba3134437869700d6287c1fd80650021021e01391fc810b01cca0980578d96137c02b807b80522a1202bcc410d3e1f0c0c8875300ae31946088a7280e7009c1284029804e15fc53c40278b4a00860108a730b2229a2010c027150a009454380292826162c53b80211502043c0394021804e2a140149413150611dc3558a7518821f0c0108d46805300a45414077950201d600d8073807628f2014c025150e168453b855114ea4e7c49788b50eba16cc17081210ac200a48f087cb1bcd00ae2c48a72805322d41d28b9d14fd009e2c885e4804b00943d380992826169c12840259c9e322ca608a810b5a29dc26783c70b4e23ac53c8a7f0a9a12c2010c021004e2a12010c5a7150e1d743a98a7d0e424e7c498892f11c2008401280290056164446094132a6a3ecc022862314fe4ecc7e289f914ed009e01385a7150d009e390939f125e009c53f8fc514ee162c1424027a73e24bc45a85852826162c60c8a7680431d4c53e85e70d421c8423b878d0eb2009c03a84eb00e62a1c3de86c900423e2a03ac5e70d4211dc250927927164ecc53f8b730b4229da039c75d0e7a1c8423b84e72a6a4e7c49788c10eee01143118a7f206e19140dc834c80cb1abc3d292830f462fdc541855714fa0ebc0328a810f7a1f0c03993eb28261d748938ecb0c46242c7d940658586508a030c6c1083e2d1a001c1911fc64ff40014057a806184405989710e1201e403b8d3c801b073c3ce869f29a22fdc02e8061001a290400d88ff1561003602b805900c24c740e7804117ee1e7434f805d070a0e7417e90af001a028400d893114a2459c525400d95ee4edc54e8b09001a08bc16488e928a61acc4898aff16d23b14217805e80c723fc02e406197ee073c3ce869f00ba4c741ce94d10f122aac527806111fe2b6c2358a97160a0ec47b8804715f1018698e839d039e1e7434f8a9717ee293ca688aab00b2163c58281e50b1a2af202cc059039e1e7434f8bf70786017616e805b000101660e7879d0d3e19aca688bf7281a016400ecaad1556290400e8ab080b3) (ReplayFast.packedGroup 6 0x1be0f38acd01ae51d400881fb159501ae02081330092539425680032826169c04282fd256a4ae460e8fe109f2096c0248003282601042d383c1010a3b542a889150fba01ac267857715b501ae2de8ea707a639c2020c09f06aa021402b804905fa1d14001803b0aae2a5c054805f19823b542a88913122a232c3ee8071151602d435b84cf071e387c5448f7b0b7a2a4c54a86ab147e06843678faf033e010495a92b9266213e4037806b09460b8c47785f71929010674580410f721412054c057007616843ab409f810a015c02482fd013e155c3d0409f87823fac0314085a48e012203dc00300f64ad495c8fe109f22c7203dc0031cae348c64d8e8a80af01ec01d8057071a0924174878706c60bf43a2805f07461d8476a80072272243203dc5ad0091015e0018057282501c62d7804880af0d8c02482fd00e2015c01c87bd149d01c602485af000654d41aa82e90f0e0d8c17e87450db616b4660805f0ec213fc0d88d29256a4ae480d84f919d616e46b0405780920d8c02b80032a6a0d54174878700921d1429087611daa13fc170890d03622b542ec8d6b075e1ef4008806f15f1015e2d6805e8093000c038875d00ae0d54206803d82661d749d68011009200f488d405780ae000ca09825b0006504c038875d00ae154476a828112163b2c45993ad273e446c7f38011075a01ec55a8a8b1576140c63f407b8006504c038875d1daa242c76593ad0022015c3688ad90c5215e46838aa880e3015c001921080af001401d800300e216842aa82810b4a015a038c5a1000654d454e82e90f0e0d543a28b2700be0b8476984ff121a06c442c85d70bb235ac2718af715fe15643e540578eba54d4769890b1d9622cc9d6939f00222efc7818fe70bc5010e85990f2808303cc3c48003001242bc941807b1ef100eea0980038b36000a01cc3a3185e002a001c07101a202a405d803900ae3fd47c58385004a000c02186530aae0ec401d8b01032e2f0c02080108087000c054807100ae027c0d58084800702a40388057004a00e47c58ff50d56027c02183670aae0e7c001805d13b60332042c0031601015e02b80390109015e06780d300e202a404f8057004a2a244a98aad12ae035628881c081a7027c0548071073e033c00b8a41154e04345568355297a00443ae81610c464832038c0a9017615a404f807081a302a405d8569013e01c405d80d10afa03540698aac81ab02ec06a80d10afa02a400b873d013e0d5406c8aa70a222aac26f9329153e0e7c3608a41021a05a4a5e80110c46058206cc09f01a2035405480170e7a00e426d84e70ca60174066c5cf06aa05a431180cc81a700e4273865303562c02068c0d50aae00e404f80bb0152035406886ad0f460e14069873d004a0ba428083b106ce0cdc3b18b2715f6012424a922881a715a403840d1815203441d1932881a302a401c809f0176319c2be84c7038a03445808bb706ce2e22068c1c500ae034c06840d580721e743568c411fea02ec2be801c81a70ec402b91f9150650a459240d196f214445dc40cf8afa02ea001c0390f123e2c3278003137903368d7806481771644570809f017616440548ad70072164453c83b902663fac2ea8add02da008c5238011297a2bbc90640bb80720034057952706ce0092057c591151d02a601c800c813f00e4857404195f62a642ec8763060900e604c80390f862c040d587c300722c042cd803b00821634033c0b5155901062cd87c300722c0401d8add0afa2ab201cc09f0f8600e4033928300823e7c54b8af1130e260c0e0409f8176019e3e180a9149e010601c92830152010403383b114962ccc940406780ce010601c80411f5e3e7c2ab404180724a0c054875d1496336402082ef13822f72020c039250602a4525944111a2010401c92830152292c3a086b50eba2c5406683550796027a020c039250602a452589a501a2033201cc03917ee02a43cc926f147e00e43e18bf70152293c2d987c3070a00e45fb83b10d6a4a044988853125a3ba449a87df008224bc460875d0e860f7c3cc926f015e004402d9411052653fc7b683dd05d6033c0d38357108207b2057c74305de4a0449788c11262238431591691dc62da40f383512022045a020c3b1250224c447080390f3249bc5fb80a90f12011c0578a4d148645b42ca8116807300e4020806786ce02ea020d15900731e5c05487c300722a5c5d88a4e80731e5c1c2859b0072033401d80bb15120d5402080af00220ecc03340cd81522c541aa874522de033414383b301a500e63cb80a90eba1e0c5d88591026628f40c580a1148e29143a2892f0a0623048b780391dc6188c5258a4d2046187c7bc40cd8c4618ac06640d386aa0c5c53d40d1a50224d43ef892f118224c4470902d0eba1d043448633240247e442f83df2a1217b415c82cd089626fc58685eb22d22c62054c0d103d202a43e1801b01a216a40698249162216cc008808987121d747be892d1dd20dac17590d101fa3eb44988853230641c448584cd07be211c10882bd22962464681808906ae033c0d38823104a1fec40d883322be05940f289ad1eaa1a540e4825281a702a43e1801b152d0346054801b0f862a5c0688789008e006c3e18af90b2a16641d88fb900361f0c566892f116a1f0c4e9841f15790346054801b0f8609241d18025130e)))) (q (q (ReplayFast.packedGroup 6 0x1a7c37d8031005200e40154031961200c46aa4039804e001c004800d0dfe1bec3c4802f00a61bbc34f800f00060eb4a09855100720e745f38011235e00ec5708aff006e3b7425391dd1586119c25a88b70fe900ee01380070012003437d800317ce00448d786ff0f1200bc029869f001e504c1d88629151e0184545911f007500e600181cf000e4912006c0070012000c3e540078012009c1d6802f0f7a0b743b6800710fa0bcc8978fe11dd9001e017800300121ef416e82b92826003c3c485af001a2c0456e8a5115322afc3478785071208bc23686b7099e02cc06188f515f623b402383a3000d0036001802f00121ef43258f4b0a4201ac2b2876d0b5e326c16e86d5004e0eb4a09800f0f1200a401581cf008e3d6401c800d138a1a9403289e48073000c014802b057e13f400487bd00d61e2401383ad005e0b740e780471eb20bbca0985510ec224dc2d7876d0a42192c2b28f4b0daa003c09281990262149c45b88b311c2242c01c829918ba0f240f387991252024c2be811480730afc0e786d506a20ce43be82b700ca19cc121924b048e430a006c7bd005e1bcc5ca93048013009c1d6800d009250340068049005e000c2908789007207dc00480f31e4a085c10e8f790c3a474c032825f1d8100e60178003001a0b742908057004e01ac024864b1e96504c02c83ad018e1314341941b0a4200bc00780030f1207d422a813110622d9c01c80811416159419d804d16a9016602b83ad00da10ac02c806680db01ac01782dd0da210d2035c02f18a1019e78e8003005e192c7a59413084e3d642b2864300ca2d541e88e2880b3003c001802f0c963d2c16e822305ca01e421a83f500b22d9c0368c351fc101660178789031e0cc419e8c57141600e202bc00f000616c2024c003005e0b74290800f0daa1b5c2d8400d8a42003c001800d0d961b242d8403195ba2c2428183b3002246bc39d912f15f6119c0af88c51fcd003601383ad001a00441d9940d17ce2c2461a8029002d00360178031001a00e2018c027075a1484857802f186a090434f800f00061e24051940d225e2cfc2d8816706e9009e29080350006003c00c802f004e2b8456e80290056504c2a887650a421eb44968ee9125e22d452380490b6212b40188e61058e0af4008894f018e2a3c6d88389045e0dac8688821012d00c600780270006504c00c802f15c22b74014802b148e0ae40189341151d00c62a887650f5a24d43ef892d1dd224bc46088b5126221341c4822f06d600c41f04027801e00640178a470092000ca09852100ae2b6c66082c900b22b742a880271cc101662908019001e3304001941300923ab42a88adc80af012445040278006504c017864b1e9616bc64d80268093000ca098577001e00bc52380490006504c3b287ad12622b742a883c300220af449a87df125e230445a884d00ae0f841dc8a8f00622e3a02bc02f001e291c1c483b9151d01260078049078e2b82024c3c700062f6a01dc579151100de2bc8ab0806b000c170402f800600740148bf70055009e00192d905f100760019413001e2fa200cc00302c5003e00c801d007600bc2d0800e8033007400c85a11599008605e8010803b009c0108035003200bc3d385a5013a0072010c019005e1e9c00187cb0b4a44140108029157d009e0018019005e1e9c3e585a5004e44140108cfb178a015a013c019005e1e9c2d28035004e00a402440358006006401787a70f961aac23b94d11a8e05bc01c40318346069438e87110a4e14943bd803707b600d40188253127500de38882ed16b61dec09387d1102d006602c802f076200ec1b187a70006168403382fd00d61d743a19535003213fc88d84f3122224bc499835906ae22c445a88c10fba1584781852923c2110c27b8583006e0fa499183851a360bb40938813102e20ec44a87e90806069402285bd09a2108a035c06717ee000c01787a700ce168402c83b100760d8c2d2878926460e1400c8b2704be2afc4c5898f14a213fc3608fc1045e133419b892f23060bb417588b5174a158478183a5024e105420e8afb10261b1c5f08c750fa6143428580830059019e2d08059005e019c014802480cf0ec41b18a83070e2b9400c405980b21a7c0b58011005e441c49788b502662fe400b80290b4a2afc001816f0076097c5678583074a2ab457d847700fe191202bc5a500ae2a6202cc5a1007600bc2d28a8b00322a6484b8551125e22d41d2809a805f000ca0985a7005e2a4202bc029004100be81a85a700ae2c14355800309e2121c167802f0745015e2d385a115a6153423b86ab0b4a000c3c482e1161200a4010800d17ee295402b8059057a004421483c3032615c40be82ad14160cec28240598b4e2c2401485a5004200345fb80570b421aac561878900b24d3452e8cf11b4a39c42578e6c80b3169c58480290b4a00840068bf700ae168423b86ab09522cc485b86f91cda2d2c02040578f12014c37f8b308093019c580404195862bfc20f8ad2804f000c3e5800d004d00be3e580588053012402085af0b4e0d54042805705fa000ca09802f156a2af43388ab319821544014901b29ca290c164807a80530124001941300821d8476a8551121622cc0148fd0805f010409982f300921db4001941307820d54042874500d60d24017812500de3b5448588b321d9) (ReplayFast.packedGroup 6 0x1d041a88b8f00520e148214041809600ac3ae93ad1262214c14382fd0492014c36d82c3014a01c400090eb03b64474a008f590dce180c4eb8e42804f16cc029800700120054025802b0eba00440208031014224bc460802700be0a0c01490eb009b188c7d94027802a16cc0298007061a009a020c0150b66014c01d802b0762012c04986231221009e2bb8048802b00ec04a80270eba0ec45d080b905d200941c58945010a00542c29413009a0f0c0358595008101ae11b8abd05a645e45c881e715763cd4228862321d62ae2020c05f002a0f0c01d8095004e1d741d88ba101720134173838b128a021411b858528261b04a55939b126224bc343865b114622d42c8852b00b2104402080510d9a12d403740419656490c7524027810a025439f80150b0a504c026803b07160264005802701362b0c17783c3012e017c5938041013e2bdc492892300d623844608b0522da51240564097812e00ea04dc8ff002902162c28c06802b1614a09859b007600442c29413009a0e2c00a8b09010a2bdc833892511960274a1f805f00d62c12042c0410136017a00ac03b00220ebc026838b174226a4054868b0d22242c04a873f18161d7419b801505ce0094064857f245e2b5c87581db0c4619040428b690ef22b648dc805f06a23cd40f38d2e812b1614a0985910afe2b72026c04d00f3166c03c404d812a002401d804d00c60ec41928391125a166488d8abe809b013401d838b01050256026803b0716020c01d800900a229545d080950716294439f875d01720b9c0578923123a230476580a91f7200448568a4c815f00ec528875d012a2e8405c82e9004a0b9c39f804d07161e4c32e86550bd202ac3d58a2f0b1622bc48583fb0166017a03cc5a700cd00ee03c9413015e00ea03cc5b300f102ce2a788b909fe044c28f40ad815a2bfa057c57f015d01fe0128051004e01fc00540ad8eba2422055ca470afe011a054c233076a1b0c3d54075946a01d2051c00f0006002a04fcb09005627448338a5500822bda04ec09702662a7204bc063001600ac1b18097004d010658487610a4200ac031809d004a304c8758a9d0c462da42c48913121a2ac403088e10fb61e3452b8b0507de1904378801115fe0104304409d80c600ac17e83950016009c015823b28ba51aa04dc1330056018c0038097861a51aa035c02b16121cfc2908b270bce1a4404b806b268e026449185890a9e230455887770c46415c5e5409780561e3c11d8f9f28ba3e3c1c28ae102be4d1c2818581123a2ac4461871f1cd22b0a049d2630011023e3ae8923125e42fc9a34085839e0caca2393a68107014c005407f80fe0e5401d4003800632a2040c00301890156001805480ff000c480407b8006333a03cc0030d7d01de00182d680e3000c2fa406f80060c6a036c003175901ae0018bd080cf000c9f04065800653ba031c00329d501860018ca480b7000ca47405980060aa202bc0031325014e00187c680a3000c065404d80060ea2025c003160d01260018ade808f000c529403d80062b4201dc003153500e60018afc806f000c560403580062aba018c003160500be00189968057000c585402980062bd2013c003074d007606d801d2941008603f8c3308620e0c240848305f600b200ec44d089e299a00cc003004a2404654913316b900561748781125e24b448187db0cad003e00183aa801b000c66a40098006023a003c003004a0e9c005890116b9000e001802f001e006452340038006058c003800f158a16b40078add15c200a401282ef000e2b143ae8029004a000c01e892f11822c4c1a8829f00424042003c0270a4200bc0078003000e0024015801500ba00040068f770b61003600682c90039005634f802b0012001c01383ad0a4200bc007800300020f4c01880110d9a1c1c381803508c6181c05582270b6241b425c8014806b00041e783ad0a42003c00191c9251627d40c28159227629246f9403187660422015c009005e53040314015802a37b200ecb0507622a5a006c02f012a2952004c01d000600a401594130aa2001c013852100121a7c35287990f9600340328649198239d41e58e9c801b000c34f87cb0f321a9433582ef005e1e243b48755115500260138003005200ac00483ad279e000c014802b0f12011c0019413004e003c00883af0ead002600487bd000600a401581cf282615440038027075a14843c4800d006e0e7401a85af057e1cb43db8439007600e402480312392012c861403196c600c418c80ac809700bc00191c9030e4e0c674948080931e24811806500621bf405f403b800e009c017801100b60ebc7368a95083e2a2a01cc6d500ed00de0018029235200aa018ce7507a63892006c1cf00061924025917b16c6089ca3683190f4900260138003005200aca098551000e0eb4290800f0f121f2c00486230df200345f38011008e00c406393071706079c20a89070a8200dc57040318a42003c0188ae115fe2b0c02085030d7a3b3a018c027001e0ec43148a8f00c22a2a006c00300524d04015400980061f2c014802b000e009c1d68009073a3d1c0288b7e8013009c00187cb28261544003802f001e1e245f380110d9a46bc38284c714ba00245708aff09622b0c2048036801315441d881fd151e018454585791dba2a22003c027001e000c0048007001a)) (q (ReplayFast.packedGroup 6 0x28aa00ac01900f2003c00a8099003d005600a8082803300040034003800e0ee40038079003a006401586b5014224c4465801b000601ec7b086e10602004200dc017003200f40108049000e01e4015801b047600dc2368b508007005c0038079003200ac00d86af090e00f401080490a06028449a87df125e22d449888cb11c208ec3b2801d0f1e01042568f310e6a00e4008860905860ecc20d86e500062e9441a83e0804300840034019800e01e40118241005a016c0b78018805b005400e800700f23e6c012874b03a62494465802d0b4a16445618c77282500b600380151f3600943a5891d1186074c0118241114a005c003807915c22b4c3c78032804700740038041002201741b98f9b004900760038041003a000402e401d804600741c2802d002e001c03c878f0a0e315c0af80311f3600943a581d3123a2b4c57088c300671604558873521e611b45614031800e008c283802d00f20062016c00705e6005c00380790056028449a87df125e22d449888cb003608ec01e876500ae00bc3c7801d07060e140af816f0092140c058808d0cb611b401a80370d5e3cc439a8039002218bc31683b3110252fc5d284fa80470bcc003401d800e0104865908700b900662bf81ee802f04cc003400d800e028c000d4b10062431c1dc823b1eca003413494b102660e147c7815f02ce09d413b801700223ddc7df80190082007400080230cee00cc016817d007e12a4203929c8067064ca3f402384761e3c15781b308f500661dc823b1eca003413494b102660e147c7815f04ea005c008808500ca06cc03e4017a18e2c9c0128077002e018c570802b020e00042c094130586023c55840178d86005c32d8bdf0d861ea449a87df125e230402b804b005e0ecc76a874506aa344459d83df1da60114349400da18e04cc593823b1f1e057c7b283852962009400681e70032004401d807700461ae401987a9002e24b423387db1ee61d2c038804a8047431c0498467002e018c5848ae10056041c2c090f328262ac44638b3500d5005e36187a9125e24b449a88c11f461f7c879804915ba25a44b680230766005c3a48d1116760f7c7698c5b008b154ca51403b964e1ac401d805f00aa01dc03087a9126224b44708fa30fb602043a487930cb643cc55a8ad90766278201dc6b1164e011401987a9125a1f6c3a5804b07660b0c1aa8c5a80672c24015854f19ad006600681e704763e3c0b3815f1eca0e1486383b9026652c40128b3f03f60064019803b0d62019402280510cda2c240158ac306162bfa028c931125a23843ed874b01010116567803d19ba2b4a00ec0b5003900ee0c991008067011415180b5081600760398aa08033059c7bb86d700d209c4536400d85e608ec0dd90c707723e3c09994b11eca09240c781930bfa0d143908771256a00340208067010e478ca7a8ab70181003686392b501220d440c9818f02fa059c1c2823b0f1e01440428089002216c421b800d29ea2c8400c90730076016200cc5b10b8a103c02c400d8b6216cc6498b27010e006403185c50b8200cc158806f00ee00341d98be50f36007462d407d84763e3c0b3840b00b1006e00d8046802f3b54460801680e71b6c039400b80fa002a02ec6db00b9024e33e800a809f013c005408f84fe002a045c93d001501c636d807081130dd40054085a2f2002a03fc73b001501d6a38800a80d749a400540678db64282032c6cd0015017e365800a80ab1b1c00540518d46002a026c69d00150116169800a8077139c00540318b36019a013d4130b0a011a00fc421004d006650384c0802f0054047400b80621614a0980310afe164402a4003803e0e1400380130016005ca128002802f0ae44e48f9b28862df4428807c80270e1487480188017001c00f82b9070a002c74183d71c36046c0a98f4b1f36510c0228b7c8017002c0038015070a239418a944b2196011a005c007003e0e140758d2500be0dfc1bd801712d60bec005909b0025007e000803b1b0e093c00f8015070a0134028403b80760e141e68e1b01d2001c02fcd251e8d00ee012838707260e1401d942500bd007e00f8e82804305bc010405f802a011a028c04700ea001a026c0471f36001a022c2f100fa029c0d440418db60142005c08b0015009e007800a802b0e5c00a80ab18f6001a00ac007070a165a004cd0b220d001e03c803b002a001c013805f008200ac02580450072013400894711d8a1b44028807f216e434c004404d8eba0ec411986c3275a0224497892d008e2304774934b25120092022c015005600ec1d88fb9125e22d4013805f0096011460c8036808b001c603404180560ec40258029008a00e47dc8627008101160258057005600bc01480d5004a0bbc3a0941307621dc40268853008a46bc008807104661b0c36390370112079c0238f6d0d460ae482f806509be00d4a988036809b1d744898931215a449c00840458c4600ac1d8911b008324bc4608b68804f001c2ca9412800f0054025802b0eba00ec1d885b300a600240038027275a24c4497885311820104026877300561b0c14390eb00e200a43518639007254d40224041802a012c015875d004e4eb449788c11262214c36185b300a6001c177800900760ec402f8551008200c4351806b0c4643ac014862700721dc431c406b8aa21d745ad877d0e22) (q (ReplayFast.packedGroup 3 0x1d942d98019008e015c01786c307660af49d68931125e24d442988b50fbe3fc42cc803719ea02dc0af801307ba00245d28357258a4ce42a98fd0801b002c000859100920bc40068599006d00360008019008e1a542eb807900561d94236909719fe24b40088fa32222315a005c00100f200ac00c8047004a003c468866500950006003801b0002009c34c87490036005400b80070f4e014c00682f10baa007428380110d8649740b78003070a004c0c4800a803b3dd400dc5910036001c00080aa8037164400a80170afe2b1456e89d1123a3b2c84b8290802b006c00a8007000600742d3804f29bd0076036801b8b36) (ReplayFast.packedGroup 2 0x38001000600140244003800201e400494130ad2000c09980530af216c40458034801304cc000803d0002164402480790056002c1788003001a00a402680090022315c03a807f02be00e42338042801301e400083b90096164402485030056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34113 : (runProg 6 (evenMask 217) (s34113,get4 s34113 0) p34113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h42 h46 h64 h78 h79 h91 h96 h106 h111 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34113 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z4498,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u42 Z1729 42),Z5693,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2611,Z7406,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z174 68),Z3619,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R Z4795 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u117 Z1914 117),Z5914,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z7700,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1296,Z1296⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6382,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z2906⟩,⟨⟨(R u79 Z737 79),(R (R Z4032 u14 14) u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1498,Z5355,Z1498,Z1498⟩,⟨(R u46 Z2356 46),Z6833,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4678,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1787,Z5737,Z1787,Z1787⟩,⟨Z2665,Z7477,Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3683,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1161,(R (R Z4840 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z1971 u110 110),(R Z6098 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2782 117),(R Z7768 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3875,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1329,Z5114,Z1329,Z1329⟩,⟨Z2189,Z6493,Z2189,Z2189⟩,(R u121 Z2930 121)⟩,⟨⟨Z758,(R (R Z4048 u14 14) u78 78),Z758,Z758⟩,⟨Z1544,Z5401,Z1544,Z1544⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6958 u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨Z88,Z3503,Z88,Z88⟩,⟨(R u117 Z1064 117),(R (R Z4756 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z5818,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z7556 u64 64),Z2693,Z2693⟩⟩,⟨⟨Z310,Z3732,Z310,Z310⟩,⟨(R u32 Z1190 32),(R (R Z4857 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2014 111),Z6226,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2820 53),(R Z7848 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3981 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),Z5189,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z6561,Z2230,Z2230⟩,(R u57 Z2948 57)⟩,⟨⟨Z879,Z4218,Z879,Z879⟩,⟨(R u79 Z1595 79),Z5535,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2486 111),Z7077,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3298⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3581,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1104,(R (R Z4776 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u68 Z1862 68),Z5848,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7655,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3789,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R (R Z4882 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2066,Z6310,Z2066,Z2066⟩,(R Z2881 u64 64)⟩,⟨⟨Z618,(R (R Z4013 u14 14) u78 78),Z618,Z618⟩,⟨(R (R Z1446 u96 96) u124 124),Z5283,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6653,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u57 Z3002 57)⟩,⟨⟨Z914,Z4294,Z914,Z914⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5585 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7161,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4530,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z5698,Z1750,Z1750⟩,⟨Z2634,Z7438,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3633,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z4814 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u46 Z1926 46),Z5998,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2754 53),(R Z7717 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1305,Z1305⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2910⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4036 u14 14) u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1502 32),Z5359,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z6862 u64 64),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z4698 u124 124),Z1023,Z1023⟩,⟨Z1799,(R Z5793 u124 124),Z1799,Z1799⟩,⟨Z2669,(R Z7488 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨Z1165,(R (R Z4844 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z1975 u110 110),Z6126,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2786 117),(R Z7786 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3880,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1337,Z5147,Z1337,Z1337⟩,⟨Z2213,Z6513,Z2213,Z2213⟩,(R u121 Z2934 121)⟩,⟨⟨(R u79 Z793 79),Z4142,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5414,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2444 111),(R Z6981 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3528,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z4761 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5827,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2713 u124 124),(R Z7596 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z330,Z3739,Z330,Z330⟩,⟨(R u32 Z1197 32),(R (R Z4870 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2032,Z6242,Z2032,Z2032⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z566 4),(R (R Z3986 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1390 91),Z5227,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2239,(R Z6568 u64 64),Z2239,Z2239⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z888,Z4226,Z888,Z888⟩,⟨(R u32 Z1607 32),Z5557,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2490 111),(R Z7094 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R (R Z4780 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u53 Z1874 53),Z5856,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z7665,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3800,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4886 u14 14) u78 78) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z6326,Z2071,Z2071⟩,Z2890⟩,⟨⟨(R u79 Z638 79),(R (R Z4017 u14 14) u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1459,Z5291,Z1459,Z1459⟩,⟨Z2295,Z6682,Z2295,Z2295⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z938 u27 27),Z4374,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),Z5662,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z7172 u64 64),Z2576,Z2576⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4609 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),(R Z5702 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2648,Z7447,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3642,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z4819 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1937,Z6042,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z7736,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨Z1314,Z5069,Z1314,Z1314⟩,⟨(R u42 Z2138 42),Z6454,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6888,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3158⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),Z4714,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1813,Z5798,Z1813,Z1813⟩,⟨Z2674,Z7513,Z2674,Z2674⟩⟩,⟨⟨(R Z279 u78 78),Z3710,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,(R (R Z4848 u14 14) u78 78),Z1178,Z1178⟩,⟨(R Z1998 u47 47),Z6146,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2806,Z7806,Z2806,Z2806⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3884,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1370 91),Z5171,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2220 111),(R Z6530 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z2939 121)⟩,⟨⟨Z833,Z4170,Z833,Z833⟩,⟨(R u32 Z1557 32),Z5523,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2448 111),Z7004,(R u111 Z2448 111),(R u111 Z2448 111)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3536,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1839,Z5834,Z1839,Z1839⟩,⟨(R Z2717 u124 124),Z7634,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3775,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R (R Z4874 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2039,Z6262,Z2039,Z2039⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z581 68),(R (R Z3996 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5251,Z1394,Z1394⟩,⟨Z2248,(R Z6600 u64 64),Z2248,Z2248⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z895,(R Z4242 u124 124),Z895,Z895⟩,⟨(R u32 Z1612 32),Z5564,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2500,Z7109,Z2500,Z2500⟩,Z3318⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1117,(R (R Z4785 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u53 Z1891 53),(R Z5861 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z7673,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3823,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R (R Z4890 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2077,(R Z6346 u64 64),Z2077,Z2077⟩,Z2895⟩,⟨⟨Z644,(R (R Z4021 u14 14) u78 78),Z644,Z644⟩,⟨Z1472,Z5305,Z1472,Z1472⟩,⟨(R u111 Z2334 111),(R Z6730 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z948 91),Z4398,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z7237 u64 64),Z2585,Z2585⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),Z4642,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1771,(R Z5722 u124 124),Z1771,Z1771⟩,⟨Z2660,Z7456,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3651,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1156,Z1156⟩,⟨Z1954,Z6062,Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z7754,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1325,Z5083,Z1325,Z1325⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6486,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4044 u14 14) u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1518,Z5396,Z1518,Z1518⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6904,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3199⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z4732,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,(R Z5808 u124 124),Z1817,Z1817⟩,⟨Z2681,Z7526,Z2681,Z2681⟩⟩,⟨⟨Z297,Z3722,Z297,Z297⟩,⟨Z1182,(R (R Z4853 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u111 Z2008 111),Z6174,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2810 53),(R Z7817 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3911,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1375 91),Z5177,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z6541,Z2224,Z2224⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z849 65),Z4184,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5529 u124 124),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u46 Z2469 46),(R Z7030 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R u111 Z3247 111)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3564,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R (R Z4770 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u68 Z1854 68),Z5841,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),(R Z7642 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3783,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z4878 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2056,Z6298,Z2056,Z2056⟩,Z2857⟩,⟨⟨(R u68 Z589 68),(R (R Z4004 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1413 32),Z5261,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u42 Z2258 42),Z6622,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z903,Z4266,Z903,Z903⟩,⟨(R u32 Z1620 32),Z5568,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3614,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R (R Z4791 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u117 Z1907 117),(R Z5866 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R Z7687 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z4894 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z6362,Z2081,Z2081⟩,Z2902⟩,⟨⟨(R u79 Z733 79),(R (R Z4026 u14 14) u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1487,Z5328,Z1487,Z1487⟩,⟨(R u46 Z2350 46),Z6794,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u91 Z958 91),Z4414,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1706,Z5686,Z1706,Z1706⟩,⟨Z2607,(R Z7342 u64 64),Z2607,Z2607⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z4502 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,Z5694,Z1735,Z1735⟩,⟨Z2613,Z7428,Z2613,Z2613⟩⟩,⟨⟨Z175,Z3620,Z175,Z175⟩,⟨Z1127,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1127,Z1127⟩,⟨(R u117 Z1917 117),Z5970,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R Z7704 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R (R Z4899 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z6394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2907⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4033 u14 14) u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1499,Z5356,Z1499,Z1499⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z6847 u64 64),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4682 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1788,Z5742,Z1788,Z1788⟩,⟨Z2666,(R Z7478 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z251,Z3684,Z251,Z251⟩,⟨Z1162,(R (R Z4841 u14 14) u78 78),Z1162,Z1162⟩,⟨(R Z1972 u110 110),Z6110,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2783 117),Z7777,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3876,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1330,Z5131,Z1330,Z1330⟩,⟨Z2198,Z6494,Z2198,Z2198⟩,(R u121 Z2931 121)⟩,⟨⟨(R u32 Z777 32),Z4122,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5402,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2441 111),(R Z6970 u64 64),(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4757 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z5819,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,(R Z7560 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u79 Z315 79),Z3733,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1191 32),(R (R Z4858 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2021 111),(R Z6230 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z561 4),(R (R Z3982 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1387 91),(R Z5191 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2232 111),Z6562,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z882,Z4220,Z882,Z882⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5540,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u111 Z2487 111),(R Z7081 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3304⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3582,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z4777 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u68 Z1863 68),(R Z5851 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7658,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3794,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R (R Z4883 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,Z6314,Z2067,Z2067⟩,(R Z2883 u64 64)⟩,⟨⟨Z619,(R (R Z4014 u14 14) u78 78),Z619,Z619⟩,⟨Z1447,Z5284,Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),Z6654,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u57 Z3010 57)⟩,⟨⟨Z915,Z4298,Z915,Z915⟩,⟨(R (R u32 Z1631 32) u64 64),Z5586,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z4534,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),(R Z5699 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,Z7439,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3635,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R (R Z4815 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1928,Z6006,Z1928,Z1928⟩,⟨(R u53 Z2755 53),Z7718,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R (R Z4903 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u121 Z2126 121),Z6442,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2911⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1504 32),Z5362,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2428 111),(R Z6873 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4701,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1803,Z5794,Z1803,Z1803⟩,⟨Z2671,Z7502,Z2671,Z2671⟩⟩,⟨⟨(R Z275 u78 78),Z3692,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,(R (R Z4845 u14 14) u78 78),Z1174,Z1174⟩,⟨(R Z1976 u110 110),Z6129,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2787 117),Z7789,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3881,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1338,Z5158,Z1338,Z1338⟩,⟨(R Z2215 u47 47),Z6514,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4154,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5416 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6986,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3530,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,(R (R Z4762 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u4 Z1836 4),Z5830,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2714 u124 124),(R Z7604 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨Z1198,(R (R Z4871 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2033,Z6253,Z2033,Z2033⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z574 68),(R (R Z3987 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1391 91),Z5228,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,(R u57 Z2953 57)⟩,⟨⟨Z890,Z4228,Z890,Z890⟩,⟨(R u32 Z1608 32),Z5559,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2497,Z7095,Z2497,Z2497⟩,(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3587,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1114,Z1114⟩,⟨(R u53 Z1879 53),Z5858,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z7666 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3801,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),(R (R Z4887 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2072,Z6329,Z2072,Z2072⟩,Z2892⟩,⟨⟨(R u79 Z639 79),(R (R Z4018 u14 14) u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1469,Z5294,Z1469,Z1469⟩,⟨(R u46 Z2302 46),(R Z6685 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u121 Z3037 121)⟩,⟨⟨Z940,Z4378,Z940,Z940⟩,⟨Z1680,Z5673,Z1680,Z1680⟩,⟨Z2581,Z7197,Z2581,Z2581⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R Z4610 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),Z5703,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,Z7448,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3644,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R (R Z4820 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u46 Z1939 46),Z6046,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2759 53),(R Z7740 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨Z1316,Z5072,Z1316,Z1316⟩,⟨(R u42 Z2140 42),Z6462,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4041 u14 14) u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1511 32),Z5391,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2433 111),Z6889,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4722 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,Z5800,Z1814,Z1814⟩,⟨Z2677,Z7514,Z2677,Z2677⟩⟩,⟨⟨(R Z280 u78 78),Z3716,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1179,(R (R Z4850 u14 14) u78 78),Z1179,Z1179⟩,⟨(R Z2001 u47 47),Z6150,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),(R Z7807 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3885,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1372 91),Z5173,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2221 111),Z6533,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z840 65),Z4174,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1562 32),Z5525,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2454,(R Z7008 u64 64),Z2454,Z2454⟩,(R u111 Z3243 111)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3540,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1097,(R (R Z4766 u14 14) u78 78),Z1097,Z1097⟩,⟨(R u68 Z1848 68),(R Z5835 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u124 124),Z7635,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3776,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,(R (R Z4875 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2044,Z6274,Z2044,Z2044⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z583 68),(R (R Z4001 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),Z5256,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2250,Z6602,Z2250,Z2250⟩,(R u121 Z2977 121)⟩,⟨⟨Z897,Z4247,Z897,Z897⟩,⟨(R u32 Z1614 32),Z5565,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2506 u110 110),(R Z7117 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,(R (R Z4787 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u117 Z1900 117),Z5862,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),(R Z7677 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3826,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2078,Z6350,Z2078,Z2078⟩,Z2898⟩,⟨⟨Z645,(R (R Z4022 u14 14) u78 78),Z645,Z645⟩,⟨Z1475,Z5308,Z1475,Z1475⟩,⟨(R u111 Z2336 111),Z6739,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z952 91),Z4406,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,(R Z7247 u64 64),Z2599,Z2599⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4646,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1773,Z5730,Z1773,Z1773⟩,⟨Z2661,(R Z7460 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z225,Z3652,Z225,Z225⟩,⟨Z1157,(R (R Z4824 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u53 Z2763 53),(R Z7758 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3868,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,Z5087,Z1326,Z1326⟩,⟨(R u42 Z2151 42),(R Z6489 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4045 u14 14) u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1531,Z5397,Z1531,Z1531⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6910,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3202⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨Z2684,(R Z7530 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R Z302 u15 15),Z3725,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1183,(R (R Z4854 u14 14) u78 78),Z1183,Z1183⟩,⟨Z2010,Z6193,Z2010,Z2010⟩,⟨(R u53 Z2817 53),Z7818,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3977 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1376 91),Z5182,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,Z6545,Z2225,Z2225⟩,(R u121 Z2945 121)⟩,⟨⟨Z859,Z4190,Z859,Z859⟩,⟨(R u91 Z1592 91),Z5530,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2472,(R Z7036 u64 64),Z2472,Z2472⟩,Z3259⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R (R Z4772 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u68 Z1857 68),Z5842,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7647,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3784,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),(R (R Z4879 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2058,Z6302,Z2058,Z2058⟩,Z2859⟩,⟨⟨(R u68 Z590 68),(R (R Z4006 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),Z5263,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2267,(R Z6626 u64 64),Z2267,Z2267⟩,Z2999⟩,⟨⟨Z908,Z4270,Z908,Z908⟩,⟨(R u32 Z1623 32),Z5570,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3615,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R Z4792 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u117 Z1909 117),(R Z5867 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),Z7692,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z6370,Z2082,Z2082⟩,Z2903⟩,⟨⟨(R u79 Z734 79),(R (R Z4028 u14 14) u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1495,Z5332,Z1495,Z1495⟩,⟨(R u46 Z2351 46),Z6818,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u91 Z961 91),Z4415,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨Z2608,(R Z7361 u64 64),Z2608,Z2608⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z4506,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1739,(R Z5695 u124 124),Z1739,Z1739⟩,⟨Z2622,Z7429,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z176 1),Z3621,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z4797 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1919,Z5989,Z1919,Z1919⟩,⟨(R u117 Z2752 117),Z7707,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,(R (R Z4900 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u121 Z2121 121),Z6409,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2908⟩,⟨⟨(R u79 Z739 79),(R (R Z4034 u14 14) u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6851,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4686,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨Z2667,Z7481,Z2667,Z2667⟩⟩,⟨⟨(R Z254 u14 14),Z3689,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1163,(R (R Z4842 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R Z7781 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,⟨Z1331,(R Z5135 u124 124),Z1331,Z1331⟩,⟨(R Z2210 u47 47),Z6502,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u32 Z778 32),Z4126,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1548 u96 96),(R Z5405 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6977,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3506,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4759 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5821,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,Z7576,Z2699,Z2699⟩⟩,⟨⟨(R u79 Z321 79),Z3735,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1193 32),(R (R Z4868 u14 14) u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2026,Z6234,Z2026,Z2026⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z563 4),(R (R Z3983 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1388 91),Z5192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2233 111),(R Z6565 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 Z2950 57)⟩,⟨⟨Z885,Z4222,Z885,Z885⟩,⟨(R u91 Z1597 91),Z5551,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 Z2488 111),Z7083,(R u111 Z2488 111),(R u111 Z2488 111)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3583,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1107,(R (R Z4778 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u68 Z1864 68),Z5852,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R Z7659 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3797,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R (R Z4884 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2068,Z6318,Z2068,Z2068⟩,(R Z2884 u64 64)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4015 u14 14) u78 78),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1450,Z5285,Z1450,Z1450⟩,⟨(R Z2293 u124 124),Z6666,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u57 Z3011 57)⟩,⟨⟨Z916,(R Z4302 u124 124),Z916,Z916⟩,⟨(R (R u32 Z1632 32) u64 64),Z5657,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7165,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4542 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨Z2639,(R Z7443 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3639,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R (R Z4817 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u46 Z1933 46),Z6022,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2756 53),(R Z7722 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z5057,Z1311,Z1311⟩,⟨(R u121 Z2128 121),Z6450,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1505,Z5382,Z1505,Z1505⟩,⟨(R u111 Z2429 111),(R Z6877 u64 64),(R u111 Z2429 111),(R u111 Z2429 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3477,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1030 53),Z4702,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1805,Z5796,Z1805,Z1805⟩,⟨Z2672,Z7503,Z2672,Z2672⟩⟩,⟨⟨(R Z276 u78 78),Z3696,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1176,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1176,Z1176⟩,⟨Z1977,Z6130,Z1977,Z1977⟩,⟨(R u117 Z2788 117),(R Z7790 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3882,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1339,(R Z5162 u124 124),Z1339,Z1339⟩,⟨(R u111 Z2216 111),Z6526,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 Z2937 121)⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,⟨Z1553,Z5417,Z1553,Z1553⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6991 u64 64),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R Z4763 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5831,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,(R Z7632 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z335 4),Z3762,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),(R (R Z4872 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2035,Z6254,Z2035,Z2035⟩,(R u117 Z2836 117)⟩,⟨⟨(R u68 Z577 68),(R (R Z3988 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1392 91),Z5231,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u42 Z2243 42),Z6594,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z892,Z4230,Z892,Z892⟩,⟨(R u32 Z1609 32),Z5560,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2498,Z7098,Z2498,Z2498⟩,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R (R Z4782 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u53 Z1885 53),Z5859,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z7668,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3803,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),(R (R Z4888 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2073,Z6330,Z2073,Z2073⟩,Z2893⟩,⟨⟨(R u79 Z640 79),(R (R Z4019 u14 14) u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1470,Z5296,Z1470,Z1470⟩,⟨(R u46 Z2304 46),(R Z6686 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z941 u27 27),Z4390,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1689 65),(R Z5677 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R Z7201 u64 64),Z2582,Z2582⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4614,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨Z2658,(R Z7452 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3645,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R Z4821 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u46 Z1942 46),Z6050,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),(R Z7747 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3863,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1317,Z5074,Z1317,Z1317⟩,⟨(R u42 Z2145 42),Z6470,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4042 u14 14) u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1513 32),Z5392,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6892,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3195⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4726 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,Z5801,Z1815,Z1815⟩,⟨Z2679,Z7520,Z2679,Z2679⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨Z1180,(R (R Z4851 u14 14) u78 78),Z1180,Z1180⟩,⟨(R Z2003 u47 47),Z6162,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z7810,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3886,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1373 91),Z5174,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2222 111),Z6537,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z843 65),(R Z4178 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,Z5526,Z1568,Z1568⟩,⟨(R u46 Z2465 46),(R Z7015 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3244⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3550,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1098,(R (R Z4767 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5838,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7637,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3778,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1218,(R (R Z4876 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2052,Z6286,Z2052,Z2052⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z586 68),(R (R Z4002 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1407 32),Z5257,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2254 42),Z6606,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z2979 121)⟩,⟨⟨Z899,Z4250,Z899,Z899⟩,⟨(R u32 Z1617 32),Z5566,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2507,Z7120,Z2507,Z2507⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R (R Z4788 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u117 Z1903 117),Z5864,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z7680,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4892 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2079,Z6358,Z2079,Z2079⟩,Z2900⟩,⟨⟨(R Z650 u78 78),(R (R Z4023 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1476,Z5309,Z1476,Z1476⟩,⟨(R Z2346 u110 110),Z6784,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3072⟩,⟨⟨(R u91 Z954 91),(R Z4410 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1700 65),(R Z5684 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R Z7256 u64 64),Z2601,Z2601⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4662 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1776,Z5732,Z1776,Z1776⟩,⟨Z2662,(R Z7467 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z228,Z3671,Z228,Z228⟩,⟨Z1158,(R (R Z4825 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R u117 Z2780 117),Z7761,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3873,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1327,Z5107,Z1327,Z1327⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6490 u64 64),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4046 u14 14) u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1533,Z5398,Z1533,Z1533⟩,⟨(R u111 Z2438 111),(R Z6916 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4752 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z5813,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,(R Z7538 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R Z303 u15 15),Z3727,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1184 32),(R (R Z4855 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2012 111),Z6202,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2818 53),Z7835,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3978 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1377 91),(R Z5184 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2226 111),Z6546,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z2946⟩,⟨⟨Z864,Z4198,Z864,Z864⟩,⟨(R u79 Z1593 79),Z5531,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7038,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3292⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1102,(R (R Z4773 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u68 Z1859 68),Z5845,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7651 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3786,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1230 u96 96),(R (R (R Z4880 u14 14) u78 78) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2059,Z6306,Z2059,Z2059⟩,Z2878⟩,⟨⟨(R u68 Z592 68),(R (R Z4007 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1422 91),Z5266,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6630,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u57 Z3000 57)⟩,⟨⟨Z911,Z4282,Z911,Z911⟩,⟨(R (R u32 Z1628 32) u64 64),Z5571,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3616,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z4793 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u117 Z1911 117),(R Z5869 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),(R Z7696 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3832,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,(R (R Z4896 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,Z2904⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4029 u14 14) u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1496,Z5333,Z1496,Z1496⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6821,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,(R Z3077 u64 64)⟩,⟨⟨Z966,Z4490,Z966,Z966⟩,⟨(R u42 Z1720 42),Z5691,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2609,Z7390,Z2609,Z2609⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3412,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),Z4508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z5697,Z1744,Z1744⟩,⟨Z2623,(R Z7433 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3632,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R (R Z4798 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨Z2753,(R Z7711 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z3841,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2909⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4035 u14 14) u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 Z1501 32),Z5358,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2362 46),(R Z6855 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z4694,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1792,Z5748,Z1792,Z1792⟩,⟨Z2668,(R Z7482 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z264,Z3690,Z264,Z264⟩,⟨Z1164,(R (R Z4843 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z1974 u110 110),Z6122,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2785 117),Z7782,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3879,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1336,Z5137,Z1336,Z1336⟩,⟨(R Z2212 u47 47),Z6510,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4134,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5407,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6980,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4760 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z5826,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,(R Z7577 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u79 Z327 79),Z3737,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1196 32),(R (R Z4869 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z564 4),(R (R Z3984 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1389 91),Z5201,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2235,(R Z6566 u64 64),Z2235,Z2235⟩,(R u57 Z2951 57)⟩,⟨⟨Z887,Z4224,Z887,Z887⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5552,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u111 Z2489 111),Z7084,(R u111 Z2489 111),(R u111 Z2489 111)⟩,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R (R Z4779 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z7661,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3799,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R (R Z4885 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2070,Z6322,Z2070,Z2070⟩,(R Z2885 u64 64)⟩,⟨⟨(R u79 Z637 79),(R (R Z4016 u14 14) u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1453,Z5290,Z1453,Z1453⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6669 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u57 Z3013 57)⟩,⟨⟨Z917,Z4306,Z917,Z917⟩,⟨Z1659,(R Z5660 u124 124),Z1659,Z1659⟩,⟨Z2560,(R Z7166 u64 64),Z2560,Z2560⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z4602,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z5701,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,Z7444,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z207 65),Z3641,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z4818 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u46 Z1935 46),Z6034,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2757 53),(R Z7726 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,Z5066,Z1313,Z1313⟩,⟨(R Z2131 u106 106),Z6453,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1507,Z5383,Z1507,Z1507⟩,⟨(R u111 Z2430 111),(R Z6883 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨Z35,Z3481,Z35,Z35⟩,⟨(R u53 Z1032 53),Z4703,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1808,Z5797,Z1808,Z1808⟩,⟨Z2673,(R Z7511 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z277,Z3707,Z277,Z277⟩,⟨Z1177,(R (R Z4847 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R u117 Z2789 117),(R Z7796 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3883,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1369 91),Z5164,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2219,(R Z6529 u64 64),Z2219,Z2219⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z814 1),Z4166,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1555 32),Z5521,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z7000 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3534,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z4764 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5833,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2716 u124 124),Z7633,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3763,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1205,Z1205⟩,⟨Z2038,Z6258,Z2038,Z2038⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z580 68),(R (R Z3994 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1393 91),Z5233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u42 Z2245 42),(R Z6598 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z2955 57)⟩,⟨⟨Z894,Z4238,Z894,Z894⟩,⟨(R u32 Z1611 32),(R Z5563 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2499,Z7108,Z2499,Z2499⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R (R Z4783 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u53 Z1888 53),(R Z5860 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),(R Z7672 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3806,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4889 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2076,Z6342,Z2076,Z2076⟩,Z2894⟩,⟨⟨(R u79 Z641 79),(R (R Z4020 u14 14) u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1471,Z5297,Z1471,Z1471⟩,⟨(R Z2321 u47 47),(R Z6710 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z942 u27 27),Z4394,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z7233,Z2584,Z2584⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4638 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1768,Z5707,Z1768,Z1768⟩,⟨Z2659,Z7455,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R (R Z4822 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1947,Z6061,Z1947,Z1947⟩,⟨(R u53 Z2761 53),(R Z7753 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3864,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1322,Z5081,Z1322,Z1322⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6473,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u79 Z748 79),(R (R Z4043 u14 14) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1515 32),(R Z5394 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2435 111),(R Z6900 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3197⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z4730,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,Z5806,Z1816,Z1816⟩,⟨Z2680,(R Z7521 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z291,Z3721,Z291,Z291⟩,⟨Z1181,(R (R Z4852 u14 14) u78 78),Z1181,Z1181⟩,⟨Z2007,(R Z6166 u64 64),Z2007,Z2007⟩,⟨(R u53 Z2809 53),(R Z7811 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3907,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1374 91),Z5176,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2223,Z6538,Z2223,Z2223⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z845 65),Z4182,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1590 91),Z5528,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2467 46),(R Z7021 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R u111 Z3245 111)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1099,(R (R Z4768 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u68 Z1853 68),Z5839,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7638,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3780,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,(R (R Z4877 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2055,Z6294,Z2055,Z2055⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z587 68),(R (R Z4003 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1412 32),Z5259,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u42 Z2256 42),Z6610,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 Z2981 121)⟩,⟨⟨Z901,Z4258,Z901,Z901⟩,⟨(R u32 Z1618 32),Z5567,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7123,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,(R (R Z4790 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u117 Z1905 117),Z5865,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),(R Z7681 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4893 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2080,Z6361,Z2080,Z2080⟩,Z2901⟩,⟨⟨(R u79 Z732 79),(R (R Z4024 u14 14) u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1481,Z5312,Z1481,Z1481⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z6792 u64 64),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,(R Z3073 u64 64)⟩,⟨⟨Z956,Z4413,Z956,Z956⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z7338,Z2602,Z2602⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4674,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,Z5734,Z1782,Z1782⟩,⟨Z2663,(R Z7473 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R Z249 u14 14),Z3675,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1160,(R (R Z4838 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1966,Z6094,Z1966,Z1966⟩,⟨(R u117 Z2781 117),(R Z7762 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3874,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1328,Z5108,Z1328,Z1328⟩,⟨(R u42 Z2160 42),(R Z6492 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u79 Z752 79),(R (R Z4047 u14 14) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1535,Z5399,Z1535,Z1535⟩,⟨(R u111 Z2439 111),(R Z6945 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3206⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4754 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R Z5815 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R Z7545 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R Z306 u15 15),Z3729,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1186,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1186,Z1186⟩,⟨Z2013,Z6214,Z2013,Z2013⟩,⟨(R u53 Z2819 53),(R Z7836 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3980 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),Z5186,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2228 111),Z6549,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u57 Z2947 57)⟩,⟨⟨Z871,Z4206,Z871,Z871⟩,⟨Z1594,Z5533,Z1594,Z1594⟩,⟨(R u111 Z2485 111),Z7048,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3293⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3570,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,(R (R Z4775 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u68 Z1860 68),Z5846,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z7654,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1231,(R (R Z4881 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2064,Z6309,Z2064,Z2064⟩,(R Z2880 u64 64)⟩,⟨⟨Z599,(R (R Z4008 u14 14) u78 78),Z599,Z599⟩,⟨(R u91 Z1423 91),Z5278,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2290 u106 106),Z6646,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3001 57)⟩,⟨⟨Z913,Z4290,Z913,Z913⟩,⟨(R (R u32 Z1629 32) u64 64),Z5582,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7150,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3617,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z4794 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 Z1913 117),(R Z5870 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z7699,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,(R (R Z4897 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6378,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z2905⟩,⟨⟨(R u79 Z736 79),(R (R Z4031 u14 14) u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1497,Z5354,Z1497,Z1497⟩,⟨(R u46 (R u42 Z2354 42) 46),(R Z6828 u64 64),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,(R Z3078 u64 64)⟩,⟨⟨Z970,Z4494,Z970,Z970⟩,⟨(R u42 Z1726 42),Z5692,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2610,Z7402,Z2610,Z2610⟩,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34113 ok34113)
