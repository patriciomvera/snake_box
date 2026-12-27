import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s38284 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099734106302) (lf 6125039690877872898070) (lf 155653)) (node (lf 105014031999119) (lf 1144013269854748677) (lf 999913479773749318) (lf 105014031999119)) (node (lf 516145) (lf 9150566944242804670516) (lf 516145) (lf 516145)) (node (lf 130307766132933) (lf 140754334236734) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1384593) (lf 3178789) (lf 999890387076431898) (lf 1384593)) (node (lf 3825541157) (lf 139647037456462) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 8855401037858544992332) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 1153009474932572172) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 3440987) (lf 999907979665391648) (lf 14026940557)) (node (lf 105015105904783) (lf 1144050653854679160) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 9372063008604333998182) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 6493974567954688507918) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563877015) (lf 136348502523909) (lf 7305793455477668479024) (lf 14563877015)) (node (lf 16577454265) (lf 7527109347266800336942) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043033) (lf 1022425977131155478) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 999881590580625428) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204359) (lf 3227907) (lf 7969741119849947774998) (lf 1204359)) (node (lf 1319065) (lf 1080966172666970117) (lf 140751447752784) (lf 1319065)) (node (lf 14161633475) (lf 9372080995515052818484) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 140752723771472) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3211569) (lf 140752387784730) (lf 13624270987)) (node (lf 3154468899) (lf 1080983766262743130) (lf 3154468899) (lf 3154468899)) (node (lf 1679437) (lf 9298239989218691383372) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 7969876222341210996748) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3457383) (lf 1153049058693939232) (lf 12013723795)) (node (lf 7583703057) (lf 9150395795362336374814) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 1022425976460066828) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 7674593210272011567118) (lf 974965) (lf 974965))) (node (node (lf 12550627475) (lf 1134993975837704199) (lf 1044931877553274928) (lf 12550627475)) (node (lf 1515577) (lf 1116988373153202222) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 1022418281220735008) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466033208) (lf 8560027921910960783380) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1220741) (lf 3244301) (lf 999903580947726358) (lf 1220741)) (node (lf 11342749859) (lf 963882479503720524) (lf 11342749859) (lf 11342749859)) (node (lf 56630151028807) (lf 1144016568389845050) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 6493893502061884063756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 25840603766799) (lf 3195205) (lf 1153012774809681952) (lf 25840603766799)) (node (lf 11879620749) (lf 1117018059967332359) (lf 11879620749) (lf 11879620749)) (node (lf 130306155323589) (lf 1135043453861691470) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 1153049057351761932) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147957909) (lf 3391859) (lf 6789194543922755797030) (lf 12147957909)) (node (lf 11289668610479358230546) (lf 8486421095098641645598) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 47834326425623) (lf 1022418280012775438) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 1153022669206519822) (lf 2056439) (lf 2056439))) (node (node (lf 10335977612) (lf 1135002771930857477) (lf 999917876880801848) (lf 10335977612)) (node (lf 105015911276699) (lf 9372080992216517935150) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 1022431475628900388) (lf 17114587295) (lf 17114587295)) (node (lf 9445854497302006923448) (lf 1153022669609173012) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 598021) (lf 3211543) (lf 8560262110191096102934) (lf 598021)) (node (lf 96218610196643) (lf 1144026463994478597) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416071) (lf 9371972912422530613306) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803301) (lf 6493929530858903093260) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973581) (lf 3211601) (lf 999900283083882528) (lf 1140973581)) (node (lf 34637770711055) (lf 1117024657037197317) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 8855473103149164445786) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 7969669057857863204878) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429708439) (lf 3359103) (lf 8560262118987189125158) (lf 14429708439)) (node (lf 3557072917) (lf 8855473070163815612446) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 1022408384810631188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 999913476015652878) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551816850382935736334) (lf 981883680853491719) (lf 122058542121022) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 8855355988668131672116) (lf 8523341855) (lf 8523341855)) (node (lf 140752388292768) (lf 1022418282294476848) (lf 140752388292768) (lf 140752388292768)) (node (lf 140754468946164) (lf 8560262109091584475156) (lf 140754468946164) (lf 140754468946164))))) (node (node (node (node (lf 155655) (lf 141304359002361) (lf 7231844335302459260950) (lf 155655)) (node (lf 7010483411371519295630) (lf 102263641718842) (lf 8560262136579375169606) (lf 7010483411371519295630)) (node (lf 4228259873) (lf 8855464075059188760628) (lf 4228259873) (lf 4228259873)) (node (lf 130307497435301) (lf 140752723673156) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646761) (lf 3309861) (lf 1153022670011826202) (lf 1646761)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 8412697194487219961932) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3195229) (lf 936836689597956128) (lf 7674638256168252850316)) (node (lf 7010555477762724118670) (lf 6641611579735509680158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 9372081028500401651824) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347121) (lf 7305631307199385174030) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416458905) (lf 837756401169678366) (lf 1153029268558086192) (lf 12416458905)) (node (lf 12819259543) (lf 8412553062806469427246) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 138003608682518) (lf 16711885001) (lf 16711885001)) (node (lf 16712130775) (lf 6051252713483388846100) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335435) (lf 3416479) (lf 7010555464011580047382) (lf 1335435)) (node (lf 2886000675) (lf 1116994971229945914) (lf 140751984623704) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 8412634134196832010298) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 15235530844) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3424565) (lf 7305649331493499338784) (lf 1155085)) (node (lf 1433771) (lf 1135026961187028997) (lf 1433771) (lf 1433771)) (node (lf 51132727140365) (lf 1135024762163740750) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 7969885229540465754124) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 1153018272636338212) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 837756397344473118) (lf 16174686383) (lf 16174686383)) (node (lf 16443449541) (lf 124809469067276) (lf 16443449541) (lf 16443449541)) (node (lf 974947) (lf 7010555459613533536270) (lf 974947) (lf 974947))) (node (node (lf 14698373275) (lf 1144001175831429150) (lf 7674701319752812838968) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 8855419035764380090414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126021967331868826) (lf 1022431475360464928) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905775456473) (lf 6789194534027151147028) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 122887) (lf 3211535) (lf 7674737329858134196246) (lf 122887)) (node (lf 125906229436579) (lf 1026932874287022156) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 7969633027961332547596) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3342661) (lf 7305703374689027883040) (lf 43433863667727)) (node (lf 96768433094796) (lf 1135032459483644004) (lf 96768433094796) (lf 96768433094796)) (node (lf 936861435992506508) (lf 9298140915524447191126) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2072813) (lf 7674512145478718750734) (lf 2072813) (lf 2072813))) (node (node (lf 1237015) (lf 3408249) (lf 1153018272770555942) (lf 1237015)) (node (lf 12148170899) (lf 1080950779504345118) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 1022431474152505358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 855762000700489742) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454287) (lf 1144009971924451374) (lf 1153049060304551992) (lf 18144022454287)) (node (lf 1126002723126591642) (lf 8043618184630142189620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967054545) (lf 140754334023716) (lf 14967054545) (lf 14967054545)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3326231) (lf 140747555438614) (lf 598041)) (node (lf 15503532199) (lf 119855827861582) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 9371981919621785370682) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 8559964867118130970636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731789) (lf 3408215) (lf 855771896305139744) (lf 2214731789)) (node (lf 91277957943850287122137102) (lf 1135039056419192944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434569) (lf 9298276025712291807322) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 1153003977508569102) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 3473791) (lf 1044957170481561638) (lf 2214797335)) (node (lf 101716973625493) (lf 9298239963929923944478) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1022425976996937748) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040053) (lf 999917874062229518) (lf 2040053) (lf 2040053))) (node (node (lf 122606352326811) (lf 1026919680147488820) (lf 1153049060707205182) (lf 122606352326811)) (node (lf 69823216607263) (lf 963869282075787316) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 140752723509296) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 140752387735572) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548875) (lf 17249067257) (lf 720658409925640214) (lf 548875)) (node (lf 8191210140627843072142) (lf 981886982408585274) (lf 1044957172629045318) (lf 8191210140627843072142)) (node (lf 3825606689) (lf 8855473082258443518004) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 124809469542470) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3227943) (lf 999907979262738458) (lf 1812045835)) (node (lf 15637749927) (lf 1117010364392734806) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 9298140910026889052236) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 1153018271025725452) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 3514795) (lf 999917875270189088) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 9297942726354516951070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761491) (lf 1022399588180606988) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 8560009904213916385294) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 963857190736281630) (lf 1153030368069730352) (lf 1269787)) (node (lf 16577454231) (lf 9297996778346138517550) (lf 16577454231) (lf 16577454231)) (node (lf 1794139) (lf 1022413882771505178) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 7305631310497920057364) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597603) (lf 3178761) (lf 1153018271696814102) (lf 1597603)) (node (lf 12013838499) (lf 1135009369739460666) (lf 140753058463836) (lf 12013838499)) (node (lf 13758931139) (lf 9298077849736501100602) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 127558584352872) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1207006482650996740) (lf 3473723) (lf 8560027928508030550048) (lf 1207006482650996740)) (node (lf 11745452195) (lf 1144034161180262490) (lf 11745452195) (lf 11745452195)) (node (lf 100344237589254090412032012) (lf 1135026961187029070) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194637) (lf 7969930265536739541004) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 3539307) (lf 1153029267752779812) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 8486340030305348829214) (lf 16174686353) (lf 16174686353)) (node (lf 134154915823812) (lf 1022398488803180558) (lf 134154915823812) (lf 134154915823812)) (node (lf 811059) (lf 999895883829346318) (lf 811059) (lf 811059))) (node (node (lf 10805797013) (lf 963865986829303854) (lf 882806688208945208) (lf 10805797013)) (node (lf 16711622825) (lf 9298185929530488422446) (lf 16711622825) (lf 16711622825)) (node (lf 191321265094732) (lf 138003608764448) (lf 191321265094732) (lf 191321265094732)) (node (lf 141303956185305) (lf 7969786154746709934100) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1171591) (lf 3490067) (lf 8560181045397803286550) (lf 1171591)) (node (lf 8412526037914533249156) (lf 1080976068271767559) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 8855419042361449857082) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205487591464) (lf 6493920523659648335884) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96217938927759) (lf 3391821) (lf 8560081971703559094304) (lf 96217938927759)) (node (lf 129753781928076) (lf 1080990361923141639) (lf 129753781928076) (lf 129753781928076)) (node (lf 1062963875027648652) (lf 9298194958719975735382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 5682272792713718054926) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 999903582021468198) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 9150548917749667250206) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 999906878945787918) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 918833285130780677) (lf 8560181067388035842110) (lf 34636831121423)) (node (lf 8389091381) (lf 9150422829054728552500) (lf 8389091381) (lf 8389091381)) (node (lf 14966988961) (lf 1022421580158320678) (lf 14966988961) (lf 14966988961)) (node (lf 2056411) (lf 7969885233938512265236) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3408159) (lf 6493974574551758274586) (lf 1253511)) (node (lf 15503581351) (lf 131950321729614) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 9298276008120105762874) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 6493974566855176880140) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436088337) (lf 3178841) (lf 7674728328156437577760) (lf 5436088337)) (node (lf 105015240155303) (lf 1144046255673950320) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 9371981942711529554020) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974385) (lf 7010456380421731205134) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 98965106622469) (lf 7674674293757002055728) (lf 3825410069)) (node (lf 1098979476296319124) (lf 7527082325669036064814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900403601495359512) (lf 1044959918052671508) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 1044957168870948878) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 1080962875541815348) (lf 999913479639531588) (lf 122606352326799)) (node (lf 140200551866543) (lf 1116991671688085556) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1022431476971077688) (lf 1859747) (lf 1859747)) (node (lf 141304358953183) (lf 6789095455934860443670) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 6789140491931134230550) (lf 1138821)) (node (lf 1297054836638023696) (lf 1035930175722176517) (lf 8560262142076933308496) (lf 1297054836638023696)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022435876628267088) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3260715) (lf 8560226083593100328986) (lf 10403029131)) (node (lf 12416589993) (lf 1144031962157006934) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 9298185946023162839116) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1153022669072302092) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3457381) (lf 1044923081460252704) (lf 10403094675)) (node (lf 3288719377) (lf 810734799580200990) (lf 3288719377) (lf 3288719377)) (node (lf 14698602707) (lf 1022408384273760268) (lf 14698602707) (lf 14698602707)) (node (lf 8892402629997261095088) (lf 8560027918612425900046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579283) (lf 1035914784774340638) (lf 999917876343930928) (lf 10671579283)) (node (lf 1107989974287270038) (lf 9150503890549486485550) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12765696388745191374874) (lf 1044959918455324698) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2039929) (lf 1153009475469443092) (lf 2039929) (lf 2039929)))) (node (node (node (lf 172037) (lf 3293449) (lf 999900282412793878) (lf 172037)) (node (lf 10773132748219717271556) (lf 112159112151116) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369609413) (lf 1035930175722340410) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243881) (lf 140754334580840) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187981) (lf 3375425) (lf 7674593220167616217120) (lf 1187981)) (node (lf 12550758539) (lf 1080989263820882020) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 1080990361923141710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177957) (lf 1153040261258608652) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876947) (lf 3441009) (lf 1153035864822644772) (lf 10268876947)) (node (lf 3557187619) (lf 9371783745845017919518) (lf 3557187619) (lf 3557187619)) (node (lf 134154513055892) (lf 1022407284896333838) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056437) (lf 7674674275065304383502) (lf 2056437) (lf 2056437))) (node (node (lf 87971266199692) (lf 1080959577006932014) (lf 936849883737489464) (lf 87971266199692)) (node (lf 1116994424494424216) (lf 9150666020136072118318) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587355) (lf 1022408385884373028) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302812360920) (lf 1153018271562596372) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 139271) (lf 3277077) (lf 999913476552523798) (lf 139271)) (node (lf 88859811084653856798556166) (lf 1135019264605519877) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 8486529196882861523002) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659657) (lf 999880490532110348) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 783705509597364358) (lf 3440975) (lf 7305739403486046912544) (lf 783705509597364358)) (node (lf 34637904994343) (lf 1135033558256893957) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 9372062999808240975958) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 6789077437138304417806) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671562903) (lf 3416479) (lf 1153030367398641702) (lf 10671562903)) (node (lf 3557187621) (lf 8486529181489698734110) (lf 3557187621) (lf 3557187621)) (node (lf 135804116066455) (lf 1022399588717477908) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 999907978457432078) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696838159) (lf 98965106835508) (lf 1153035866567475262) (lf 34636696838159)) (node (lf 4228341791) (lf 7896125296833490157620) (lf 4228341791) (lf 4228341791)) (node (lf 17248755873) (lf 124809469280294) (lf 17248755873) (lf 17248755873)) (node (lf 8389501021) (lf 999913476418306068) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1253509) (lf 3211553) (lf 7305631313796454940698) (lf 1253509)) (node (lf 3288670247) (lf 136348502523982) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1080976068271784012) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 7674566187574735667212) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879456911) (lf 3293529) (lf 1153029267484344352) (lf 11879456911)) (node (lf 131404458762415) (lf 1135043454465704056) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432137) (lf 9372081021903331885156) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510795824) (lf 8559982882616152113166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 119855827861509) (lf 7674701315354766327856) (lf 5973155865)) (node (lf 12819308723) (lf 8412526041208705155118) (lf 12819308723) (lf 12819308723)) (node (lf 14564384921) (lf 1022405086409916438) (lf 14564384921) (lf 14564384921)) (node (lf 8523817079) (lf 6493929535256949604372) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606218076311) (lf 1116991672695062580) (lf 140750642446404) (lf 122606218076311)) (node (lf 17114325151) (lf 9298122882434240004148) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 140754334187576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358756543) (lf 999883789738131478) (lf 141304358756543) (lf 141304358756543)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099733975230) (lf 6493974572352735019030) (lf 286725)) (node (lf 122606218043535) (lf 1144013270325116980) (lf 8560226107782356140102) (lf 122606218043535)) (node (lf 516129) (lf 9298140896832749518900) (lf 516129) (lf 516129)) (node (lf 130307766132901) (lf 1022431477776384068) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646737) (lf 3195173) (lf 7674638252865355120666) (lf 1646737)) (node (lf 7046766629) (lf 981902375571374166) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 9150548943038434689100) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 7231862344203410636812) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3473755) (lf 8560181050895361425440) (lf 11879587985)) (node (lf 105015105872015) (lf 1144052852273938437) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 9372081023002843512934) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363505) (lf 6789122473134578204686) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805780629) (lf 138547525812229) (lf 7674728336952530599984) (lf 10805780629)) (node (lf 12416508055) (lf 837765193437495342) (lf 12416508055) (lf 12416508055)) (node (lf 1777865) (lf 1022431474689376278) (lf 1777865) (lf 1777865)) (node (lf 7986798679) (lf 8559964871516177481748) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3260675) (lf 999890386807996438) (lf 1335431)) (node (lf 1319057) (lf 1080966174076698682) (lf 1044957173300133968) (lf 1319057)) (node (lf 8338874188302428700867) (lf 918836583800078394) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 140754334384208) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3244337) (lf 1153049058291286042) (lf 11476885643)) (node (lf 3959808043) (lf 1080983766396960858) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 9298276018015710412876) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 8560172032700990390284) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3506535) (lf 1153012775078117412) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 9297969747952281223198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352197) (lf 1022431474018287628) (lf 14564352197) (lf 14564352197)) (node (lf 958563) (lf 999890386271125518) (lf 958563) (lf 958563))) (node (node (lf 14698111123) (lf 1134993976576671774) (lf 140749300269104) (lf 14698111123)) (node (lf 3825639449) (lf 1135002771931119662) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066907) (lf 1022421579755667488) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543862660726840) (lf 6494001592850987663380) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1351813) (lf 3260685) (lf 8560145016600784257046) (lf 1351813)) (node (lf 99517145063587) (lf 981896878013235276) (lf 99517145063587) (lf 99517145063587)) (node (lf 47834057990211) (lf 8043744288718243676218) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454227497) (lf 7010402336126691033100) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 43432789811215) (lf 3227973) (lf 6789194540624220913696) (lf 43432789811215)) (node (lf 15906250917) (lf 1117018060974129252) (lf 15906250917) (lf 15906250917)) (node (lf 114912724033677) (lf 1144052852273938510) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 5903624714399380570126) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253525) (lf 3424627) (lf 7969786164642314584102) (lf 1253525)) (node (lf 1482931) (lf 9150503881753393463326) (lf 1482931) (lf 1482931)) (node (lf 65426780905495) (lf 855762001170251790) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 7231979438893234110478) (lf 2023651) (lf 2023651))) (node (node (lf 10738630796) (lf 1135002771930857479) (lf 140749837140024) (lf 10738630796)) (node (lf 1126004372998078634) (lf 7527109350565335220276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699612375) (lf 124809469263908) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854496202495295672) (lf 7674701299961603538964) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 204817) (lf 3227927) (lf 1153040261929697302) (lf 204817)) (node (lf 11342766243) (lf 1144026464464650316) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 8855473085556978401338) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 7674521151578461880332) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214731791) (lf 3244369) (lf 8560118000500578123808) (lf 2214731791)) (node (lf 91276186993368266130636814) (lf 1117024657909678192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 9298194960918998990938) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 675618015605342222) (lf 16175194343) (lf 16175194343))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 1153040263003439142) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 9150620975343705309214) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 1022413882368851988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 8560226076996030562318) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357615255) (lf 981883683873701940) (lf 140750239793214) (lf 88521357615255)) (node (lf 34638576082975) (lf 9150503893848021368884) (lf 34638576082975) (lf 34638576082975)) (node (lf 140752388227232) (lf 1022425978875985968) (lf 140752388227232) (lf 140752388227232)) (node (lf 139105000128748) (lf 1044916484390486036) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 548871) (lf 141304359002353) (lf 7305631311597431685142) (lf 548871)) (node (lf 8191075032088930599054) (lf 963872580610506757) (lf 1153040265150922822) (lf 8191075032088930599054)) (node (lf 466993) (lf 9150611980239078457396) (lf 466993) (lf 466993)) (node (lf 134705543946405) (lf 140754334285892) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7379454317793767374980) (lf 3326245) (lf 7674701303260138422298) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 1080981567239487574) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 8486484170782192386124) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 7969786150348663422988) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3244381) (lf 999913477223612448) (lf 1204243)) (node (lf 8781505959783715651750) (lf 6862972508620426952734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 9372081032898448162936) (lf 5839151171) (lf 5839151171)) (node (lf 132507057660081) (lf 7674566188674247294990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942553) (lf 918821190502694917) (lf 7674737344151785357360) (lf 14563942553)) (node (lf 12013854871) (lf 8486340039101441851438) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 1044959918186889238) (lf 16711884953) (lf 16711884953)) (node (lf 2040055) (lf 6125039689778361270292) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7674638250666331865110) (lf 1597579)) (node (lf 3422871587) (lf 1135009369000722437) (lf 140752388292696) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 8486421110491804434490) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 127558583386204) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1206973497100812292) (lf 3309881) (lf 7674584212968361459744) (lf 1206973497100812292)) (node (lf 1400995) (lf 1135026961187028999) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 1026940568519524430) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 999907978323214348) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3359083) (lf 7010591500505180471332) (lf 1220629)) (node (lf 132503030849705) (lf 7896044219945569435678) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564237461) (lf 1044959917515800588) (lf 14564237461) (lf 14564237461)) (node (lf 974931) (lf 7231916388498450808846) (lf 974931) (lf 974931))) (node (node (lf 102815008776339) (lf 810743599498428462) (lf 855785090444673080) (lf 102815008776339)) (node (lf 12416622761) (lf 9150566940944269787182) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967331803290) (lf 1022435873407041568) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775325369) (lf 7231916391796985692180) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 188423) (lf 3244303) (lf 7969885235038023893014) (lf 188423)) (node (lf 12148088997) (lf 1035940073541779532) (lf 12148088997) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 9298122885732774887482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 1152999579327774732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81604190059559036492267526) (lf 3162439) (lf 7674638256163890004000) (lf 81604190059559036492267526)) (node (lf 129754184630436) (lf 1144039658134208517) (lf 129754184630436) (lf 129754184630436)) (node (lf 8707800064226900869260) (lf 9150611998930776129622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941709) (lf 999880490666328078) (lf 1941709) (lf 1941709))) (node (node (lf 47830836387863) (lf 3424633) (lf 999900283486535718) (lf 47830836387863)) (node (lf 1532083) (lf 1134993975838097438) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 1022435872199081998) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 999903580410855438) (lf 2056403) (lf 2056403))) (node (node (lf 34636831121435) (lf 837768490630152197) (lf 999906882167013438) (lf 34636831121435)) (node (lf 9224227823600260169882) (lf 8412553066105004310580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248805081) (lf 1022413883576811558) (lf 17248805081) (lf 17248805081)) (node (lf 1007675) (lf 8560172037099036901396) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3195163) (lf 1044957169407819798) (lf 598057)) (node (lf 11745419427) (lf 125353251864654) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 9150666026733141884986) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 1153003977374351372) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473613) (lf 3424599) (lf 999903581618815008) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 1135039055815114759) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 9372081016405773746266) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 5903651735997144842254) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 3506559) (lf 140752387883046) (lf 3825410071)) (node (lf 134702591025317) (lf 9298275992726942973982) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 1022431474555158548) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 1153040261392826382) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 1035926877187244037) (lf 7674737355146901635140) (lf 88521357582479)) (node (lf 12819325103) (lf 981883680853704756) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 140754334122032) (lf 1876195) (lf 1876195)) (node (lf 1720444884832141374) (lf 1153049057888632852) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 286739) (lf 17249067249) (lf 999887088273063958) (lf 286739)) (node (lf 1318945) (lf 1026922976333217797) (lf 140752388145222) (lf 1318945)) (node (lf 1441185969377509408) (lf 9150620987438333214772) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074083391570215076) (lf 1044959921408114758) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812062219) (lf 3260711) (lf 8560181047596826542106) (lf 1812062219)) (node (lf 11879653541) (lf 1135024762163740677) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 8486529206778466173004) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 7231952416195958210572) (lf 1941707) (lf 1941707))) (node (node (lf 3422773267) (lf 3375461) (lf 8560262115688654241824) (lf 3422773267)) (node (lf 8781505959233624260750) (lf 9371729702649489375262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794259) (lf 1022401787203895308) (lf 1794259) (lf 1794259)) (node (lf 141303419117745) (lf 1153009475066789902) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738740763) (lf 981871589245796382) (lf 999913478297354288) (lf 50031738740763)) (node (lf 16577257623) (lf 9371783754641110941742) (lf 16577257623) (lf 16577257623)) (node (lf 51133398278219) (lf 1022418280818081818) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 7674566191972782178324) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7305739397988488773654) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1144016568389681159) (lf 140753059430504) (lf 12013887651)) (node (lf 15369543875) (lf 9371864826031473524794) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 17181728990) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 3506491) (lf 1153011675298037792) (lf 1155211)) (node (lf 12550791339) (lf 1035953267547095140) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 1080989262411497550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 8560226075896518934540) (lf 8389501029) (lf 8389501029))) (node (node (lf 1243022085866012676) (lf 3285391) (lf 7674737337554715590692) (lf 1243022085866012676)) (node (lf 1080961229026295952) (lf 8855274911780210950174) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761350267028) (lf 1022399588314824718) (lf 118761350267028) (lf 118761350267028)) (node (lf 679987) (lf 8560081961807954444302) (lf 679987) (lf 679987))) (node (node (lf 10805797005) (lf 981880385338818606) (lf 7674737348549831868472) (lf 10805797005)) (node (lf 16711622809) (lf 8855473078959908634670) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846287716428) (lf 1044959918857977888) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 141303956185273) (lf 792714904452071444) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1237127) (lf 3178773) (lf 1153030366324899862) (lf 1237127)) (node (lf 1368103) (lf 1080976069815566412) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 9150566947541339553850) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205353373736) (lf 7305577262904345001996) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 96217938911371) (lf 3440973) (lf 1153018272367902752) (lf 96217938911371)) (node (lf 129754184581260) (lf 1080990363466727526) (lf 129754184581260) (lf 129754184581260)) (node (lf 44535523139599) (lf 9150666042126304673878) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 5903633721598635327502) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777027746147745798) (lf 3219847) (lf 1153025969352065062) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 9298122870339612098590) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 140747018625038) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1153029266276384782) (lf 1728691) (lf 1728691))) (node (node (lf 17044242358287) (lf 918833288956182580) (lf 1153030369009254462) (lf 17044242358287)) (node (lf 1024053) (lf 9297996781644673400884) (lf 1024053) (lf 1024053)) (node (lf 17248805025) (lf 1022425978204897318) (lf 17248805025) (lf 17248805025)) (node (lf 2056379) (lf 999907978860085268) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3490079) (lf 6789122479731647971354) (lf 1384583)) (node (lf 8486285992611741450374) (lf 131948912164871) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 9372062984415078187066) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 6789122472035066576908) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3211609) (lf 882793494069411872) (lf 5436219409)) (node (lf 97318524477583) (lf 1144046255204073479) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 9298240002412830916708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 7305604285601620901902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 112159246352389) (lf 999900284157624368) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 810743595673223214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248486395928) (lf 1130531059751780372) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2007269) (lf 140752387686414) (lf 2007269) (lf 2007269))) (node (node (lf 122608365609119) (lf 1080962875676033076) (lf 8560226106682844512324) (lf 122608365609119)) (node (lf 140200551866527) (lf 1135006070466002996) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 138003608961080) (lf 1876069) (lf 1876069)) (node (lf 141304358953151) (lf 7010456384819777716246) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1204357) (lf 1157564759124410608) (lf 6789149499130388987926) (lf 1204357)) (node (lf 10805829785) (lf 1035930177802911802) (lf 1153040265822011472) (lf 10805829785)) (node (lf 13624713411) (lf 9298239976024551850036) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 124809469624400) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3408175) (lf 1153035864151556122) (lf 13624254603)) (node (lf 15637815465) (lf 1026940570734198874) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 8855473095452583051340) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 7969849200743446724620) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3359079) (lf 140748226527264) (lf 12013707411)) (node (lf 7583703087) (lf 8043591150937750011934) (lf 7583703087) (lf 7583703087)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107209818288) (lf 1153011674090078222) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671579275) (lf 1080950781048127518) (lf 8560262124484747264048) (lf 10671579275)) (node (lf 1107986675349635222) (lf 9298077843139431333934) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696388745191309338) (lf 1022407286104293408) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 66527500640313) (lf 6493992585651732906004) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3326217) (lf 8560117995003019984918) (lf 303109)) (node (lf 10773348921001831055364) (lf 112159246368844) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 1080966172667134010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 5460875833932270125068) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758505101) (lf 3473729) (lf 7969741125347505913888) (lf 13758505101)) (node (lf 11879669925) (lf 1080989262411497479) (lf 11879669925) (lf 11879669925)) (node (lf 114912724082885) (lf 1135033558256894030) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517101) (lf 140746884349964) (lf 16980517101) (lf 16980517101))) (node (node (lf 12147925139) (lf 3457393) (lf 140748494962724) (lf 12147925139)) (node (lf 3557187603) (lf 918821190637289502) (lf 3557187603) (lf 3557187603)) (node (lf 134154915709076) (lf 1022408384407977998) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007267) (lf 828740402936217614) (lf 2007267) (lf 2007267))) (node (node (lf 87971266199692) (lf 1080959577141149742) (lf 999913478834225208) (lf 87971266199692)) (node (lf 1531963) (lf 9298239972726016966702) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 1022418281489170468) (lf 14967070879) (lf 14967070879)) (node (lf 9445854497302812360888) (lf 7010591491709087449108) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 204807) (lf 3293461) (lf 8560226081394077073430) (lf 204807)) (node (lf 10847144904496058220550) (lf 1135019265209892940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 8855464078357723643962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 8559955859918876213260) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 783713206245908614) (lf 3457359) (lf 7674674284960909033504) (lf 783713206245908614)) (node (lf 26941189316623) (lf 1135033558995271782) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 9372081014206750490710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927727) (lf 7010438366023221690382) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429659287) (lf 3441021) (lf 999913477626265638) (lf 14429659287)) (node (lf 3825639461) (lf 8855464062964560855070) (lf 3825639461) (lf 3825639461)) (node (lf 9076798002144061571270) (lf 1022401787740766228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 8560181040999756775438) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551816850933027127318) (lf 963869282075574277) (lf 999917877283455038) (lf 10551816850933027127318)) (node (lf 8523341883) (lf 8043699249423435006004) (lf 8523341883) (lf 8523341883)) (node (lf 17248690337) (lf 1044959919260631078) (lf 17248690337) (lf 17248690337)) (node (lf 14020088513050675347548) (lf 8560226080294565445652) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1384581) (lf 3244321) (lf 7674566195271317061658) (lf 1384581)) (node (lf 3825541159) (lf 138546787237893) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1117004865827618892) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 720652912367501324) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 3342681) (lf 7674737335355692335136) (lf 14026940559)) (node (lf 131403519221903) (lf 1135043454599921784) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178579145) (lf 9150666050922397696102) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 1153006176531857422) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893333) (lf 125353386082309) (lf 855780692398161968) (lf 10268893333)) (node (lf 12416606359) (lf 8486313017503677579310) (lf 12416606359) (lf 12416606359)) (node (lf 14564384969) (lf 1022407285433204758) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 6789077440436839301140) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014032031887) (lf 1135006070465789957) (lf 140752388128836) (lf 105014032031887)) (node (lf 140200551768223) (lf 9371909858729212428340) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598382910851810972958756) (lf 1022431477373730878) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 140204310257855) (lf 8559982887014198624278) (lf 140204310257855) (lf 140204310257855)))))) (node (node (node (node (node (lf 548869) (lf 9445881521099197104318) (lf 6789122477532624715798) (lf 548869)) (node (lf 122608365592727) (lf 1144013270459334708) (lf 1153035867104346182) (lf 122608365592727)) (node (lf 4228325425) (lf 9371927873127721943092) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 124809469526084) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1384601) (lf 3227941) (lf 8560081968405024210970) (lf 1384601)) (node (lf 3825606697) (lf 1026938369496236037) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 9298122895628379537484) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 7969741114352389636108) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 3490139) (lf 1153030366995988512) (lf 14027071633)) (node (lf 131403384938639) (lf 1144052852743716988) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823225868432) (lf 9298276037806919712880) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507191877809) (lf 7010483402019495477262) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393365) (lf 783713205641134110) (lf 999906881227489328) (lf 12416393365)) (node (lf 16577405079) (lf 7896044228741662457902) (lf 16577405079) (lf 16577405079)) (node (lf 2040025) (lf 1022435872735952918) (lf 2040025) (lf 2040025)) (node (lf 17114800375) (lf 1153003977911222292) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597575) (lf 3293443) (lf 1153012774138593302) (lf 1597575)) (node (lf 1335331) (lf 1080966174210916410) (lf 140752388227152) (lf 1335331)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1044959922616074328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3309873) (lf 6493992592248802672672) (lf 13624369291)) (node (lf 3154468875) (lf 1117012563281772634) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 9372081008709192351820) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 1153029266142167052) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 3211625) (lf 6789194542823244169252) (lf 12013756563)) (node (lf 11879702697) (lf 9371756724247253647390) (lf 11879702697) (lf 11879702697)) (node (lf 14564352149) (lf 1022435872064864268) (lf 14564352149) (lf 14564352149)) (node (lf 958547) (lf 1153012773601722382) (lf 958547) (lf 958547))) (node (node (lf 12550627467) (lf 1144001175697211422) (lf 140752387964976) (lf 12550627467)) (node (lf 8120639541) (lf 9150548926545760272430) (lf 8120639541) (lf 8120639541)) (node (lf 122610245001371) (lf 1022424878290599968) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496542763149099064) (lf 7231871355800711905300) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1613957) (lf 3326221) (lf 1153025968278323222) (lf 1613957)) (node (lf 12148056227) (lf 1026932871938015237) (lf 12148056227) (lf 12148056227)) (node (lf 56630151012419) (lf 8486466146488078221370) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738633) (lf 7305550241306580729868) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43433863553039) (lf 3260741) (lf 7010555469509138186272) (lf 43433863553039)) (node (lf 15906250893) (lf 1135032458745249797) (lf 15906250893) (lf 15906250893)) (node (lf 130306155323533) (lf 8855419057754612645974) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 6124985643284297842702) (lf 1941733) (lf 1941733))) (node (node (lf 12147957909) (lf 3252619) (lf 999895885439959078) (lf 12147957909)) (node (lf 12550840499) (lf 9298077834343338311710) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 1022421578547707918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 7305766415188206534670) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 1135002772669693998) (lf 1044957171689521208) (lf 1302559)) (node (lf 1126004372998078618) (lf 837768491972378676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 1044959919126413348) (lf 140202699579551) (lf 140202699579551)) (node (lf 1024123) (lf 999903580813508628) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335889) (lf 3277079) (lf 122055857766422) (lf 335889)) (node (lf 11745435815) (lf 1144026464598868044) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 9150620990736868098106) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 7969669056758351577100) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288473615) (lf 3260753) (lf 1153022670414479392) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 1117024658043895920) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 9150666044325327929434) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 999881590177972238) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 3408255) (lf 1044926379995136038) (lf 1253401)) (node (lf 101716973740197) (lf 9298194927933650157598) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1022418280415428628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1153035863346249742) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 1026919677798285317) (lf 1044957172092174398) (lf 88521357615247)) (node (lf 69823216705583) (lf 9298077846437966217268) (lf 69823216705583) (lf 69823216705583)) (node (lf 140751985574048) (lf 1022431476434206768) (lf 140751985574048) (lf 140751985574048)) (node (lf 2089087) (lf 140747421220884) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155659) (lf 17249067261) (lf 7674566193072293806102) (lf 155659)) (node (lf 8191210140627843104918) (lf 963872583899070522) (lf 122059078991942) (lf 8191210140627843104918)) (node (lf 466977) (lf 9298185932829023305780) (lf 466977) (lf 466977)) (node (lf 9003074085041039229124) (lf 1022431477910601798) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1138699) (lf 3162407) (lf 999903581216161818) (lf 1138699)) (node (lf 11879653543) (lf 1080981567373705302) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 8855419052257054507084) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 999895883695128588) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3277149) (lf 8560226086891635212320) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 8855220868584682405918) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 1022395190134030348) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314385) (lf 720654011879129102) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139161) (lf 918821194462494750) (lf 999907980739133488) (lf 14564139161)) (node (lf 12819161239) (lf 8855274920576303972398) (lf 12819161239) (lf 12819161239)) (node (lf 16711885001) (lf 140754333909014) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 6493974571253223391252) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7969786155846221561878) (lf 1335443)) (node (lf 11208532131) (lf 1135009369605242938) (lf 1153049062452035672) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 8855355991966666555450) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 17181728860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3391803) (lf 738678305993293856) (lf 9887797105876965343236)) (node (lf 1532075) (lf 1135026961925505114) (lf 1532075) (lf 1532075)) (node (lf 51132458639373) (lf 1035947767908483150) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 8560181039900245147660) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182836929063844724740) (lf 3391851) (lf 7674674287159932289060) (lf 10182836929063844724740)) (node (lf 132503030849681) (lf 8043618172535514284062) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443449493) (lf 140752723214348) (lf 16443449493) (lf 16443449493)) (node (lf 974899) (lf 7305703364793423233038) (lf 974899) (lf 974899))) (node (node (lf 102815008776331) (lf 837765197262700590) (lf 999903583229427768) (lf 102815008776331)) (node (lf 12416622745) (lf 9298140893534214635566) (lf 12416622745) (lf 12416622745)) (node (lf 1126020317460381850) (lf 124805307924512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283625) (lf 7305703368091958116372) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 319495) (lf 3260687) (lf 891795195766030358) (lf 319495)) (node (lf 15369314469) (lf 1080976068271767557) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821732469624815622) (lf 9371909862027747311674) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 5534689831825006821388) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370651179753903570950) (lf 3342663) (lf 792721501521838112) (lf 81605370651179753903570950)) (node (lf 1062946280492531852) (lf 1144039658604183652) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1062963875027697804) (lf 9298185951520720978006) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 8559955861018387841038) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 3449251) (lf 8560118003799113007142) (lf 47830836371475)) (node (lf 1466531) (lf 8412679154799943008286) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 122055320952846) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 8560145012202737745934) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 837768495663366196) (lf 1153029269497610302) (lf 18144022421519)) (node (lf 483381) (lf 8486340042399976734772) (lf 483381) (lf 483381)) (node (lf 14967054497) (lf 1022418281623388198) (lf 14967054497) (lf 14967054497)) (node (lf 2072827) (lf 1153029266679037972) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3277083) (lf 140752387751958) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 125353386082382) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 9298239979323086733370) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 1153006176397639692) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957261) (lf 3473751) (lf 8560145022098342395936) (lf 5435957261)) (node (lf 105015240155307) (lf 1135039056553410672) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418185) (lf 9150621013826612281444) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 6493947546356924235790) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 3539327) (lf 1153049059096592422) (lf 5972893719)) (node (lf 828761849185206420) (lf 9372080983420424912926) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549287205854838808) (lf 124804502618132) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980549861) (lf 122055320895502) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282391) (lf 1035926879402246196) (lf 999907982081310788) (lf 105014166282391)) (node (lf 12819325087) (lf 1026919677798498356) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 1022421581366280248) (lf 1892579) (lf 1892579)) (node (lf 1720444884832075838) (lf 5903651740395191353366) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 548883) (lf 17249050873) (lf 8560009908611962896406) (lf 548883)) (node (lf 2214846489) (lf 1026922978548154426) (lf 1153049061244076102) (lf 2214846489)) (node (lf 1597507) (lf 9298194940028278063156) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 140752723689542) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3309863) (lf 1153030366593335322) (lf 2885902347)) (node (lf 12416524453) (lf 1135024762902249558) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 8855464088253328293964) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 7674674273965792755724) (lf 1941675) (lf 1941675))) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 1153040262600785952) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1022405085738827788) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 6493992582353198022670) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738707979) (lf 1026907585519583262) (lf 8560226095687728234544) (lf 50031738707979)) (node (lf 855785096216887446) (lf 7896125293534955274286) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 51133398278171) (lf 1022425977399590938) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023655) (lf 999887088138846228) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 3227913) (lf 7674674279463350894614) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1144016568994218042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 963872580610670650) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 17181925598) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758472331) (lf 3522875) (lf 6494001599448057430048) (lf 13758472331)) (node (lf 11745452171) (lf 1035953267681312868) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1117018059967332430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1153035863212032012) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243022086067363844) (lf 3375473) (lf 1153030367264423972) (lf 1243022086067363844)) (node (lf 1466419) (lf 9150422816960100646942) (lf 1466419) (lf 1466419)) (node (lf 134154915823764) (lf 1022401787338113038) (lf 134154915823764) (lf 134154915823764)) (node (lf 111830139851395718072385586) (lf 1153018271159943182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094669) (lf 1026916381612605486) (lf 999907981276004408) (lf 10403094669)) (node (lf 136901614280873) (lf 9150620984139798331438) (lf 136901614280873) (lf 136901614280873)) (node (lf 191323345494092) (lf 140752723378208) (lf 191323345494092) (lf 191323345494092)) (node (lf 141303956054201) (lf 999895884231999508) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1368199) (lf 3195157) (lf 7969930271034297679894) (lf 1368199)) (node (lf 56627600613411) (lf 1117004866700378188) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035937878814244998) (lf 9298140900131284402234) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404901) (lf 7674512144379207122956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6420178585566483398790) (lf 3457357) (lf 7010591498306157215776) (lf 6420178585566483398790)) (node (lf 1433647) (lf 1117019160351539302) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9298239994716249522262) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777031044749778950) (lf 3375485) (lf 7674737338654227218470) (lf 10256777031044749778950)) (node (lf 1482805) (lf 8855419026968287068190) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 140752723230734) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 7674737325460087685134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636696870935) (lf 918833285130780679) (lf 999913479236878398) (lf 34636696870935)) (node (lf 1564735) (lf 9371783757939645825076) (lf 1564735) (lf 1564735)) (node (lf 17248755921) (lf 1022431475763118118) (lf 17248755921) (lf 17248755921)) (node (lf 2072701) (lf 8560181044298291658772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3522847) (lf 7010483408616565243930) (lf 1646727)) (node (lf 1384489) (lf 131950455947342) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 7231844329804901122060) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956877) (lf 3227993) (lf 999906880153747488) (lf 9731956877)) (node (lf 131403519221927) (lf 1144046255808168048) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716465226540187664) (lf 9298276031209849946212) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992464) (lf 693632414114856974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 9060335621) (lf 8560118009296671146032) (lf 3825475609)) (node (lf 1098977826827436180) (lf 7896017207143898185774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777879) (lf 140752723279892) (lf 1777879) (lf 1777879)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 1116991671687872517) (lf 1153035866970128452) (lf 87421577519247)) (node (lf 12819226783) (lf 1144013269854961716) (lf 12819226783) (lf 12819226783)) (node (lf 57731139018789) (lf 1044959920468590648) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358887647) (lf 7305604289999667413014) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 7305658333195195957270) (lf 1597573)) (node (lf 10805829777) (lf 1035930175722176519) (lf 122059750080592) (lf 10805829777)) (node (lf 13624729795) (lf 9298276004821570879540) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1044959922079203408) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3457327) (lf 1153040262198132762) (lf 10403045515)) (node (lf 15637881001) (lf 1026940570868416602) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 9150621000632472748108) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1153025967607234572) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3408231) (lf 1044957170078908448) (lf 14161191059)) (node (lf 62125695688721) (lf 8486313008707584557086) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 1022418279878557708) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464106941382832) (lf 6789149494732342476814) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550660251) (lf 1116979578067157022) (lf 1153040263674527792) (lf 12550660251)) (node (lf 1107989974287171734) (lf 1035923578652573742) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584816600607743361050) (lf 1022408385615937568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164312) (lf 7231862348601457147924) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 565253) (lf 3178765) (lf 1153022669743390742) (lf 565253)) (node (lf 88255274414891845003001860) (lf 963882476215304197) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1116994970222968890) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 5534662810227242549260) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1679501) (lf 3522881) (lf 999890387479085088) (lf 1679501)) (node (lf 11879669901) (lf 1080989263955099748) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082829) (lf 1117024657037197390) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 1044957168736731148) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220755) (lf 3482023) (lf 140752387866660) (lf 1220755)) (node (lf 3959840803) (lf 7896125284738862252062) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 1022413881966198798) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 999900281875922958) (lf 2007251) (lf 2007251))) (node (node (lf 10738679956) (lf 1116988373152940039) (lf 8560226100085774745656) (lf 10738679956)) (node (lf 4228341787) (lf 9298276001523035996206) (lf 4228341787) (lf 4228341787)) (node (lf 17114587351) (lf 1022421580024102948) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302812229816) (lf 7674674278363839266836) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 335879) (lf 3326229) (lf 1153035863883120662) (lf 335879)) (node (lf 10847144907794660253702) (lf 1135019264605519879) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 9150611983537613340730) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1153002877862707212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 3490127) (lf 7969822190140798730272) (lf 783713206178758790)) (node (lf 34637904994319) (lf 1144040758115811430) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758518798) (lf 8486529214475047567450) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735119) (lf 7305586271203111387150) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546515) (lf 3473789) (lf 8560226090190170095654) (lf 10671546515)) (node (lf 3825639445) (lf 9150611968144450551838) (lf 3825639445) (lf 3825639445)) (node (lf 8191327264458147414166) (lf 1022405086275698708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 1153030365788028942) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551816850933027127310) (lf 963869285364187188) (lf 8560262132181328658494) (lf 10551816850933027127310)) (node (lf 4228243487) (lf 8412634130898297126964) (lf 4228243487) (lf 4228243487)) (node (lf 140752388292816) (lf 140752723427366) (lf 140752388292816) (lf 140752388292816)) (node (lf 1153060609606975724) (lf 1153035863748902932) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1646725) (lf 3277089) (lf 999887088541499418) (lf 1646725)) (node (lf 7046766631) (lf 138547525812302) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1135019264605536332) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 999887087601975308) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 3359067) (lf 7969885240535582031904) (lf 10805715085)) (node (lf 105015105904807) (lf 1144050653720461432) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948557) (lf 9298240003512342544486) (lf 16174948557) (lf 16174948557)) (node (lf 13577312604388730732592) (lf 6051252710184853962766) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 126452897726469) (lf 999903582692556848) (lf 10805780631)) (node (lf 12819308711) (lf 9150395804158429397038) (lf 12819308711) (lf 12819308711)) (node (lf 16711885015) (lf 1022408384944848918) (lf 16711885015) (lf 16711885015)) (node (lf 8121147479) (lf 7010438369321756573716) (lf 8121147479) (lf 8121147479))) (node (node (lf 122606218076303) (lf 1135006071070359604) (lf 1153049061109858372) (lf 122606218076303)) (node (lf 1144019321196232862) (lf 8412697181293080428596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678058756990325784612) (lf 138003609010238) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 140203773386943) (lf 1153006177068728342) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 7010483406417541988374) (lf 90119)) (node (lf 122608365592719) (lf 918836587625283642) (lf 999917877820325958) (lf 122608365592719)) (node (lf 4228325409) (lf 8486529193584326639668) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 1044959921273897028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3260709) (lf 1153018271965249562) (lf 1646745)) (node (lf 7046832169) (lf 1026938371845161046) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 9371909871923351961676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 7231916387398939181068) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3539291) (lf 7969930276531855818784) (lf 14027202705)) (node (lf 131404458745999) (lf 1144052852877934716) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 7231844330904412749838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877013) (lf 810734803405406238) (lf 8560172052492199690288) (lf 14563877013)) (node (lf 12819259559) (lf 8043618181331607306286) (lf 12819259559) (lf 12819259559)) (node (lf 1777817) (lf 124809469149206) (lf 1777817) (lf 1777817)) (node (lf 16712130791) (lf 7674539170375017906196) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3326211) (lf 6789194535126662774806) (lf 1204363)) (node (lf 2617548835) (lf 1116994970222804997) (lf 1153049061915164752) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 8043699252721969889338) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 140754334449752) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3277107) (lf 6789140497428692369440) (lf 7453250302387237781643)) (node (lf 10994520702000933650442) (lf 1117012563415990362) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59929625501773) (lf 1117010363385823310) (lf 59929625501773) (lf 59929625501773)) (node (lf 1663147) (lf 7674737324360576057356) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 3309929) (lf 8560081973902582349860) (lf 14161240211)) (node (lf 11879702673) (lf 7527109338470707314718) (lf 11879702673) (lf 11879702673)) (node (lf 14161584277) (lf 124803965747212) (lf 14161584277) (lf 14161584277)) (node (lf 958515) (lf 6789194530728616263694) (lf 958515) (lf 958515))) (node (node (lf 14698111115) (lf 1144001175226662919) (lf 1153049059767681072) (lf 14698111115)) (node (lf 8120639529) (lf 9298122879135705120814) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868874) (lf 1022425977802244128) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141303956300009) (lf 7674593213570546450452) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1105927) (lf 3162383) (lf 999906879482658838) (lf 1105927)) (node (lf 15369281699) (lf 1026932874152804428) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 8855401027962940342330) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 7674485122781442850828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43432789794827) (lf 3293509) (lf 7231916398394055458848) (lf 43432789794827)) (node (lf 15906152589) (lf 1135032459349426276) (lf 15906152589) (lf 15906152589)) (node (lf 1062963875027697860) (lf 9150566962934502342742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484301) (lf 6493920524759159963662) (lf 16980484301) (lf 16980484301))) (node (node (lf 1482901) (lf 3375481) (lf 8560081975002093977638) (lf 1482901)) (node (lf 12148170915) (lf 981871586225799198) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 1022425976594284558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023603) (lf 7674701296663068655630) (lf 2023603) (lf 2023603))) (node (node (lf 18144022454295) (lf 1144009971790233646) (lf 140752388030520) (lf 18144022454295)) (node (lf 1126004372998013082) (lf 7896044232040197341236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144036915530088606) (lf 140752723410980) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1040507) (lf 1153025968144105492) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598033) (lf 3293463) (lf 1044917583902113814) (lf 598033)) (node (lf 127005338443943) (lf 117656804573262) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 9298194943326812946490) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 999881590043754508) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957263) (lf 3342673) (lf 7674701306558673305632) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 1135039055815114757) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 9298239996915272777818) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 8559964868217642598414) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 3441023) (lf 140748629180454) (lf 1677910037)) (node (lf 99517816152213) (lf 9150666011339979096094) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1022421578950361108) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 972855591012335630) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 1026919677798285319) (lf 140752388079678) (lf 105014166282395)) (node (lf 69823216705567) (lf 9371864822732938641460) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 1044959919931719728) (lf 827491) (lf 827491)) (node (lf 1720444884832141422) (lf 1044957169273602068) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 286731) (lf 141304358969585) (lf 7969714098252183502870) (lf 286731)) (node (lf 8191210140627843104910) (lf 981886979388424197) (lf 140750776664134) (lf 8191210140627843104910)) (node (lf 401441) (lf 9371972909123995729972) (lf 401441) (lf 401441)) (node (lf 9003074085041039229092) (lf 122059079049286) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1006739467) (lf 3211559) (lf 1153025968546758682) (lf 1006739467)) (node (lf 12416524455) (lf 1117010364258517078) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 9150566957436944203852) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 8560081960708442816524) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 3318163) (lf 1153035864554209312) (lf 1812111379)) (node (lf 8781505959783715651726) (lf 9150368773764572102686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 1022398488668962828) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 999887087736193038) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822190145161576596) (lf 86870478929950) (lf 8560181059691454447664) (lf 7969822190145161576596)) (node (lf 16577454247) (lf 9150422825756193669166) (lf 16577454247) (lf 16577454247)) (node (lf 16711884953) (lf 1022405086678351898) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 6789122476433113088020) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3383707) (lf 999895884366217238) (lf 1597587)) (node (lf 11476967587) (lf 1135009369000722439) (lf 17181687900) (lf 11476967587)) (node (lf 13490495683) (lf 9150503897146556252218) (lf 13490495683) (lf 13490495683)) (node (lf 1908841) (lf 17181925468) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482449645572) (lf 3440955) (lf 999889287967440928) (lf 1207006482449645572)) (node (lf 1400971) (lf 1144034161046044762) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947140) (lf 1080983764853276750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 1153030365653811212) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243006692703223812) (lf 3457387) (lf 8560118002699601379364) (lf 1243006692703223812)) (node (lf 16174686377) (lf 8412553054010376405022) (lf 16174686377) (lf 16174686377)) (node (lf 16443285653) (lf 140754333827084) (lf 16443285653) (lf 16443285653)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 95666571952174) (lf 7674728341350577111096) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 9150611976940543574062) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 124809469231136) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238713) (lf 7674638249566820237332) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 581639) (lf 3326223) (lf 999907978994302998) (lf 581639)) (node (lf 15369412773) (lf 1080976069681348684) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 8486484160886587736122) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 6124985642184786214924) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81605370723237347941498886) (lf 3375437) (lf 999895885037305888) (lf 81605370723237347941498886)) (node (lf 129754184630412) (lf 1144039658738401380) (lf 129754184630412) (lf 129754184630412)) (node (lf 1062962225558880396) (lf 9150621006130030886998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 1153002877996924942) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256524826167014998022) (lf 3473785) (lf 1153022670817132582) (lf 10256524826167014998022)) (node (lf 1466515) (lf 8855401012569777553438) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 124809469083662) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121431) (lf 837768495797583924) (lf 999907981678657598) (lf 34636831121431)) (node (lf 1024059) (lf 8855274923874838855732) (lf 1024059) (lf 1024059)) (node (lf 17248805073) (lf 1130504672680280102) (lf 17248805073) (lf 17248805073)) (node (lf 2089211) (lf 7674737328758622568468) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3359007) (lf 1153049058022850582) (lf 1187975)) (node (lf 15503515811) (lf 126452897726542) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 9372026955618059157562) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 6051252709085342334988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288604689) (lf 3490135) (lf 1153025968949411872) (lf 3288604689)) (node (lf 97318524510351) (lf 1144046255204073477) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 9298194966416557129828) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788341934) (lf 6789095451536813932558) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214797333) (lf 86870478536709) (lf 7010591507102250238000) (lf 2214797333)) (node (lf 1098979476296319140) (lf 6862999539014284247086) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601495359512) (lf 124809469132820) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 140747018567694) (lf 2072821) (lf 2072821))) (node (node (lf 122606352326807) (lf 1080962874132037637) (lf 8560181070686570725444) (lf 122606352326807)) (node (lf 17114325179) (lf 1035926877187457076) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022425979412856888) (lf 1859779) (lf 1859779)) (node (lf 14093884496544902529086) (lf 6493947550754970746902) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 1153009475603660822) (lf 77978150488493595035746308)) (node (lf 2214846481) (lf 1026922978682372154) (lf 999917878491414608) (lf 2214846481)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 140754334302278) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3326247) (lf 999913476820959258) (lf 9597722763)) (node (lf 15637749925) (lf 1144031961552699397) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 9150611993433217990732) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 828739303424589836) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3424613) (lf 122056528855072) (lf 10134659219)) (node (lf 3288719401) (lf 7527082316872943042590) (lf 3288719401) (lf 3288719401)) (node (lf 1728659) (lf 1022407284762116108) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 7674584203072756809742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404224882845061103626) (lf 1035914782559158279) (lf 1153035865627951152) (lf 10404224882845061103626)) (node (lf 1107989974287270054) (lf 8043699246124900122670) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696388745191374922) (lf 1022431474957811738) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023639) (lf 8560009907512451268628) (lf 2023639) (lf 2023639)))) (node (node (node (lf 106501) (lf 3260681) (lf 7969822184643240591382) (lf 106501)) (node (lf 1351717) (lf 112155421147141) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 981886979388588090) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243913) (lf 140753059471464) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758472331) (lf 3350935) (lf 6789149504627947126816) (lf 13758472331)) (node (lf 12550758563) (lf 1080989262411497477) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 1135032458745249870) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 8560262104693537964044) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876947) (lf 3408241) (lf 8560226089090658467876) (lf 10268876947)) (node (lf 3959857203) (lf 9297996769550045495326) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070428668052) (lf 1022405085873045518) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023669) (lf 7305739393590442262542) (lf 2023669) (lf 2023669))) (node (node (lf 10805747853) (lf 1035923580867362862) (lf 1153030368606601272) (lf 10805747853)) (node (lf 136901614280857) (lf 9298194936729743179822) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967070935) (lf 140754333990944) (lf 14967070935) (lf 14967070935)) (node (lf 136904835801273) (lf 8560081965106489327636) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1630343) (lf 3227925) (lf 936831192039817238) (lf 1630343)) (node (lf 10846892702916925472774) (lf 1117004866834595916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 9371927876426256826426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 7969660049559096819724) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 711647915559436422) (lf 3408207) (lf 7231952427191074488352) (lf 711647915559436422)) (node (lf 26941189349391) (lf 1117019160485757030) (lf 26941189349391) (lf 26941189349391)) (node (lf 43435743043599) (lf 9298276023513268551766) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735143) (lf 6493929531958414721038) (lf 8523735143) (lf 8523735143))) (node (node (lf 87421443301523) (lf 3391869) (lf 999907980068044838) (lf 87421443301523)) (node (lf 31339638579237) (lf 9298140884738121613342) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 891790797719519246) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870927) (lf 918833289090400308) (lf 8560226103384309628990) (lf 34636696870927)) (node (lf 4228341807) (lf 918833285265195060) (lf 4228341807) (lf 4228341807)) (node (lf 14564335777) (lf 1022435873809694758) (lf 14564335777) (lf 14564335777)) (node (lf 8389566557) (lf 7969930269934786052116) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1187973) (lf 3178785) (lf 7231844337501482516506) (lf 1187973)) (node (lf 2751782949) (lf 136348368306254) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 981896874993238092) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 7305631306099873546252) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805715087) (lf 3277145) (lf 8560172043696106668064) (lf 10805715087)) (node (lf 105015240155279) (lf 1135043453861691397) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 9372063007504822370404) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992432) (lf 999883789201260558) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 117656804573189) (lf 1153022671488221232) (lf 5972959257)) (node (lf 1098979476296204436) (lf 8043591159733843034158) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885015) (lf 1022401787874983958) (lf 16711885015) (lf 16711885015)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221))) (node (node (lf 105014032031895) (lf 1116991671687872519) (lf 1153040265016705092) (lf 105014032031895)) (node (lf 17114325167) (lf 8043744285419708792884) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 140752723574840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887615) (lf 7674539171474529533974) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 7674593214670058078230) (lf 1138823)) (node (lf 1319071) (lf 1035930177937129530) (lf 1044949469739319376) (lf 1319071)) (node (lf 14161600707) (lf 9372062981116543303732) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1130531063778312272) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3522863) (lf 140747823874074) (lf 11476787339)) (node (lf 1400875) (lf 1035947770123173978) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 9150666036628746534988) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859787) (lf 7674728317161321299980) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3424615) (lf 140752387833888) (lf 10403111059)) (node (lf 7583703081) (lf 8855247890182446678046) (lf 7583703081) (lf 7583703081)) (node (lf 14698569923) (lf 1022421578413490188) (lf 14698569923) (lf 14698569923)) (node (lf 9445818463007429755056) (lf 7305658328797149446158) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698143899) (lf 1134993975837704197) (lf 122057602596912) (lf 14698143899)) (node (lf 1107989973884518550) (lf 1080959575597367342) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466164280) (lf 7674584206371291693076) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1155205) (lf 3195149) (lf 7674701301061115166742) (lf 1155205)) (node (lf 10773348927599102173188) (lf 963882479369502796) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 47834058006599) (lf 1135009369000886330) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 5903597691702104670220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3547567) (lf 8560036935707285307424) (lf 1171471)) (node (lf 11476967565) (lf 1117018060839911524) (lf 11476967565) (lf 11476967565)) (node (lf 112713566560397) (lf 1135039055815114830) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974509) (lf 140752387670028) (lf 1974509) (lf 1974509))) (node (node (lf 12147925139) (lf 3506545) (lf 1153049058962374692) (lf 12147925139)) (node (lf 3959840787) (lf 8412634118803669221406) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1130500273023090702) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 8560117990604973473806) (lf 2007219) (lf 2007219))) (node (node (lf 10738679948) (lf 1116988374160179246) (lf 1153035866164822072) (lf 10738679948)) (node (lf 94905178124557991190806554) (lf 9372062977818008420398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967038111) (lf 1022425978070679588) (lf 14967038111) (lf 14967038111)) (node (lf 9187586568371679461560) (lf 8560117993903508357140) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 335877) (lf 3162391) (lf 999917874599100438) (lf 335877)) (node (lf 10847144907794593103878) (lf 1135019265344110668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 9298185936127558189114) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 5903633720499123699724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3178833) (lf 828750298540867616) (lf 1187857)) (node (lf 25841409253391) (lf 1144040758250029158) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920480632667160590) (lf 9298185953719744233562) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 7674521152677973508110) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642899) (lf 3506557) (lf 1153035864956862502) (lf 14429642899)) (node (lf 31339638464533) (lf 9298185920734395400222) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1022407285298987028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 7969930266636251168782) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551816850933027094542) (lf 981883680853491717) (lf 1153040264614051902) (lf 10551816850933027094542)) (node (lf 8523341871) (lf 8486421107193269551156) (lf 8523341871) (lf 8523341871)) (node (lf 122060287901856) (lf 140754334040102) (lf 122060287901856) (lf 122060287901856)) (node (lf 1153060609606975724) (lf 999917874464882708) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1253521) (lf 3326241) (lf 1153009475872096282) (lf 1253521)) (node (lf 3288670245) (lf 139646433083397) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8412679180088710447180) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 8560009903114404757516) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3391835) (lf 891800693324169248) (lf 11879456909)) (node (lf 96218744414351) (lf 1144050653250650119) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 9298276032309361573990) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 6125039686479826386958) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 131950455947269) (lf 1153025970023153712) (lf 12416393367)) (node (lf 12819308695) (lf 9297969756748374245422) (lf 12819308695) (lf 12819308695)) (node (lf 14564384921) (lf 1022413882503069718) (lf 14564384921) (lf 14564384921)) (node (lf 8523800679) (lf 7674521155976508391444) (lf 8523800679) (lf 8523800679))) (node (node (lf 122608365592731) (lf 1135006071204577332) (lf 7969930297422576746566) (lf 122608365592731)) (node (lf 516153) (lf 8855419039062914973748) (lf 516153) (lf 516153)) (node (lf 107598678076771388835266596) (lf 1044959920871243838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099734106334) (lf 6051252714582900473878) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p38284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ba9d3c0b9059d0ede3a087d30e724e841db87bd1bf2062c2068db6876f19841db93a718be0f3460653a7876e19849d2c3d327470f3c5e553a18e821ce43dc818d0f7534be34c871b1c4634bc081808b2536014470b8d5709aa29b29cfc58b0f794e7654e8a9b01154e6e4418832a7331d2c39c8534906f20dc097893310b14e5e23193958ae64b4603692d111ed4e469c88834a72723d49c8c94511c534be71186a3008a00fc2658e0b1a5e12945234885928a22129c7cacd159e022a9c6c33101154e2e0c6808aa7130ca49c3c6e7061d4e160b581790a8d4e0e28c841f08a54e061cf8397023e05fc0b1453b84fe08e2299c5330e7a14ea9b7c7d10b5616a434d936ea6c34d842d686a90a42147c15782ab00654dfe20f84190a614df61a9835126294c963e786ed26494dee3e7878d0dd2200292cc7cd24b14ce699c880091d7253447553799222237289ed1fb0bea44f29bbc6d10f0224aa9bac10701154dce45f88b4924324f449053598d221a349ac47e98f8e1e041ed87e88ac713842b153718dee0c54185536f8e8a201a9b5c6910d1a4daa9b6c3cf18394dae1fc8670a6d3203499b52ef8bd24bba9b3c77f0dae1f9a9b2c27106194d8e07c80d6a6c31a7c3a785aca6bf111c30c530f905e4c3a1e3c2b30fa60fac1e3523f8fa648fa98bc299077148f623f808aa477125c91d52398fa648e41e4923d06a20d4c98b535da5a201b291cc7d30d4e0adc15c9238a4971f4c925535b852e19da455c90f11554cce2ba9332a6b31e443ff535782b2022a9aac6bd0e294d4e36887e6925f24bc34553518dca1ffa9a7c5130b4d49ce0d49272a69b111c7ac534b8f1e1ffa4abc7c50f021faa414c82912ad4d2627286f8a4e71f4c939524d8fa649329a3c6bf09fa1332981c7c9091a1adc981534585661aa29a1c439098d4d063ea881aa67f1cfc3a98534a6771b2c99d533d855a4cee05e82cea6731d1c1e148fd92c623f2987c7c90b361664340930e8fdb1f1c3f653378fa6496a932c7d30ede499299ac6dd0fd925860648f4a905f1f144b08965105e20a44aa88ff0b36166433e87250fb54cce288855ea6630674988c3ed0fa64c42997c7d306960fb41e252538fa6494a996c5150a2e00ca995c79702c20e7a2b1c3150df115762b187450ab94ca63e3877f0dae1fa230ec5e90c394c9e2ba85dea64b0fc4400532387ee2002990c2910516183a924c5ed0be209ca495d2490fcd2416417892b0d1520ae4158904a63f161c045531d8d6e4c6e2d7926d8f8e4c6c3ed8955105e23f44b0926ca637123c36e87c70e421c943f392810b2d4c664ac88fea62f127424d8032a62b126424a80328fc71db436287d30fc54a0694088fea5cf1b2c9735313a5e2259a988c34b07954c3e39587e6a61b17bc2f88032a6171e043f348d5927a2352984c95712b224da983d24512694c162888560a607259441488ff12c220bc4aa85af0fb61c942cb53018da24bfe3e387e8a5fb0d2c96ec7d307da0acc96e52fb87da4be6156834b0fa64b7297bc5eb0d8a4aa297ac0bd05994b6696c8960a5e71a74165489f8ea61592416c82d113d4bc64a6891e925b24b434552ef888e1872476c921127a23b2976c2d125d703fc19952e98fde4b5417252e7817a0b42972c67f0d121be416b84daa5c70c5416547e78f8e1f9a970c5750ac14b7e0c683b8a5bb06741e552db91fa4b664b18954913b24f444e52d78f8e0a8c1f282eb0fde4b5644e893d12d14b4e06e80db004e01fc0b152d1926620da967c34f0eaa048c1cc52cd883211521bbc043051608b4128436d86da1cfc1bb52cb90aa4b264a98878823b14642d4411b823a046c3aa52c7868a0f0a962c79702c54b0e1a18398a46f1e5491b52c188ea141295fc5d30ba21c6a95ed2bd21860a2486852bd850a0a1c87152bba576444c2379106a57711c4236910ca57301040c2808aa56f17b431086a8a56b1ddc1b852af80ae4aba959c05505520aac13952b1851a0a2c16552ada55a43dc233910ca55f107422952ad88de11ac87852aba46a11642398475098d4aa63e982ad0d514a76154929ca54f09e414390bea54b0154147808aa547169435452a185521b2c94fc4970d514a76375830ca537015c23c808aa5334484379910e986b114461a52978bda1f3c3c68754a52b06dc1ba529389061ecc3868676a5232284441c9531105232e4a888caa51f17842ee822104464a3627c808aa517087c2e085e0a5130f8c943c0c903b91f7e3e686c10eda1f7a942c48301154a0e2c285e0a50320a44b2527f82c2157a93ec34506e949ee3b79266a4f31f343f152778bd6183293ac7970ea949ce28985a8a4e31f4424b85aca4df051c0de526d8f8e1b7424787e70e56165a45ec82d117949ae23e87b8a4d3064c1df52678f9a499636487e2a4c7093c930c5eb0872184a92fc7d3055a0f2292ec7d306960f0a456c9591159496e36492598ede1f7a92bc47f0ced49563e388fd11fe20bc414895512ca1f6c33d87e6a4a70ab41e3525183260a8c2cc8733077d493e3e98191249b0ab4925c34b079149263458965125b256449652478eba0e943d0524592c62582921c14706e14906415896aa47f06a491ec5ad0ea60f2291dc5130b5948e62d6851f0a4200ca91bc5ed0dd609c43165235883a116a338c791100d19be33780890ce1) (ReplayFast.packedGroup 6 0x4d8e0289362a75b17b49d6533d8d964cf23e6c6bd27d90ede3e683b6a707015c9c1538985524e229a8c7cf26a14d2e3e7934aa58b014c962525b8f9a496a990c5eb26414b3602b92cca8771b74985411d8fa20472963c7d3258d4a4e14e929284e70154139445780ae115a22dc05708b5115602b845488a7015c229445980ae116291ac0572469200e3e7880290031f3c40048058f9e20123ffc7cf0ffd201e3e788068ce31f3c33845ab8fa216aa2d4c7d10b510f2e3e983ca8b4f1f442d345ad8fa216b29a7c7d1269d1f863e687e0846b17c411a44238bde108a06cc05101b1037602880dc8c5b17b4316416380a6058a06dc05101b5035602880d481af014406b460f8bd6183a308c5eb0c2118ae2f6862a8c5317b431446278bda189a312c5ed0c49094602182508877011421d43c38fa60f0a1e2c7d307890f263e983c88c2717ac30947dd8f9a1f72a14c051285150863e29420a83b1f14a0e523b8fa248eaa05c043281523d635c88f4a7d71afc9f5524980aa4922a1cc0c9088e3cb240ec81d002d16060798580a86f03bc07990daa86b1044890458188c21602a19c0d5013e50c605086a8825b01b40968855106550be8b686f322bd50b622b85ef083e1d5228ec51b0a3a00caa15c6a10d3e029c98653afa75e0e5a920c5b9093d237636b861a8fdf1f1c36e84db0fde490446e542981f65092a13c41d08a9509605080d6a847014402a830ca8431f243e58c54a83f1d9c33087b8a83b1f243e38ceaa837015c2ae54198be21a8412882cca73f1da49cf5417a38e5056208911ea4ff1dfc3c08cd0a4d716fc93f51539e9e0b6c8a943b187660ec2306c76724d61832a09c4fd0b6e127aa08c7890ed215dc3de50ada1e617d485647c3855a06cc16747c18f821cdc3e153cb8b1a4f2aa07c7690a261d521d8c3b1011550363c5866d07621eea7c8cf931d8613547c8540b80e6008c12854099fb23b2c26a8fd2a80f3d2c8ea84d5239d50163b485890f71500e9228912a7eb010402285850a654fb601f804509fa13429f3d3ed27ea4f7c9f3540187420db29f3d3e7079e27329ffc65b0dc61c5a9fec3ef27b94fee3b487baa7f314242cc48db927a236a9fbc041007e070a9fac3d327d94fce0d781baa7e300fc02182d0a7df1a9c26753eda7ce27f49ef8a2d879a28b29efc03f00864f7a9f5c03f00860ca415482cca7cf1dac9f353e98d3a1c6a9e7c46d279d4f9e020804306860ebc1b953e584ee376a9e7d3cf00d94f8e17782f707954f8603693cf01614f7e15682d0a7bb1b9440053ad8dc6189a9cdc5130a714e463c48e278afa1ee270bc5850f7137e63c587b891eb17ac47a491f923e253446c48f58ece198430643b7876e0104022874b0e7223d24a0c5770ab5246649e891891eb161429b487f8dae186241ac945106a01b2352c8e7043222dc43f458189ea4e4403643b78b021ce43a093ad076e19b434c86a50e3625049e986f11b6e23d43db8df89c1701b49cd82389bf310346fc4847908e254443b821891eb388c39c874127a636dc07887991c4e11b40bb84f511c6251447a85728b031ce43a093ad076e19b434c86a50e3625049e9865b0de21e647118db701e216043de8e2702ee382c22c8e1701f24f62705ce231c4e11b43a587410a7a15c447a894511c613dc7058e170ac203e4717c17f0115382e9668e0b094638ba2c0d3dd0b02022c07c8e170a9a38d29eec4591c2e03e49e553db85e209ca9ecc3b301154f4e9d08dc90f794f36478885f92a2217a9e5c58f011537260c48dc89283014402b93cb0f6e4f3470b93d28e6b25644a087349c2f388c70b84d51aad4f4e3a5805300ae1d042b08a671c4e14fc70b53cd80a636329dec4d50a7e299a352c3b70cda4eb438893cd27a61a943a087390f7a1d2c95c8534906f20dc0364ddf84324ef443146a59c4e37ac3a587410d4a1a64029805100aa015c6c68d571bbe0c3470b856105b614fc4d853d791e621564a98854a7a70edc388810527a54f562348572a7a737ac2078db6a7a301b405593cfa76220ca9e6c7110f6e4f3c0828df9279a37aa9e7c7b70e2219b46fc8deb2796022c0c593cd882236da9e5c05500a61d043a6839aa59304340a8483fa59220fa9dac3db27694f260298055073d4f1e3b18943929a250c39a53c58a06022a9e1c94511e94f064a88846a77f23d49dec94510f54eee3bf86d70ac210f43f793130c314ee651893b7879a27fa476c7830a8a23b430c53b587ae2f029d9c8e12763254c41f53af840a0e6a9d0c18b1b93040c04543b7876e4eb43a487410d321ce438b87150f764e8414c8107275e372404592a500ae189c50a8adaa75f4ebc6e4c043008a38e46e485f51c154ebe08387390e821eec14c93a101164a9434c87490e82189c02b87d3142a0f3c50f4a159c72377c30b8e16876f4eb43a487410d321ce41db8a150cc21c5c38a860d0f76183c14c8107008a022c9d787d307a60f3c12789cea75f1f4c697ca31079a093c4ff4a15a75a1a646978a15053219b438b53ad8e821a6439c866b0e2a4ea624087b8942b0edc352869927521c6c50a8ac71592022c08082ce942b1f4c6f583cf081e285c50a8db72757041404553a9876e1f4c9d483cf142e28549c653a9876e2b1c564938c9a5f0edc3a087390f7619b43358df9081a102c6db8deb0e22)) (q (ReplayFast.packedGroup 6 0x2182a97c6df25fd3c160e98f04aa5b0a0c9ae43c586960fbc1e2552b90862162a94c07f0665549e18a8412aa4b4f342b755238ef21faa4a6c3f1129953fe3c594feaa4309c41cf551fa76602b2a8ec11f02c5546e0c8925eaa330d2ca8b5459875e5162a8bc2ad078554564b5895f0fda1fac33d87210fb5544e3c883ef1001544634e83caaa1f0d2c3aa54ff8ed653faa86c77925b1542e3bb87548e5b241c415937312d61cb2928c6df24a154261d08370aa0f1a241df472d87ce1fb43f586830e5a0efaa82c3e90dbe1fb2a2cc34328b1540e3b887dc925f1e44376892eaa030d34139493d87c60a8c49e54ff875e1ef2a7ec343075e0dbaa7dc2a9059d53e6154830ea9ef0aa435454f581d202c270bc7851c2d53ce37683f1100d53c61278374a9df051c95a54ed85260ccaa75c48f0dc2137aa74c6e90c5920b618b84128d1720b4345545f8eea517a96cc7db25b21faaa73c7851005539604b8032a9c71e1c3164bb38dbe2ecaa70c24f0c1d537e1a283c4905f20bc3f554dd8eee051c29b52638ee6498aa6dc8e70f41536606486e105cd535e35382cea9ab123c06486e109b5253637682b31299534e3bb81470a6953463b984730875533e29a85330ee610eaa66c5110a69532e96d859aa99310c429854c7817a051c0e154c5868a0dc2a61c3e12669530682f81cd1ed152fe2ed85d5222152f612794bb8d8a184a91cc1a9247152e624b94a2a96f0d143aa54b58d9602f426854b3905625ac3f552558ef21d6492a54b18d661d7c3ed54af813e0372963c2ad258d52b615b82b985724cb2a55c1470a6552a612282caa94f125c9a753778cae4ddaa52c78d0dd21ffaa51c6cb017a133292ad2550b2e19f434087db25b21f9aa50c3e10fd5527e48c85f6a93b18bc21e8624a937159c3ce54998a2614c2a4bc6eb0c49525607d830ea92710642295491838e151aa47c0bb01155236374878d0c5a18941488678a917088c2f254898a2214c2a43c1c72089521621d8530a907443c88284d51e25520645f842ca8ff4c642cb547d884e22dc036547b8eb617daa3cc8e5128d51de88a91050a7e405a306c6670c1951d639a8964a8e70e841b75471813a03522c4c7690b121ef2a37c829129151b614e8672a8d71d6c319879ea8d30a7433b54678b0a1da43dc48ef891e142448e892326324de4477859f09be074c2a4546585660f0a8eed11320c2073c8ee5463813a03729bbc6c326ed42ee85d861722255186a0b91a4a8bf093c1b7545da08a14fc8ef545b851209ec46e54598ed60dc2a2bc77324ed515621c85110aea1dcc29854538d864d0aa28c09d26c5513e04e80d6a89b1bb4a25c7850ffd512624b85a6a88f1bb49a554458dda2012a21c6b70fb54e063619380a8831b1c92c543f8eb250ce35b85af27f24b6c3ed541981f6036aa07c8db12054ff636387dca7f314242d7848d0b2d4f8e78981cf1dd14f8614d8672a7b7123c2cb53bb891a166a9c0c77326ef10e493b53618b6e14642d3535f85460efa99cc1cd22094c8e14d8676a5d323ac2a252e581f2036a8b1d1630c2e482a96bc41908ad05360a5814d103a209a969c7c7277516060278580a59300dc9f052ab8fa24d82935c7c726ed49a637092e4a4a31f1c9744dc987c649424b1c051286525662f5941891db17a44764953a7924e02306c5eb0c1925463c1935e929b1f3c99c494b8dbe4b5a4a2c057255524f63e5926891bb17a446e493b8f2e49aa499c7d1281d24c63e793fc925f1f3c99149298fa64f8a493c04b259121fe2f4887e923701549ed49178532372248ac7c727f114ee01d853a9223014c96945f78bce17da30cc5e90c3108ee01d823a847b00ec11e4239807608e2214c03d0851109e01e8426885700f421540af806e02ba055c037015502b601b80ac816300dc05841538096054a0a8c04b02a105560258154829f012c0a74131807204c2065c0490195033e02480ce819b01240664259809a096212dc04d04b5095e026825684bf013412f4135807204d2216c03d085908fe01d823e84bb013412e4133807204ca097c039025d112e027844a889b013c2264449809e11223f5c7c70fd5186e2f4861a91a32564468490f92b22452472c963123521be4b1886e854f24cc15348239266208a462c9331189224e4998892910f24cc44348439266210a426c9331099230e49988e49043251441048bf928a230a448c9451121218e4a2886290af251442b4875917e21d208ac911022923be48888ee90e724444394909927a24ba47dc93d1275239e4a6894a9153253445448c9929a245a45bc8b71191233645b8928918322dc47d48a7916e239a452c8b7119922664878926912b243c452488d921e2252444c90f1111207e4a9881e90d7254c484485192a6230241dc95310d520764a8881c90732544446468b92621a2a1a0c8a706810a9e44c82a6822b214408a406d907601b2419c83900d920c6419806c904f20c40364017904e005a411c823002d209641280169043208400b481f903e005aa1ec2370bfd22d645a88bf12da4bfaa13c96511ff256447f859ea66b1f1c99a43bf8f960efa3edc7c50fb5166e3e4859a8b3f1f242cf45978f92165a2ccc7c90b3116763e4859c8bf3179c2fc45fd8bce17f22fdc5e70bf517fe2f385fea84b015ca1353ed80a250929eec7cf27b9) (q (ReplayFast.packedGroup 6 0x4940d7455987721e64a92815280bb012c02e8ee88aab4b442b643a98d1a1a54187405d809e01347ae8f250752187c31086230b1201743dc87ab0f7501766aa8d57009a3c940278f5d0752188c2c4861f00ba15547b5838b2b4659b22aac04d1e4a0e0c7a083a9071a3d3c9bd855880bb01740268f2507063d046aa8d57009e3d741d486230b12187c7ba83771e3615547b58ac10f3627dc1af8ecf0a4e56022aac04d1e4a01741bb8f1b1aaa355c0278f5d0752188c2c4861f1eea0e2c3aa95a30a4a15522c4c04f1eba013479283a90c3e3dd4311805d1aae355439f877307060ddc7a08f1b11563dacad1852d0aab3d4c4de8ece875301740268f25009e3d740298d571aaa0e4c1c583831e820ea42a8855528223dac3b983772cd63c6c4558f7487533d040268f25009e3d7496b8f530b121da43b983771e3659ac7ba88ab0bea3dac4f3852d075159ae148966a8b13013c7ae92d71e8201347928d57285a11dc23c85891ed62b041bb966d8d8a49da560cf751ea63c6c3088ac0acd711e433a48ab8ee61da4560879b1ea627dc29783a986be3b3a02ec04d1e4a013c7ae8d571aaa1ddc02e838b0aa9017602e8777009a3c940278f5d1aae35541c9838b0eaa1454229405d828e013c7ae84791eea11dc7b58355009a3c94004805b00ba3b3c098885b11560e0c1d48f4095831e6c2fa8ac095ff231447b49bd86be17d44f34559809a3c940278f5d0c3e09c47ba879b15fe0f7c4de45558aaa15643aa56698ec21d7c5bc566784a20ddc14b8626accb184c14b9276acc71b2c16856138eb6584ab30c0f728e11c2e38587050d51597e24b85aaacbb0644b2dc5090b3d536ea6d8966acb30fbc3385657ac06251ab2ac6b30c6651caa85c5112a15594e20687a08e3f167c415896b28751c7638f868d0e39594635e84fd0e2925462f48950ac9f05f40b152dba5b61672a37c7db28de1e72b26d0cb21ce101486d564b91ca2552b24c95d11f61bd2b23c5190ab559163c5950eac871b14167564189161362b1fc63f0f39543e3e9950eac7b259c473879caad30aac1579568a4c31dcc930563b8b6e0472b1cc5b7289158de3ce94790c3158d63cf963391ce24e2b18c6550dc61c52b17c6e5269558b6a9e92feac5716e43ff56298e8a14543dc962788fe10eab12c6570f7d588e223943b12d2588646d84d8ac3f1f3c3c8961d86861d52b0dc43911e9586631793808573203492c42b78ea60adc15c83c8a4c71b2c931547392d2259c48c88e70bf21e7c11b9472ac0f581c4b45617849e1b141655615921e24daaadd55b12cd584e31f85f6a93f243c4a4494fa93e253ab08c1470a71564e16982cf048a564ab07c51329a558360a3836cac1702f40e056098c6217dab03c8fb0ded58163a287beac0749143f35601828e5162affd3070fcd50f6212943ca9c31b14a7055fda60e1bd2afdc3f902c557e633693e7011557de20291e6aacb074cab247ab8f6e1eac1c186268243048c0908754abeb1bac18554e3abc2209a352c10d0261132e346869b0995134633994e30cf11326268869309910d4607886a509e10ade1a882b7079157ce44488c6abe3185c12c55ef806210ec3b995ed848e57ae362860eabd303c443d82192bcf0714ab155e5800e02b2af1c8a5112d578642f8839029e095c0e282d501a9577e34a86a70999577638386ff0d51567e23f86bd2b3d21a64528868abb7105c21355d9809e012c82755d78dd2201a44ac833112a0c8aaeac92f06655676ace8880aba7109cae8c8b71089573e3c883f91005573620691bea2c7458c9165529810a54a2ae5c14f0026095a424c849276202aaae4c33305320a6c3e055c785320ccaae2c47908b1570e39b87450a6957063c887feab7f1a3434d84cca9ef1b2ca7b55bd916e2172addc1732af156e63c88802ab6f45fc1ff9176ab6b1edc33b55b388ca20d2ad8c08906654cae1a1955c913f1e5c0b0889f265556be3ca86eb04e2189aad6c6930d4e0b2aad5c6c90ee31dc493c44c5897a131435455a9898a1afc282439d850200ec025816b26b90e561ce87470729569e14e84850f6e19e2ad2c173021a14fc0a943a98f360ea2ad1c5230a521d52ad0c6cb099d567e300843aab3b20e412c559b90b25666443823eab2f04943aa5595821a04baac9c2af006556463d4867909fa140c21d80252479563e04680aaab1b08c4128558b8c0a0942ac4c6070cf1561e098800d015555fe0348067001e004cabf556baad608e2ac2c8430161560e1c2837b0ea956061c58754aaff02acabed52b025d55ee113823aaaf3043c09755778aae114a493c92710c255d642a812eaae70034056557180d201ac11e956b026955be12d956d90722202ab5c88910b555960479564857f1b1435482bf0c1d55a61a48032aacf023c0675565819a21249d880acaac7025c07a80d6aac31d443a1839aaabf0a4c128555d8f160e5a91ec0452479334662283cf19a1556e473879eaab304440a7555781ca038c865555581260332aa9c0f101ce3c02aa8c863029d553e01c803d00763e72aa6c2a90619552e13c825caa931e543165547844e096aaa2c77f26524c4c43f5543825200caaa0c2a305cd4b5e23992d6aa7f1dfc994946b2a7b239c4b3553b844e08e2a9ccd712a6f0d846e255358fa60d2c93a553381ee036aa98c13110aa) (ReplayFast.packedGroup 6 0x565c05281aeaf97073479e57c987de4972bc1c3492f054df698a937d03420f22bbfc32929f508763c2977e8437087410d808aaf8f032437083e925fe25a444e88db05d61a2426f538b85324e2abe2c6eb0c515f0e14d8678af831dcc30857bf88ea1162b9dc47f2e755ef607684a5085a574405857bb8a4e14bc3aa57b98a7e04440a957b783ea513abdac20328315ece025816d10695ec613e85f52af55b3e3b3860ea86303e406c96cf28615ebe03580650162574421457ad8022033abd5c2b5060a50c2bd4c05504de00cabd3c61f08a95e9607d97a383fa513abd0c57d0ab95e7e3038250af3b0a24bcdc17910695e6635f8718af2f05e43cd8572af2b00f445f88350016109abc9c0f928e15e461af8134af1f210c486578da91a19babc5c1c92d914bce34692f2847701a4033823aaf13009421d578781f60362942c29b25095e1605280a30d515d763b9975caf070d1c01946098982182421d54d1ab8614d429994d10ac112be35b848d0b5e12ba9d5c17d27555e0623384a315ff2bfc213577f901e4d42a5bc7d3296d5df692f92a92ef706940d0930caef30c6c37b53fd8eca4ff2bbbc47508a90c4635d925886130c4434e8308aeeb1b5417357738cae56ba5dfcbbf246e3402455c6c111555dc67b4853f1eb15dbe48c85fea8cb0d2ca325769aed20772b04c6ad2c115db607b944eaed714642e185a6aed321cc4b5576781923d92903cf69242e135490357658dc61892bb1c4470c6623b2b51c10d2d4556560b39594a58b4b142a98754aec3155c0b1575fa7625c9abaec6b90c1d5d6e3b48120aeb3223412e556baad604c2acbc1272b2d5d5e2549753811e5d4abaac66f24c31b0c93055d385c2574aba9c0e101595d461138256ae9f00f4233935c907f20fc056574d88ee022aba5c09301995d261019562ae8f07c4ab15745a6ba5d0e43e8218ae8311ac41a573f81f6035aae9c61704b90b4e25295d32dd50b26164869505a55cf60a9886908995cce20b97332b495b9e0c596e6aaeb15bcaba88f2ae77181c33a4aff95fe15b2b9cc47508a55cde0c6970cae6b03dc06b573390c221442155731acda0942302c7770c095cbe39b838506e15cb6086816710ae04bab75c0ed2dd55cae25480acae5312a4b93c0910159377e0b481c71bbe0542b92c29d01155c8e28985acad47059cb51572183c65472b8fc12102c55c760c692a487230e241c88754ad4704bc429885f2d455c6e23b8452ae330434b6657178946109ab8ac1f52dd15c4e08b820102c55c461c083790ea95c3e14b929aae134ec442897089353144c2d449a593522694045570d853a0ee2b85c5250a5a560ab84c4ad084e00440565707809e56cab82c01b0042022ab7dc019003e022a1b5c36b06ca1d520fcc1f92df5005600a800d095a574c0565703883610eaabfc04f082e51f211dc06b2afe08ec442888710822164055800d025d5c061b28250adff0a7433a56fd82de55e2b7dc54f2dd15be641a8009025d5bde303843aadeb03c40738f02ade70b8406540cd89aa0332b78c1d32aa920de01c8836addf00e40b9846d106d5bb60fd9470add7129405656798d7e59e2b74c1812a395b9e01f80fd0115547e23380e7094a023ca8f84f285df0bbc17d86a8adcb07e4a8e56e38a7e0542b70c4790c3e5092ac4c47f2b114efe10c93bf0ad9181630283768473089c4448238adbf0134232861710665b76446825aadb705a408881c71bbe053ab6cc10f2daf05cc09793d70ad9154e2a9812302c55b5601580d8ada709dc113823cada30a7414a860ead9f027c17780d8ad9b0864965812ea92711cca495285820e4a12b65c2f304e600a406c56c98126032ab63d2b112360e62b62c40d081e37826f6c40d080637b2b61c09d26195ae635096b8ad830ebcb4256bf80a60154ab056a580a201bc18983329b775a946dd83611ac95af60718d48ad7749143f556b985a25aa416756b78de636a2b5ac6c90e7649e2b59c4a501da02c2b58c1672d4704340a74c9d881a37d2605c631193930262f585ed180e302c31a8c089c0f10346b24e039c06381c2338e1ca7cb5a8c9f28dc4ad5f0d84a9d56ad8e1e19bab55c09101555aa62f585f12abd5a9e07980e51a915a26b448c12ad4b0d741ad8d5ead470a0c13e8db89c0711bc2358e02ad4300ec141846f009a382e1138e0aad3b5a74418569f81d203c46915587906a20c442088552b0d5a7642a8134ad3703e417b8332ad330da4b425697809234eab4ac09701b15a4e6e58de704f2376a6e5c28704fa372ab3ac4772ce95a46040807f07715a3e16d8d50ad1b021c04483b8ad1705449e6856cad1318c460c483f907e0862b43c5eb0bda0a7433a808707715a162f585f125a136962fa8da4ad0705a40a85681809e012c6c0567f82fe1d0c3a785ed0bde11542b0567d8bd617c414b8250acf70a5c16645998a121662b3cc3310e35256603b80810202041c4ac56778bd617b4a3693e113ed226644c8832aceb17b42f7854d08ad59ce080871aace311ec21d566f865e0a7438b49bd808226f2b35cdf50822379aac0c37706154ea63a1873b09064ea2a92c839104d4b4614a8250958336846cd835f1ab927de6da8df7082237a24f3c3290e2d26f608c8099261922ae3b69278834f069c0d180328f571b443bc92fe8c471dd4a704589814a)))) (q (q (ReplayFast.packedGroup 6 0x9149be58ed87f219c2c75c451093d63a610487f90415628e08681673145639e0e68f26b1cb61a426758e3855a5f22c70c2a925cd637e1a18141075a0dc2c6ec6e90c4960d618d98348b8b1e3c37685c4b1ab0c6cc6e45c58b8a6352c6ec6d50df1636e02280430c2563663c7855aa5f303dc4b143f387e64be2c6bc6ed31ab0fec40358d389fa52e2589c3d907ae2c4a988c34328bd06b624b84cc83571d0c1a583ed262206b49e481ab2619634642b88e2b19f173ca51476b8f161dac1d787beb19b17d421458cb80aa00cab02c73d2c0963262378834b18f18bc2129276b18b1e1c31258c38e7e1d1c3df58c189162422c5fc89104b562f63708908b17718bcad758b980aa015c31658b78d4e0b32c5ac2571127224c432583f8d9e60fac59c08904e512d624684b4b16306a4bf458af83220f1ac56c3dd29b14ece9d984f0b15708b41cd58a9845a09ca30dc6cf0c6a1dec30d58a78f1e591a597c623165d62960c881e0907f0244074883eb14754c40a752cba5960862c50c2170825596631a877b0f3d54461a583ef2a225962c0cc3ef3031627e2728bc4b13b1b4c37b57fb869a5feaa7ec76b29f954861fa9520b137067c2dd85aab13305640c758978ace177ac4ac0bd2bbe4cea9abc20f041a03449ab5893a5e61c62c48c19f0b7616a2c47c5190ea962362db9646ada315fc0c747758eea52f4311824f29e2517cb68847f059202e495c588b869e00cac44c7950c55621e1fa9562b10b1b4cc3d580fab5e603c91b46c78d8e1dc2c41c37d061d620607896da9d273a542518e92b0ff021c0428678b0fb1ab431f86f4b0f7139437a5879ac2a1bd2b2fc5bb033e597a342c6851285619e0cf9866b0d702f4c37986a904b222441258778c5e188abf5c3472fd561d6374878d0c4d1a1e3e58901120e250c9b98687077d61ce3628247059523be22388ef12a161c605981beb0df08840a09842b0db0a6c33c8083066561ae365869d2b7e598c9f8824b25195fae15597eab0d31a4c35382d0b0cf16e49b75865884a1322c31d563037d6186158826d0469617e021803f059161760d781190385616e37683f70ce1616635886ad1931615e01781aeb0ab565c0d754f18eea53c2874c40f080243a2c29d1b9094a3a5a94fc6bd253d61463c993acb09f032479e584d836a0b42c25c24505a1106e20d849eb0932da418d8b10b08f0a3c1dc5845a1c25f2ebe59038b08702f40e15841891e167a9a4c6d3269160fe31a86f6b07b3414c1dccf30c6633f2c1cc63f19fd43568b7840f21a960de356863f2c26585437b58358daa1bdac19c65730631e1c313546587d65192c17c06d114e13c2c16c05708a200cac15c28f04e560a64728934b04f06040b1582584e257d2a90c7952a41608e31a8cf0b043014c0288210b03f0c2c9b18312b03b09ac186581bacca19dc93b5819a4ba1a743385817899213340229314b02b1b6422388ef0c394c86990860f24ae184ac09d6590d3a4cc24abc3e112ad60461f087eca8ff4c2c284947f12c9603e14e84790cf1603635f871aa9530aaca54580b86860914bfd580984e25f5c1cf8397005e601e0bf8162b00b0c6cb035803822e058aa23c5bd288d600631f9778afff02f410f81beaffb1b9c19486bf0e2e0b2c31782372fed5fee158826b04694e0ead7923708f24e0c95785acaff31a0c97f57f78d661d7c2fc57798daa5de2bfac6bf09fa02f497384cd048a4c52bf9d7ed034e16a42d585212fe3127401957ef84de08d2bf6c51f0936169aad0c497017a5682a65c48d0b5e532ca5857eb848a08d2bf4c34524bd5f9e27e80bd2bbe1324a1e92e6a51b13fc94657e5ac0e1de420597de8d17123c34594d8afc71afcbf0c2ad05955f7e31f955b0f55581e36886ad0f5618fcb035513aa261a74be453718dd656bc138862f26e15f7637382a906521afc185837705955f6e15686bf25615f6615486bf0d515f5e91b95af2f9b11e422957698dbe0324bb492feac731464b1c555f8d96598caaf82ceac6b58d437b53c58a024f120a6c04b029957e633595f8a5a717a496946a38d465f32a68c51129a12bfe2348afe84730a0411c53bf82ee4efab8cc1692e3155d60b99574aaff117cabf56df84fa5b7ab52c0732d495b360b796ccac53148cb14559188fa564215fc5eb057d50b602b942c9b931f2c6e457bd88ce5ef2bcec4712f395de635797789bbf04446ef55d384fa574ab99c4632e655c260749708aacb0384ab256238dba588abdcc16d2f715e5e2389796af2305c4bc853ab80a64eaaba5c0e72e95033607380ccadc705b4b7156af84ee5abab65c0f92d9559be35f966eafab05bc09757d388c6576abe8c16d0d4957c613e95f0ab6b0a74ada55a9820256a2a5fc5cf297d51ae3bd946a9c2f204470b573b852e5ceabd3c4792f4d5e7e14b979e8c1311ec304558b852e562ab80c2952e015c4e0bd9712ab130a5cac456f788fe5bdaa9dc2772a7525663478958ac271ab4b0956b98d1e5ae2995c3af2655254636c8950ac631ae4b18557788ea55daab3c0e12acd555e0739556aaa703ccaa9545b8efe516a9bbc76726ed23763bf88dc90ff1dfc43f491b851a246a498c79112614ff640a93fcaf9f205c188405d80920172b4ac0f52d29575e3c695d6a97b1dd4a5e469188ea50921dbc691076d4b3623992ccaf9b) (q (ReplayFast.packedGroup 6 0x2f340a3997907a62f349a18b3107c21d7cbf2945918c90ae636482b8b3db0e943ae879eb3cf1b74a3f59e58f161efa9a1d27b2686319acbcd26318b162465e6956918b14d0e10f934318560f4ca638bcca91f25744ad891911ce65e29a1d48f18d267b41fc85c126862e2c37688070e8a6244cf6948f18d22044632875933cd4d0ea478c69102231943ac85c133ba3114c76869b268630aca19934f189d4d0ea478c690b82204c631881118ca63b434d8c3926d6677462294a7189e1424247934333ca24da9a1c6af31aa6004270934318b167b6a478c6933d31704ae7548fa91e30accf4965f189d67ae2c285e4b3d330e4cee8c450a12523c615848f28762594cf2d3190b3e0644bff548fb3ca523c62c875f33cf6774a198c44a91f30e4a478c2b263a6796caf8c4ea91f1dcc21c86c33312599462799dd188a142424786dd0f02286c50f87e712ca4c642cf821f0322679429981bb0b0e160ca4759e59436287c0a1928d2969678e40c941e8fbb1de43f346bb8d761f72cf0c7730c1d677e93d8c66b123624462759dd8aea144449d5979b2f2526c62c59db8c5e18fc9c08c58b3b354f498559d78f0a201aceac6dd26ce572e4b488db09bd382e13b8e0a90c7218c44895cab3a7023c06559d18eca1f72ce7c47d008a014407c938a929f51ac319894eb39b1094299412d82e6043c09659cb8d7a13f438c59c988721322411c82310da065a9bec6cb055a4b9c05e8439048e4df426759c78eee0dd2ce2c5870bc9670e0a399c18eee53124afc82b12bd66fe28493dab3471af4cd15569828e52f4cda94f1086655a2cdec10d106d585e15483292c2d66ee2468908b25b0cbcc96559d84ee5672c98c5eb32614d163e99344b19b11acc66529f8fa24a7ac02c3df300966e63c0995c8c3b1dfc30e41ab8d4206aac2cc6af30b15fbe1a697eeab6b1214ada4e178ed2385ac9cc80d32715c061189700a9c70134a7156558ebe59522acc16d0ab151ce3ad9472b36f087c2df9962b36b1b140a394bd049e0b44a78843301665e0acd9c0810cf165be319996f28d566c635e86e7017a0ca415482cd09925cecbcc549fa93e51aacd7c16f106d66b65d38bb7088e2e8acd5d90101f20842c9cc5b933521f74c9c87370d3658aacd4c5b90d1a1a4ccd3d62b0e8a169a9a5c5bd2695669634d85a6b1bb1e34c6e59a389fa1c6acd0c29706d9667e2dc9448b333021cccc599d81923dbac6dc6e52ca11b0636098dab337328431f8c98b33301fc28259978d9e1bd2b17c8132c5d66565b2863516d165560cf820aa8471afcbec82a927d60ca4a1187170e366554ad6562f8b7a58ba9a4c6b12691664e2388554b2df527ccb75991ac764d840da9868b31f106421d5507915a4c64a83598d8ee659b24f3c6bf0dce279acc5c6d10de94a863e885ed0dd64a82a00c777028e179c4b489671232239c4a1850729a614e42b384252801662621c95a0a9371dcc9c084390c5e526c29853efa7de4ceaa00c5ff0f4208dca00568b82da5a2acc3c9e532d22a12412c03b104a5b4ac63c6f5318e12ca98fc7730a7214d421b931e828b1ddc2988535086a0512cc2c5350a72160c21d5507aa0e167ac60c6b73181660e2f386b532f5660621285feb2ff10ec29c597d8d36133acbdc7cb0dbe0a8c4845979ac2658fc21285670a6158fe3ad963eb2ef11f429c59758322082ac81d90332b965ce5b2963116bd657e0cf995e828b05140455971884a14e2cb7c75b0d6a17e2a81c6c92a0565b697f93290dba32eacb5c2a90dce0ca418559698a2215d4a6948b3a6e625b4459882b0a124bfc340c6810b3d659e2af879325996596373830cb2c715d42f059618c6a2542acec2272b3a08f2cafc5bb1351657636e92feb2b31b7ccac595b8d261a6c38b42bb85760b0c35459598dba2e8acabc3690385655614b93c4b2a713f438e59518dc618a2ca7c4fd0bc565360cd80d3041d652e05a84990999590e1569642b2930324a755939b2721f72ca3c6bf0e2d629e37198a6b28b0a5497959438d360c32ca0c2ab2f3d64fe35787dab27b0a6495c593b80a6014410459398e7a169ac96c29525e659baa4ec48b0dea527426c58a78d7264b2482c2a31209170e2e198a6b26f18d430c59358ef24d4ac99d281261564c62f6866f1c6d0d5e2fc83570f3d22be05f83128d0b064c3e5893d0d0e22bc342859eb25f240c18a88db0e361384a6a592d8caa1c5a482c6e109162412c5ec48f317964ae3628376b25313948ec59278f2a5d92974d2e912cd649634e82ceb2471ae493b57f1afda5fc42d3592184d6607ac8fc6dd0fcd647635f82ce8c3b1b5c30e591b87ca54bac8cc6ad1211645e0de81c3013206bab65c28d2d9564561a599138352497ac7dc2310ea9622e1a6988aa1f3103c87c57fd85525ff2bb5d76b0d3663eac88c6a7093612749f88032b15b2274c56590f808601041ba590d8daa60dac01c17b3005642e1ef952eb213431481481cd1e51257e4af9442afbb0fd4bee56bb887a48daa59d6bb128d2456a598914b20f1e549d659058fa21b9c9505903a5024f6ac80c211041a027406c53458dce4d12becc6e72fb1146e2af855d0a361152c7fc0bb099956c604195b0b1fb1f3c37692a0b1f7170c9a558f98f222002c7bc79131eb0fe49ee58f3865263c6154933ab1df0d14156977d25ce) (ReplayFast.packedGroup 6 0x4bbe36c92ee8b37123c2cd59f9afd206940d0930d258e0d143bb87d33386051c1ba8245265a5c42cfbc0990065623e3e8988e916b1ccc39583e5116a4d7acf9c61d123e137acf7c3e725fd679e3bb804300820dcacefc62d213a189a3bac6c50ee9676e4099350b1b7204cc6d57638db25d8acdacf41207a0734872556f844e55bca9d4e0b809a382a458c7cb116166c640993dca6ab1b949aa599f8c662542c72c6cb31c963d628481930b3d4bd636592f4afeb63d42cf48b18326123cbfa88b11206653eca7893cb32f1704c6b594f8e66167a944c193091e4a244389319115a167c399935eac6f1df422386d92c6d63d6483887503c161ee369987a8db71b6c30c577f8d7e5dfa482c7cb12093d9e19088309e1b3c342e68f66aedb0794bb658efa22254cc7b458bd8c6621fab1bc6332c6d61ee31f987ab1230a04bfb5851879e30dabe3d7c70baa175c88f57c7a44a176488555258dc6614431282532a492e0e36e86df170554f63bc99352a7a58faa92c43d2f8d0976a92825cb0cb1de4a5058558dbe0f7c3f657f5854662f2343c6870b3d31a64098c68ac9713f42f2560b902663d2aadc9692a0954c605e84fd2ffe577c0cc97f4aa131afc979871aa91f04340b3953096c718c45b1431d863a13bc37c54598a7e0782a00c6d10fd94e9e318895091df1e0c47753438322167a4a4c94928854c26ad89287820e1412941c631332d3af63658ebca13b11e414b86789d7b61acc774c698dca58aa633c73d0e6e16e4cd2962a8fb71dec357863528dd186e357861b2c961f6a632c48f33cd318e3bc955b32693166378881a989f18d43188cf4913316143b487bc8ca322643284c4588ee115a61cc31b269130ae27094b8979b10c4ad04b8b884a14c2598c1b50a71287e35f93a6943b5e14c2a4a1baa5656524a4d30931a921be0138162844b02740d741df828614ca093d9df044a313c0938c650b0a583cca74127824e089462785130faa077c50d8a1f0f32206c2dc999f2fda169c35383d3179a051c3bb99b53309150e28985b90b4e26a42ba85c3259a1a4429981b10bbd08960ef822518d22044632886f185650fc2a1486f83be0894634881118ca21bc4a48a1d126e1d640938c6316622f341d299db2ef21e7c5c5877d30b616f46224b3183be20446328591024e318c9a18a1b143e65a43bb8c450efa523c3a985170eee051c1ba8371322e0a542ec82210446022c21a8532943b31943ac812718c61abc0ef8a1d1436287c1e987db179a16bccb481472ad230ac6228c590cde02f4c21877d0c7e174c2ed963f1d7a488c3cf856b0ad203b41d392c890df1d640938c630d5e077c50d8a1f121e20a41e987db179a16bc0a395691856316405e98432c26176cc324225824e318c9a18b310da2604498194591855049e0ef934316625f3c409881918ce31a463283e10ef2089462794a1260630ac27e86bd024e652ca5199b10aea172c06e8c3907fa48d4a03422583be204c634881918ca1de49a18b3107c25f3c6338c3910de4cd2093c1df102631a440c8c650ef25f3c633934316621644a50930318561af4ca580bd2c1606bc26495df005a049c21c94d32abd077e92d8c6703be313c11285b918d216dc6228781187221bca1d4a1989aa4172437c86f12ce239c3e28a1b143e0f4c5e6960f028e1ddcab485670b0a3164632875f28021e8419a950890df1adccf78c2a83bf496c63381df0a873114cb4994e83bf077c11293430b2214f42e341df925e08940ef81910b7a31142848c39091e167c483887510de240c46d9283128e4d0c598925b18ce2e2ca3183dd01925354a7581e11e2613842a1853f0bca161463287592ca521be61c93431662084c4978b8b07ba4a1a0efd3431662496c6338225312225744aa88db248a21bc50c82130b9a088c84e8c4512ae31a461c892f1716036c1ee80c929d6077c29f8f6aa13b4d0c59885bd1872530c6344a19844a62444aa9245143223f484e925b18ce4d0c59899f3185616bc9fc911b0b2e31140e5872b0b7a1fac63459f3a4de67cacfac5e5098614cacf9d89112ba236c48c925b18ce2f343b0925b18ce67bc9a18b311436287c36580bd187206ec0a1813d33e23164cfa84250a5617fc2f2823709c24a34a6a8b8b055267cacfac6cb26862cc450d8a1f0992133c270928d0d4e4c54a6a8241171667ce19282ccb3e31dcc21c84c92cca4a32cf7c6af0d66318c62c84fd339302f4ce45891a4b6319c50d8a1f2c1630ac2d794b107a66242b05d60b329f0f4c5e6560b828e582a84ed34324b6319c112994f0b9a088484e83d3179a65a40a394d3188a14cc2a992d71ffa14fc84a594fa4b6319c84f85af185602f40df572589fa1322941c8fd248a28642cf872b0a1231142de8c39323e31a250cc48f187108961128c6926862cc43c8892f26a22e2c6318c3901920c6c7b992e52349097e2419724844b1f9492d8c6726862cc450d8a19143e653c62797ed135230e436e83e123ce1fb41fe896712d60b5447388732fe60894135916b04be223c42a99ef32c64a0c2f0911f188a116c6328567042a085c3c092130eb25b7c3ce59ef8322084c0d881db2b2a3fa2cbccf73039a41b2ca7d34316621f9492d8c671436287c1f0922f23ce16bc1fe8c2b0d96516463184fd329e1b9c2ee871b0b060cac9d0545987a6))) (q (ReplayFast.packedGroup 6 0x6ae3a187510e9217ac2f685f10e7606ac128837701120e5c1cd96b52ed2047c0af815d285a531440d925f07fa38dc6fb8ddd1c2a0b545df576980865afc98680b303565ae25dfd275074a185c5df574daefa0ff20d5c0432d7e1d4439d81ab06e25d9c14982c12d6a5b1c0bd8117261a5da4a15978f064e022c0cd87430e7606c4c01974d103615ec3df578f8e861d442f685f104e60e5c17583fcaed303e4bb48332ad8f1d0c35087510d1e17b42f896c6aed31d0c3a882f705e60e5abb3c7510e760dc4350868f059e06dcbb1d6c51b42102c6cf56b79b665adc6cf54c58e861cecb6141ab8d421d4439d83c9298a06ac0d8974d9bee10346da41ab8e7653143a886a10792046402181ab0e8617c42f7970f0f7e15f4c0181a531965582b87d6b510355446578951118de2bd434b869f0ea21a3cbbe4b8b971617dab63d6c72ac15b0e2c287bead1f1d3c39d965f88fa14d2b24c47f090a14c2b1ec00d2fa954461e796b51a11541e08f96c2a6735a3c6ed520d8bd64832944c48333f949d660f8c0f0c66305a92ac6950d3a1c5a90ec5bd1005483628887732a69415e2b0843d1eaf4d9c989861c915f14444574f0d902a4962771d88b24e930663c288112c55281e284925491db1adc3ac86352c92510a35dc66b0cda022a314c629183201bc02b805100ea23b49fe8765102a282487f86bb0a0923b6504862900ea5f3c60c806f00ae014447694410a0a43fa476c6292f9e28945148567101a28d4a9e88ab142d18a62ba862900a2015c60c8a091462159c5068a071422161451488ed1a0b48747b684d52419281e60c94a7140d18a62ea84e100a230645038a0900a65f1c9178f7320da07344c4965f0c522842503ca311dc628d45048d05144a281c60c806f00ea13942829225263a28442728c1900a2014c2ec8f6120b23d5cbe34ee39dc628c23edc7590fb53b8e65e81271a0a28945038c1900de015c02a807300ea282427285052402456c912861710223b8a682cc191a0a3c3451a4d05940e415c60c856700a2015c50490ff103228a468287590fba0f4c4b389cf11ce0d0c3bb87a10742490a87fd225242613547b9505780a23064504805309c217542eb8f0d146a4c7450897c71ee641b47abc1cd32aa2622786c79133b53bd64d680c913113b8e33b92228acb015c02985110f2e1592683c48b2c4534163bc877b146a32f40934cfb8ef258f43eec6dd0fb9339616f892c98d7588c0934c198ace17242e685cb1412306450885b90b6e16ec51a8a0d131216145148ce514621f7cbe78c6a99cb1b743c0805700aa1d643f3896711ce1e743178ce5142e54f4b1b8a2532a2049a672c05700a66624503848b19ca049c22399d52672414a672c05700aa0144b1897c5144a26b4272976699a718c40934c9f888e049a60cca091832172c314c5750b0a28a402b805500e601d42b38a0d0a1223b451887df2f9e496450b86790d1a5d8c314812691db14242d78a07193e28d465e8127088e1b64bb188ed2c32285a65ec6e90f1a62e264fc7590efa142402b80550dba4c2c4b388eb11ce15143ce84470c5e049cca8938118d72894a9e8a169833282460c89890b8216fc2dd8a35141a31945084c198b9231ac2e585cd00ae0154010801f00a2159c0e28c9f1eae3c340e38ef5035e16dc5068447024e3064aa44c9f839a43fc26a910898d7015c0288053209a415c26a8ee298330144375999d13592ee688e861722012d9e32d98c495cb010cb874ae3af1e16c2570ca7514e200ca457c7692a69229634d934e892312442cf468387d25da2225c53f20d90f1602b974c8633094c457431782fe5b920a6c14d18d60f3c1e2414d829a4994682414d829a0c645b38317089630641f08ce515ca2b8ca8393031d7a327a225c44b18d60f441e2444ba4ca0f4c68242e980da20d4452884b2f5a112a0a6cd0715c231ac1f7814c85c70ba434182e295c3341c18c8b67062e33941ec814d07ee2ee4d038cbd2512084c4a9850919a616f4cb1495387b24a2424782a30326167c20798ad12050c6693d8d0525f60c621f9c5af28850c5e18b83c5a4f6341218bc31706330f3c635431795ca2b8c91c42eb872e07dc1cd414d8f221f945709841340a32f4481890719a6227446d892110ea0fccd038c6b06960f1412992ef19f609c4aeb8bb90b8216e43708b6719ca03241ee94d505d253ac1758319062e1184221829f054a0a840a698a507950fce3f287913082240c46d9a0519a632f4497880310024dec5dc85c10b721b3467d8b6719ca111c064848f09bd0f161f985c1340a1e441a5895307890fced0287e50f226824635834b2a220fcc4a95a058f221f942de985b341267746358b67340a5442d05c5b92fe562be24799bf281e137abfcc1c91e95541e99a8cbc916714244599507077e2594bfc58419a0e62bc6359841341217042dc8b6703263392d04da091a0d6106c578c6b1a0e6104d04c803340f20341e78d04b15f341cc57925303226104d02819d16cd68165dc8cbd038a0f7406494631e9562bea7998af308316f42dc8cd319ca32f42849840b4074ca498988dcb4031e0497f52ef8f064bbac8cc5e7323167fe07c83328973145c9969315016a133a258c4b90cfa12c2cfec5ed0bd619d225ac6b70b5e12d2cfdc62d0c4e1074be64681a48a23f428486812615) (q (ReplayFast.packedGroup 6 0x4a22b61c0f104315b0617b92e4ad7f013413e8830ad0f051cb5443718ea21cec1b896a8acff09ec12b4d3d81c603bc69e495980822562b39c6330c620532a88d511038e072469955f980a201541895539b3ce280aa88cd7903a634daa6ec0410be217bc04e8119006553166be8d8b0c2e3602a16d3d71c1937766ee8da6a81b11942318e24a7cf03ac96453d79c3a185c6ea4ddd9b3a185c6d94dc79c6e377430b8e149b2712b49644d01a7ae15ca60bce371c1217d46e3436f982e36ca0f6c485053667f20d5d6b51a02364c58381ab137a4f9c0a38c20835750346c98b071a0200fc0f6836f03561a5c3a8868f0e7650b41d583ad06ea4f141608718a85b5a14a9c8c20a81b50340f6829d0bda17ac33a84851c565314b43540d9b262c1c68081ed03561a5c347940d0f660ecc07f9672a81b364c0f683af18425b041b795391b2607b41d78c21160e34044de93e78d421d441e48dff879a31d26c9cd0103da06ac35087511b2637fc1d781b507924f661e983cf17a937fe2f585ed1bfe0a74b43867500ea4f626ffc6970e9e1a3c39d8dff27ce0a6438c87170baa14c29f3c1850d421d441dc83cf27b228d40da83c8a7b300fc059813b261937fe0c28dff028e0ee26ffc6970bd617bc0448299339610ea6c9c1ed248637fc6c98e2b8bd617b414e94dc9bff07b43a7873b1b261edc29a4d939a0200fc1b781ab0d2e1d44347873b07a60f3c6c9837505821c5c38c8de70bb6103c6d94d938d2e1a7c3a8868f17aa2814bbe4d019bfe07b46c98d01285a08dc1d0836f0bda0f3ca06812727b231ca6ffc1ed1b2634049f3942d03565dfc1b4835506de17b463a8bc107ae37fcb9d8e2a9bff35c46ff837f07fa362c0e298a29c5707b49f3942d03561a3c35082cf075a2c1c6d283690e9e1cec71554dd88fe19d2a62c74f29b950b6350868f05a14f9e0f686a10d1e5a141684d01835607b46c996c1075e50b49f38d01293f31d41e68c20a7cf07b41d781ab0d1e0ecc50283cd146934060f683af0d1e1a84b6081ab059a37a440c868f27ce3402a16c33127194f66a4f97f69c57121429b43b3876657e26c9c1ed0ea21a841e4836f03561a7c34781a905a24fc46c9977b1c564d1c5838ab10b5e29926c9c5eb0bda010cb60977b00ea5bfa67bcd911b2610446c741ed83da33dcbb1538d8d421a3c16652e3852209ca67bc1ed06de06ac3a48db30e1e36d23a4c40d1bea1c3c6fb42eb851a49220f6c1ab0bda17c41758cf705d65b1cb5f87430d2e1a7c35087510d1e0e5c0f6874907fa4fc4bbe474983560ca4175c68f05d61a8416542eb86de06ac17596a92cfa1d22175c0432d7e06ac3a186970d3e1d4434797672d8e0a4c1949249072e0bac0b0974c8e9359ac6d986970d1e1c5c2ed871886df06ac3a1873b0c5e1d241b788190f7537366e686171bdd49d6261843aa4871d3c39d85389b4b010c149938c99ef0a34194827299e317b42f7855108ad0bae2f685f112365b1cb5f87430ea21cecb5482c106e2045cc01971305d650aa1b7c74919e21d4439d836f24865aa21b7c5ed19ee1d243a885eb0e760dbc1e9927499e306ac317868f0d2e33c23a4c62f0d1e06ac34b874919e31c5c38c874f0bd617bc39d99cb0a021754a4247499b4a33dc97187490bda4f640d5862f0d1e1a5c38a8107053206ac317868f0d2e1c543a787510bd617b439d83d324ea0eb4c87808b090211eca6e4749835618bc347869725c61c5414c85eb0bda17c467887491c2a185c6ee89e704e51d262f58acf159a041c14c87430ea21d242f6873b08ea4e3c9c5967f28594b8e6d28cf703564b8ca06c5eb159e2b3434b869f0ea21a3c1e7977d18c14b8e2f692e327b32b7c3198b00a5c74b8c389869f0e9e17ac34785ef0e76051c9d48583330a1f3426680ff27154ea63a7873b0a694b8e3a7873b262e06340c285349b4b33dc34783af1bd24f9c6d24de987a628126d2c1ab0c5e2064680c6970d1e1c549d48107076133de31781ab0e861a5c2f5868f0bda1cec67c8b07160a340c3198d0b19ee1c5438b940d0f764ea408393d899ef06ac2f58cf90bda340c31988191a15305e6d28d9a92b306dc0d8942a835717ac2f681ab12b219bca3687b708fe2e2e3a7873b0a6125660d58cf7075e54443a185ed0e7634044ac87b9102a2e2c3188c1697171cec3a18d0112b21ee440a83af0bda2e2c60bcc1707a6340a5c5cd0112b21cec3a187b90d5a0ebc3678b8b1bd21bda5c5c8150e9e1cec49c92e3119230843b18b8aa5c724e4464874f0e761d7c5c54f0d81ea022a4acc7b512b238da680c3af0d1e3c346804de98d1e5b0435092e29a0317ac60783d319f133dea88970f1a01256667b96c11b8e0ebc34f85eb0d1e17b42f786310bea2b7c56e8e0908fa10ec1d8895931fd06ae0d58de9298a5b0abb4cdc71bee0d7c6ba56c38bda17ac33787430e761ef44fb85cd1c6559261489248a98b06ac6f485ed0bd619bc3d8874f0d421a3c39d853108fe19cc14b82ca9bd317b42f581ab0e9e1cecb2493e09a0364c467bc5ed19ee18fc3188d0099ef17ac2f6982319ed2efe3798de883571d0c39d96c303565ad440d8bbf298a5afc02081172ac34c34350868f01660b42a62c7430d421d4434785ed0be20e64ab0891b05952efe3a8873b06e617ac2f68e371b8e37dc6ba835f24e9) (ReplayFast.packedGroup 6 0x49246d586510f3220dc56896731575194623e8da91b3e03ccb5b8db308de01142f68e250aee162c96b808b1b4e0a2c0278ddd0ca149266d08db30e861cec2b3879b0f7e3892786ce091b4236cc6eb87430e7614aca6e8dab0f7e1e6c71282c1037d389634b868f2d6e1c640a64e099b66375cb4c869f1c11386602880450d3e17ac34785ef08fa063421d8f0d0999375e02880450e9e17ac2f7847b01f610ec6eb82952d0a022c0c681449baf368414485ed259a369c232804f0bd617bc23d843b094249d468a8dcd0a5635741b8817127ce367a6e6c5eb0bde11ec21d84a124ea34543a7873b1b5614d4a6e8d8f012202bc42093c32f2d060e06681831b69361642188f697e30a7495c4beda4ea11ecae98d151b3e03ac2f585ef0876128429592891aba36840b880b11082215c09a83552cfa2b024acd73b059916ce2f696891811060e70281830ba238ca0c1c0450d3e1d3c3a8868f0be217bc0c1852b195613346aa80512ac6025c0f581e52a85060e34f874f0bd61a3c2f7873b030610ec29a81b70999060e6aa821f2ac65e3cb4740cd9c0a03342d98e05017e060c4ac874f0e7614d42f692cd0b9a63fa5a3ce1d09aa384a427c47d2c91060e0c1874f0e765e6a0c1c1831c0916ce2f692cd1b4e13546d48daf0bd617bc23d843b094249d468a97531082215c3a7873b0306357429a81bb2b2a07e46bc4183a4ea5e3a066ce050bda03340c192cd1b4d060e70285eb0bde060c23d927508761284c988d21017e1d3c39d85b31b02014c427979a8b675d4c42088572aca56546ca81b11ad1060e70280bf12b2597c05e8caa819f210c05540cd817e381406680cf2e96060c2d98959836e2d1a2d9d74b03063874232843d0d2e02fc35085ed1ad616cc6fd895917da50b46ea831305c22e725f6c3831b060764b5149599bf637c44ac84051bc925666f88d6b1c3a01143a187510bd617b439d83711b820dcc1af8bef17da27649eb8633051a2fc43df847d274116ce6b587510bda17c439d85b3123650b44ac8df106e237041b9835f17dd25662f68a6f008a5a3c48b45b39c3a012405f8de52d4e0a1c2d9977d06fe360a2d9ce1d050e00e46f8817100da230471085d92f2e38620c1c74f0e765e6c0c1852b1bae5dec2f585ef08f610ec2509753107a4f04ab382d524ea10f405f80450b6625640d8813d028e50ac03987430e760ee42ed87b892b317b46f08df505d6373409e8a6f12b116ce295940d2ef617ac2f7847b08761284ba9883d2782559c16a93b11082038401b8049008a17c471293ab2492051c12893e5106216cc0b58d849c4b012405f807304ea20c42d9816b1b0a045c4ac4dd7aef617ac2f7847b08761284ba9883d2782559c16a884110ae4ec40708037009202fc2f685f105ba0b6c6eb933904e60a3c14582751bea37142d997911c4a14ac6b84dd78e9e1cec232828710625e7493a804531a2375c029942b022e61426ebd275008a6674295813d285601546eb816d1af96346c6881b1333b17b42f88d611ab209cc147816b1ac963460d898519ac20e346b3579d82565e6e2eb8534aefb059ccde577ba4ea1744694574b8bd617bc23f843b2e961d0c2f585ed0e76176c27e85d70cde51b43de574b8bd617bc23f964988761a7ca5155d38bd617b4ae945b388c65e6a067c5eb0bda17bc6d4847b24ea10ec68a84a1006e023c07080ad108220f49e080cf05aa16ccb248d9d05b6367cae9c71127c116ce42b80491b6611942d98dab0a563574aca8d792ba636840b882891069574e1c18d9d05c20dfc6d145b388ca2244024874f0e76159cbce85351b425a646cd82832f6635e41bf83831b46574c6ce40cd819a36b470280bf09c216cc5a3565f817e2d1a2d9c69f2cbd033634f843d017e13842308e05019a16cc5a3965f836e3826a518caa995b0a0c41b4cab8e9e17ac2f7873b2cbe10ea5a3c69f0bd61a3c2f784cd087601d4b47884f827a25622d9cd8f0b66039c68a808f09524ecc05645b3808a1a3c2f885ef0e7662b46bc92790b6629f4bbe81a703322d2c0ec8daf1b4636d43a1874f0ff2171c2e585608b6762b46bc81b51aba138407385f10bde36d442781a70b6616bcaca98d109e1213e2f585ed00ea01cc02a8e0914de37743d886748b6729a4bbd9850819b1d3c34f81910b5a024c05f846101ce17ac2f7873b0b66128421d807508fe11f429a974b019a213c45384f5168e16bc2f5868f0bda1cec09e927912b232dccce8cba968f17ac2f68b47195632b410f999d8c6236caba5c74f0bde17ac250873b087611f429a874f0d3e06442d686a10ea21a3c39d83c924f25d2c61f819319615d2e2d78c37028e0f445f545b38d3e0644270846101ce1a843a8868f0e7613c446f88e1278221acba583c924f216cc1e794a3184516ce2d98193187d64c62f692cc977f38dc5df8e20a4eb17ac2f7847b24e963fe70d84d51c215c860be9720b15b014c08f977ca77b1ec43374e099b5236ac0298057315a35e49de8da69c0b2e2c70285cb1c11632e6488c3103262d12c56c7430e9e629602980570ac1611ec23839ea9cb0144a7258418c2e049ac11c04926b932ceb398cb2af5b045c986578f828e5ae2a6ec05129b95df62f885ef007e67dabb3c28d05e64922bb1c2f72dd95d3607596aaae2712a4058570f811e02aa944c29d0f6e))))) (q (q (q (ReplayFast.packedGroup 6 0xd4470281390a56358c14392751a1e033402780ef19561284109804506e234c402892c9037605a4a838d5886e3381409c852b08fa063402292a51ac2185c68783511ac632ac25086970d4217b405f975305b60c3442089b71122022caf88295044e357a1a8ce05027214ac655847d008a1a7c3478351099a041cae983711ae2381c6b483cb051209f46b2971d1ac10f2e06683711c0a04e429583cb1aca05d41a88d0f01d200dc23e868f19561a7c26695d31ae2041c25097071082101cba997271ace34c4bb18d5a879703341a88e05027214ac1b88d0f01d200dc23e868f19561a7c26695d31ae2041c2508045339e4e2c6988053008e015cba98d591ad221040b495b286e3381409c847d0d1e14ac655869f06a21334ae980cd0ea21cec6a780e901c634ac68699cf06e20dcc68e8d1706be13f42c283ca9a9f353c4208857019a05bc09a83552d521a3c70281390a5632ac34f8351099a17542c38585262e5da26a7ce0506a217b49d4938d1a9e4b346904d4fa7524e340668e0502721a3c2958cab0d3e0d4426684a11bda5d4c09c8e050bda353c96693d71b29353e6a396751a9d4f5e2f692cd2f4a38429d4ce05027211f4347852b19561a7c1a884cd2ba612840668d2b1bda5d4c6cc8d512f4a38c29c6c04f019a05bc01c868f1c0a04e42958cab0d3e0d442668107094211f40228465271a5df4418883710aa003409a80ad06aa3444b5480531a2e4e2cbc88d1ca71b1a3c70281390a5632ac34f8351099a041c23e8045051209f49c68d1d2e3a34629c6ce05027214ac65584a129ea0332703d9311c0937b607496fd2a565c9a3a4c10f03925b321a8c0ff0582381493a813908fa14ac06680450ea21cec1ba83510e92673c9c58abb00a6015402b8ded1c0e36046998d7b09aa0d844ec4e07819a0434aca96cd10b207344438d392d5e34ea6f6c0cd157635246c18dbb839a5c6264ec46126b9213e232935c8e93381406692750e9203c442d47499c0a04e41a880cd02de17c42f582c10a5636ec09a885510ae49d423e85ed1bda246c42d884f0c5e1d249f0485b881a37c2427c0cd193a381409c852b109e11bcb5f885b2bd25a5a1a8ce05027214ac07f847d019a01141a880532716381a1a8c0cd1c0a04e42958d591c0e03340b48e05027214ac93a8d6b01fe32ac250847d008a673c9c58d3100ae07346b4846106a14ce6b4982c127c9492607c97629e1b003441b4e2581f25e8a704d63d0159374e60483832d01373608788369b5b0a7491e4dab8d2e1a842f685f1051e09cc952837d020e52526d1c53f0ad9368602997ac9b0b11b427893930ad935762088d1c99e3210411398be982336142b641399c0a04e43a794d324ea5ae211cc1c704712fb607780e91a352b0629f85548273381409c8ac1008a1a7c2f585ef294610ec655807517d93026027804d1ba52fb609e9560929f1d6c4a74139811201cc09c4ac18e9e17ac2f894d304a1211e0e488472f152aee07896bc90b717b42f8883127ca37b448d96c486a334c46b48d6b09aa0d42427c0390076357a0c1cde5082237c209cc0450e9e17ac34785ef0e7610ec29a994b027a4c32066c183019a176409c81b70e9e534cb5c45b3812e02740e043cb8bda30242d996730c7e304211cc1112d1504e62ec93a8819b060c0668e050e9e1cec69b83cb0272194411c8bed0a6919463d98e2a847338140c180cd1a6e04e41e5847f047267f43d893a8847336846ae81710bde17ac23f843b00a2011434f868f0be20a4414b8d9d1b362b0426680970066042c098823910b504e62f585ef079611fc21d8051008a1a7c34785f10a5636ac3288da9099a11b407a80970066042c08b8139027e35e491e967d02da09d4148829b1b3636746cf803b044e03cca7146518bde17ac1e5852b1b5611fc21d84a10bda49d438692cd2526574c68a86731b4e36846cf8275009e118c0bc93e6879701441e5847b01f61944427993d0a5636cc6e68da0909f0f2c3a7873b0baa14d2328d27515750f2e6d986511b360a0c01d8051008a1a843478da908de213c2958dab0796367cb5b80f319e25ecc6bc8117261a025c1664cf181e6014402288e31b5a04f427b930d0952025c68a43cb909e36a402880450be217bc67880ed1a2a025c01981172d8e213c0288da919e203b468a80970a565d9c07c94dd0d421d442f68299257211cc6ee80d70bbe170410381ab1b460f2c6ebc3db024d33c63288d9b2ece367411380f9109e14ac6d594dd1b6636a423782830076014402285f10bde33c468a80970066042c08b8d7902da538a678c0a9037d213e6d98da908de35744278d1501da33c46eb817102e63684ce78daa9baf19446cd97671b3a089c0268db3050600ec022883110aa375cabc8d8e9baf5d9c6ce80f900a217c42f7809d2a0e00cc6bc810b29c533c64278abb8ca24e32427cd5d0bd617bc55d8173109e36aa55dc0510bde17c402280970066042c6ae8da91b6619446cd8283157603cc6cf97671b3a089cab58d5d06c2366a55dcdb30ca2366c1418da908de2aec02885ef0be2011404b8033021620dc6ae4abb8e9e1cec027804b1b4e35e42398cf10a6919466d98051008a1a5c34f85eb0d1e17b42f885ef1bae36a42378e091b420a247868d5d06e232ac01c81711b3e5adc38c84cd01e603d404b80330216) (q (ReplayFast.packedGroup 6 0x10940db83cb06de1d440da86a107921a3c39d92790bda5d9c327881f1bba04ec0938c0707a233ba434c195035604e40db8d9f01ca194669b813d0c9f00fc2f885ef29c906560ca813906e2193c2eb85c91b5d193e07681391b52176471045ad8d3e1a3c2674371801210945c54195832a348400484250e9e1cec29896751a5106ae00484252485065668881391a2a065429f81ab1a5106560048417032a348c69481391a2a018c0048d272f0206ae2e68d24832b04e468a8009084a1d3c39d85d70a6104e6033800901d2038c09c81952d3e34341e597671a56346440f8d21082e185c0d58d1106e2344c08881c70b5a113443496828b5b207c690853f1a5217246924371af4a34a20d5c0e9032a04e4b4f83cb1a56038c68697671a32207c690861706e20144a8381aa86e300242f585ed00860dc455941ab832a03a409c80e31a1a5d9c68c969f079634ac40f8d210c2e1a843a885ed1a260f2409383bd0356347a1b8c5f51a2d06ae17b97b51a510656078819502722aec0d584031bf506ae17b9694832b17c409c85eb0582038c00487430bda1cec1e581951aa234e42fa881f1a8e06ac6a585ad00aa246c6a2864f315a0e0c69a87bf1a820dc40e5879b196a2d7422381611995193e6a28d4b1a8e084c00487430e9e17ac69985610a7e5ccc0e78d31169a26f410445ad81c606540d5881f1a8e002409c83cb1aa20b0469c85f500ce019406f8d3b0c2e0dc42d6864f099a24922d6c2990d2e1a843cc8d550e260cccb5a831307ee206a1b8cd4b1aa21d0c2f585ed0e761efc6a0879b19d906ae0718195103e351c0048139079635442f582c11a7217d401f80df0bda12042d683711a76185c55a81aa8b5b120400480e3032a207c6a3841702720f2c6a882c11a7217d401f806701be014c0c0808b051a34ec30b85ad118e10aa2d6c22700ca5b72266c8832f610dc602a81aba7165b1a0cac1950e7600242128051137a1d3c29c419580a200fc04b930d02725d9c1e582c100b2037c3a187510bda0dc49b180d905aa0bdc49484cd103e0654ba4865131ae36e46df8dbd0356185c6eb41958216002434f874f0bda35dc6bd8d7d1b02531411384172be2049c2d68195111d207e2f685ef2eed19462668097027200fc6d097491ade025c00485f500a200fc986810b2ece0d84031813110b2221cb698dd8899b04e404b80df01b20b541b88051007e4c34085976707960b0403180651b16376c6e28da11ae21334098885310725d42266cd71058254da06ac20105ee03520cac009007a17ac2f682270bea207c0ca8cdc8797120cae94371abce025c06f80d9012e014401f930d06e2042c031814e86e304e417b82d52ece0b040328867111a100c6de97511ba10d46c5a814e82732fb469e8051007e025c98680cd801210943a7873b027a14e2004c0cd1c0a04e4295800924ea0d445f683711956128426688550796565468d86511a2210241bf8d1e899b03341b8816f1c0a04e4004927506a22fb470384cd0c5e00e423e804513ee06346d596931ba620c423285d51c2927de0048139019a084c1a885d513ed19461a880cd1aba346a266c0cd027200241a882130bd617b4266865113ee1c349de4651899a03341a8966a899b04e400492890baa38da1e5d3b110aa3822004c3511c0a04e42958cab0d3e1a3c26683cb1a1e353c0048e1d1bce356c1428df48013353c1a8865100120a241438de08ca3353c237865080131a3c1e58e05027214ac655869f099a0dc406685ed19ee013c02480092d9a15d40e292d72ac6351a67bc3711c0a04e41e580cd1a9e1a3c2958cab0d3e13340b783510942084c68e8dcd2efa35646b08cf69a9f1a3c68783cb1c0a04e42958cab0d3e13346a78d651abe356e6ad804f08c2358a6b2c3510272381434b86a10bda17c413a96931c32620c1394d63819a0dc40b78dcd2efa3664c568d8a9abf353c6af8461009e04e40c6868f06a2343c1e58e050a5632ac34f84cd019a0dc40b784a108fa011405d92a526723734bbe8d591b223586c568d7e9abf353c09c818d0d1e0d4468783cb1c0a14ac655869f099a03341b8816f094211f402285ed1ab602ec9528dcb1ab215d496b8de29ab704e470996751c61356601c846f0de613dc47188572df1353e09c818d0d1e0d446878e050a5632ac34f84cd08fa01142f68de51c3a0a1c05d92a51baa013468e84651c1a15d496b4d1d819a381409c852b07961a3c655869f099a0dc40b78dcd2efa365cc568d829a1f04e47028d0f0f6e38aa687ce050272033423e82130bd617b4687866f0f6259da687c3cb019a0dc40b7803906a2381409c847d0d2e17ac34785ed0de21c6c3d8973b0cea09d414892cd1812343c42b88351a3a11846f897911b8134761b88dbf2f2237ba687c3cb019a0d4470281390a5632ac25088e30ca213dc2308de3082237ba328c0cd06a2060a1e5c351019a03c40778de486e338142f692cd1c0a04e42958cab094203346b68d6906e235ac1a88d6301de11841e584f711c221ac2da87d50d1e1a5c20884091aca359c6ba86510f6a1c6440d87f91add0f2e1a88e05027214ac6b185eb0bda1bc43798d75277a35c21b8c0cd06a2381409c852b1ac60dc46b89289082235921b8ce05027214ac65583cb1aca13fc1b843cb86a2381409c852b1ac61044066437188ca) (ReplayFast.packedGroup 6 0x1362501d27b178127f63c487691c4d02de36582af016e0b321bac03b2a590d263bb834906e927c60b68150845f0b24167822f04a1274e40c9952939b0064045938b05361eea4e3d0db1e06135486c49b98d721984b6749258032014c71746c18cba1c5229bc03d094a119ca3e40778d1a1a741684019924a006201fcf7523d20b848b6401980ee006401f8536819b18bcc3a407983a20764801403f819a01e44e6803f079e27f2066c3d3007e01e4516407d8f16196c00e407b86b60d847df4041819a3d4201fd3f50d82010400c8077007e01ec03e925b101a205c4e38acd15fa2bc419986790daa0c6c31f98371406468474784ad14c51f363b288150fc11db61ae8fa08083617c020801900ee01ec1994041808249ec35f93f1124a0ab451689fc80830104378801900ee14de03d833330bd01063e680410eda2a2a020c0190f9a26e436f85371472010455047cd924a0f3c35f93f1055a0f4c4e64537924a14dc3e683d313a5231e3718b668a6f249452789f10d960f449ef8a2280f31afc9ef40458b921322021c6d10ded00d6025977c80334fd400c401d8ed2161440c87b88033231c00e803500321f9403d807d00f2010c9f5881b0cf2011451f931d0a6d011601f804523fa3b0425692308a6f29ac31f8a708087010c022853680f3010c0228537118e007401a80190fca01ec03e93eb103619e4250807700fa141456e804100f128fe563863f15d1010602080450a66144c01f804330d2169c2e693f6803b00d400c8041008a1db4547801d157e1b043b98b8b15f214e40a685130da228e4552401d8be64fac3b68a8f157600d400c801d00f601f40a6867914ee114c24584e52c46525c56a4a39891a16bca3f4035808200fc021804500f601f401a8a5524c22a6c55f40358032010c0228a39006a291c36097c11716296c3178a4f0eb21b443bc8041008a14cc3b68567147e67643ce4035808200fc01a801d0086011403d807d24c214cc26487cd0eda13842ea85c90cf22ae42298ebf2f8e48cc7f491fb242605bc074864b2afd28e6020803f0086011403d807d0be628e454dc53309921f342ea85c90cf244f49194a3980321de454d85670aea28e44a3963f27d6293a51cca3f00324914a1d8a3895bb00fc0228ec123fa12949134aaf8ace14ca54dc041008a14ca538d3eb14e114de3b994ba80f32a8431f8a9a803300649fa93eb0a6e298c5788afd0086498403d807d0cf201e4501c041007e011429984c90baa1724919453780324fac578807b27ea01f429b86c10cf22bf403c8a032b5e2b743678aaf159a1d6c358803f00860aa436482cd062a0e94b1a4a03803224945014aaf80324fd457e877b2b5e2b7229bc019008201145f68a030eee14dc9cd8aae8a6f2fb400c93eb15e24fd457e8b050eb201e424685af07e6256c4aa88e711fa14dc39585968a6f280c3bb8041008a1e743cf8567074214dc3a9953897db00641e98b0480f301e403b8043008a01ec03e862f0c7e5f049c74b8b808601143b986b90c252b462f393c6803301040228bed15a214cc5c58019003716e4c2d4019808200fc00d801927e52fb655d999697171734c2d4b4d83a6404a579c7530a712b4602080450a662aec99285cb29e52aee020804515671cdc3a2853894e741d4782900694a342b488c49f7874a470a424c08f01c22124ce949bd8f2e05842af851b0ea65482494c7970eee0d0cc47476d808201142ba85328d831db436049258eee0d0cc8748c785521b249f8482580aa014c3a98745073d1d4602a80510d4e1a6c18946218e1e1eccc0796ac8b8b5d4c26a93b2860b03ec960409f8b8a399c04f804d2046576436586bf0d8a1d44835882508ea188482c830514a1209604f86c50d7e1b2c0248ee52bb2663c823882520b221a607d8504904b57640269023013e1afc362875120d61b2c2e28e67060a129452845c58b8a0124b4a8ee48ea30a4423c861f0ce5188623a847320b2129482345c5809a408c0248ee5060641041798401205d0bfe239998e813f0124772809f01ee404c07c902f009a408c17f837d082240e217fc0491dca027c07b901301f240bc2049040813f0124772804d204657646c482ff013d0c163a886f3205d027e06c802b0052027c05092b73166115217fc0491dca013481195d91b12361c17f82f3060a5eac81786a901ae5b8483586210b8a1c64ad786908b8b576420e848914e620942e297d724691716024804d009e113c2e28ad115e61b64cf94825adc256bca12462180923b9402690232bb2002c02d8d891b0e1bc4379905920da11d428284a10baa417c31082ff060a1aa495784bb0a7a2bfc82346218e7603643108499013e1aa240fc2f306651d46378804d2046012477282f3051a67fa39dc0fb08ea5b5422a46a185e65b2c31094308ca3075cb64464f87c20f645c943cb81ce5d3a1b7c5250a5a1d520cad6bb024d03368f884d523d9016609c8009084a1d3c39d819500b235e40db853880b3065409c81ab036e01646d480e70ca1016609c8195035606dc43482c11b3606d46c781110ea21a841e4868f0e7649e402c8009084a17b41e5836f0c9e34dc049881f1b4e105c46380cd124a36746ee8227024e0f444124925807e17c42f78055016600ca463cd8f2a2217ac2f685f116be33bc104891b1bb9193e2f582c10012))) (q (ReplayFast.packedGroup 6 0x1ef2002ca6128aa2a5c4a88a7e8007239492280050006018402f877f323e4c2cc8588dd10fe1124af18256876b0ed435b89eb119e16bc46a895d327e123447e87250b2d234e54b996914010ed635b89eb11a623246ea88cf11fa0f4c51393f90b0a2064cc389cb11ea1984a0f843713fa1f04ae1897713b60ed495c4a2792fe2adc6dc89ee941f11ec4fdc1010a0927d67358eb90a7e3aba4c0c47b0a09248e2fe814513021614b0783cf07a6248a4e9c78b0039272e281948a930326041e989de930325e41e78d59141d248e4b88d871395243e3c28c688bfb05144c083cf07a6289c6ac89f4828b49ec0a245fb806e00ec01e913105823a920a2caf70b0a051228dc50306621c720a2caf714f625f40a285fd1526146c3c5890f0ece1ee4408881916062b9ca1d896911aa17ec9c08a58921f1e2c5628631121d17f628d87890bfa243e00e8ae68bfb146c4be8a7b0c622b143b3939110222c0c3bf991f12d223542fd945514b117ee01b803d0967122c35884e50965051628d8a7b12fa00ec01e814515ce17f456286ad0bf6244c9228de116061dfcc8f45fd92fa29ec28d87671bf22044581877f1bca2a4cc8f8969124221fc21e8de3133e16fc0b097a0828b20640a28ac50f16507a0a2c819028a244c472895115264e446f6873d1276267a0a2c8190f82260c01d803d0bf617f435a87570ec629643dc89fb13a61d141da83310289146e4be8a7b0db200f4004803b0c5e379c562851b133e37b4549844712a223bc48e89231552243c9bc85fb0cfa1ab435a84df15ce29640649905138137b636c803d001200ec6f08b030efe0f8497f8969123217ec2fe86ad0ec62b9c4fd8819076e29c228dcde7158a18bc53d897d1bda244c472895115261e242df81610a3611e4bd04ded8c5e260c01d803d0bf61ab435a8ae714b22064336866b09fa086c2f24de78c5e29ec4be87670cce1e2c6f08b031bc6267c28d8a931bcb2544989943a8a3716fc0b0851a9bc7378458183e1298655144b2843d088e4c645498ad91552123c6f18a2b079a27ec28894d29bc700f400495350696141ca8d859e9bc32044a7f89fb33d2267c6f094e707de0f345154de18b7a2a4c2dc88ef1551377628892d29bb716e44528c189bb34e044c54ad98f1262324f5c037007a12342d784b692fb25f493d8ad892fb25f41e7812707a635644f54dd7879e049a6eac03b007a1d7c2ff4dd387a60f3c5e146bbad5e0d8444388590d49006600c86ba9ba30064d05421b8032086a1e2c0190789373600c8ee29b970064cf84dc5803254c26dfc0191d7936f600c937c9b730064ab44145803205126d5c019263d369e00c988a9b430064bf84d9d803260b26cdc01926ad366600c928c9b2f0064bf94d9580324f126c8c0192755363e00c97a89b170064bc14d8980324e2a6c3c0192471069e00c81a69b0300649424d7f8032564a6bec01929590ade00c82b68a3b006428e43b180320ec26bdc019279535e600c93d29aef00649d049178032245a6bac019255535c600c93149adf00649964d6d80324c326b5c019254935a600c929a9acf00649474033803200ca045c019011535960b68ac09ac72544477891d273a243cbfb4d61955a2a5453e88ef15b5357e052849e8e9f1d3ccb880089abb4bbc98999b89ab70b540e2941912c1356600c99f884e71bb437482729aab006424093749a9f4f8c0ec81d1202d352e0b5814e9a8f05b429f84d51b09252635b8948993b013c64e46a1aece1a82459c7811165351601d8e0a9a831ab4c3d4d3d8eb658da1bac04f06e9288e2728a22879701241e54d3b8d3667ea45ac6df116934e636e99ee9a6f09dcab748ef8db223ba30dc7590c3534563ad8d148d4b059c35240d581f2035269ac2772ea114363c7921c892314342484d338eee637a698c777296d34ae3bb961e813f012c04f41e583ca5982694c7772b151a2e3e4868a9a4f1ddcb2a4d258eee51ca342c3e30d0934863c094909a3f1e54c044d1d8eee4a5268dc7c5318125861f489609a331a4cc884d178eb65f9268ac7792fbd1a8e34f86a29a2700f4abf4d1180aa5a92687c73d2c51343600c848505364e8267bc1c9107d14de2529795108202b400380110a6d32760788c9c99bb0064bf48777028e069493e8245265912e600c8439097132d61cf83970246601a655d0691ede073488d4c07a0d2074c7b74bedb26a500cb094b8b8a2215dc5234b678d36528a582c05700a61e242bb930495fb015c02880531da613548054af983a207648064af18e6e1cf42b04ae9a97228ea56ec53f24012b560bb81750f41139e24584e70186136a566c7970ac12b1e02b8053039a2afe82784d520b12aee0e881cf1dc92ae602b805122163c3c26a910095432a842f24aa5a31a440420891b4954306dc2994a9b803202ec0458bf1044267d2547c3890ea92a2e102816286e71ddc1b9455382fe154cac14a7794ee3ac42318ea694ef11842368ea8927f4de449f4a71868629c212fc01904bd29c63cb950a86eb11941ba474981c61d22423c0e3108d29ae20b845f0855096e11396d30c66096a531c1ef2589296e20b9716928314443c4894094ab020c0408676923f1df436984470c6a186630c891f09b1293e1ca95010731291e3b48534947f119c23791ee945b1b4c47d88db09ca5272511c48b0da6) (q (ReplayFast.packedGroup 6 0x1bcc2e597c6a4eb172c88e5113852a671a883c777028e1d3c3f9959706d6144cc0c83f9322d3f5e500914d028e65a42ef853322261bcc883926e9fa33f446f38e551fae3dfc93a8fcea20f0c5ca499295081e441a94ac40f1f25441e80690fb2576441c086853f2dad444e0a39113038508960fe8224a227280494a94d30a2e14540a385330bbe65a48a6926f01324a6ca498317081e444a94dc05523e94a5607780f322194a4673592791d5d4a3e09a86a502e64182946c0491db94a2607280eb1c7d4a160868152a4fb05bc9658134a4f3119401a5277a926114c20f8538a4eb00dc6b25243b1ae03626b2c04b1ac947c607791f0a47341bc0e68f74a46b11c401a521d811e286a8fcc1cd20d547d66c58033045a671a7e8c47108ca3f42889d2a72226440c231913ca08707340e89042a3e3039478951c5afd602cc6b74a01828e45348e291ed038204140c483151402175cb0794d30a661d4c28a851708f6671c14a86092df61f0c0d751ed8bae051ca6985330a2a11ec2618623087547168a691ed238a06340a381c3020212046b591ef23e247d41438321081e430480b86bb006a42cc2328295078a44128fac40f224147c60a391ed081e3e628f7c3ab124947b62ea91c5828e070ca6985330ea6145423d84c31c3353c421d484f809e213a003c17308e204d470c8859000e033a8d0c6f3062a3ad4ba68dd4a2db11ac01a514181d645028a7c1470eee284cb7394d2a29b0d0ca7751478bb2534a8a0d6ab021e210442b8132a27b3e5c01a9014a26b1b14898c76724ed448e01e947ca2370244233841705a543e6870840b219d3bfe02680491dfd42fe85f90f9050e09e48a650f9a17e450413e9174a17f09ec1448285228d42b68a7827922ed428e13e8289216d41d685f827b21c541c6ade8a6a85d3012426a846105d1417e0c083c4a08f0a24c644f1786be0b0478b4ff3a2e646ec37991c49de33fcc83a81cd1de13b6e76d81d7039607547694edb94e607240e38eda86a30b6c1a84a8f8a962a3a5a6cff9169a071c7724ff9a0fa2d347874fef82d2059c7c64a1b943602aa75dc171106d3a967f78ff91d76128c7524ff9894a12a48fc4fefa3ea3ad425692209f433cd426a91909ea3392c26a8eae8ecb20243b287e09e0b0a0414291289ddb0a6c6b44ee3887e136275ec43100653ae63bb85ed0f2a5872754c81927fd3a9e2f085dd0312041412f4e83855238be2f586c50d5138ae353869d0b72669a2b8c16d0a7e15c2713c73f0ea614c270cc0392b0d382e07d8051031a097a704c1070e22120c2824e078242593a702c53f021a55d26fdd6230de637925a6c1c9169937e67769071039a3fba6fac17102ea3dda6f8c46d0ae537b607c808a9bcf379c72a80eb1f5d379e07680f31ca1378e02980550729378602a829101152e7636a86d30d9e2e726ecc0c90fdd3756843909b0de6428a6b1c447315d336e34a868d2bf12ece01e803b006e3a0a581cff9039a3bda57bc30128521aa2577c48d33052b2e9488322958b087cae193af0bbd2ade3178a9b8ef267b254bc8190f160ebc44c4a938c5e67b2542c50912a529fe1f795b894f741b41bf91c694c312342cf4a4d875e670a522d621120528f64548362946f1bac15983eb04e20f1cc0f809d06250dce14b829d06e5289e19b8ad0944302cc0e04a13b2ee14d2500c21f038527c636b86d1176527be048819693d70a6414a82c893cb05b42b893cd13e1276e0769726937301541168d9690c70a24c48484b8d8a5b3a1a8c27910c6212c065800d001e0d424c5c1ef300525de24683f30b5e4b6a4bacc4b079a2fe24b9c3d3178925c61e98b1492df49ec5a94923851662a2134c2690cbe641a47ad27b19b523963a294d291a75fa4156834529e21b14127984c8bfb1f24cdd413f886604fc01943b5817a0516c3494a280c3198438a4003828a17f40018922800b1e242be99e2800725f40018005076a164401d80610c5e234c335866d11ea1dfc4b7991f12d2239448c97f7148925be1da859111ca28da47ac3b50b22239453087852c5e582c51b8a3d11de262a472c8190b0a272c01d964b0442087c045896f160a25dc6b1897491a7000c4bf83cf07a628846ac89ee80c325f4001800500c22adc3598dd51226491470b8aef26520f3c1ea9519144101864be8003000a206403084fd16ce5942467d13f226a185c8914061876a29143598dd51226491470b89fd14c228f436b930a800b0ed42c28005149a25cc40c88f513721984a0f89cb0f8210dcae18295257100162c2876708724e04361961b2cca14cc333897f0286022c05d8dca80070ed435785850ed2000c4898dd507a60014030897113a210e436192610893091c25c853080c3534c0a3875329e100164bd89e529a60f3c66e8a12800725f4378803d006e00e400280031022385c02f946d08fe3f3475285fb231206dc87c400391ca4914367800326162b2c9d38a7e8007000c1e988d28007491401e80092652000c1ed8631142622bc5424005a48a1b3c1da80051c2e4e04530877f29424c2c6ec99dd1479001647283b50c5e000c002805f1022199c334862f0ed2161401e803700c225444ba8a3708720ec405d8ea480c31f3c01e800900c228f428897110a19018601b803d0872515475289771535000e367800280bf1da42c288110f0a) (ReplayFast.packedGroup 6 0x1fcc3f8820c9f8349f407880e331463b7a7d9d07f1e26074c80b4b3b89de13ac59d4fb1a32a213c8c54fada19643448018f8788de00d27c1caf921cd3d9e79c84071e8d3d8e0e68f309d6f409c2039028995b04342378cac9d673d940e6905c9cd305d40b48f7a9c3f014407a808a9bcf2d346fc4d798f9e058c8338791259d35860718f649743555caa98f2e8ce73ecc7d78e51095219ca500c5c10416419c10747a9828e444ca77474987f208421bac13506ea2162339cfb11f5e379c7bc8ec71a8e3eb22c5c0e901c639021b9d0d11f6e3ccc3a49084825b001c0a386f1025a2e2c5d081c303825c841b987b7090a1ec42c587a926220db4a7782970ea619cc5008d0d0116037c07b8bb59f7240c47488a1b011e3cd2500c06f1c3e2b741994373828e2e840e1877729a614ccae18a010ea611fc21c837329de51b473487b31af2040c56e95c89743051c3bb80bd017228043db84850b164c441b694ef052e1d4c0458539004a589a500c14729a614cc3a985152dee671a37ecd6113451bee1108223011504b60a386f1025a2804ad3834329e119ee37e867b0df52c3e5d08ba517562c3c4778bb49d333cd48698fb92062038c0e6927c9403051c3bb94ef06da1d4c5004007a29a0ebc0034e69828e534c29987530a2a145c23f99c729e25bdc33980bd26761b2c34e98b91afd398e7408f991436405a035c47f08320bfc32b8454800f001c8a686f100d6398cad385232979398e00386f1025901ae1a18007028e1ddc378806b0a7138e6acd81349c474dec400866f0d1a606a70fc1470eee0094c5c869d267665fa6d1cfc1207a3a6490e8f4095bb1bacc5c4a63881e102c8724a01ab1214e229dd1bf0822443a217c5d903850c7e7c98f8703963f0a11dc0e51e1504b60a394d30a661d4c035d589338d003e33b8cbd0115001e18a814706aa2804003800f1baa01ac09686f31fba043c099885910864682096c3551d8245047f5406b9402001c18a800f1baa45347eb8189028e0d5407e806b0de60a1c7ee8039021e04cc42c8887047641740b3812d063e0a541e28add24090c7e7ee8777338e14ec89c412d80d61bcc0a3800f14023f7411d905d009600e41438007062a37541aa921b08e20c84096423b86aa01ac3798147001e28047ee8007062a3754087813310b2221c7eb80fd229a014c11d831f052a0dfc82f914f29be4764902874507060ef4a17862b30810c7e7ee842f227108ee7118777028e1d3c0c494d30ea6145c531922480d73f5c07e8a01000e0c540078dd5229a06240a383551fd6043c0998859110e2314035823b244e03cc918906f1b460a541e2921508c2296c01a91fd04f211f418f4da39fd61ddcce3913f0a771d4cb578a13063f35aca17423b80d60d540a38a01001e3fac00383151baa043c0998859118a221c7eb80fd229a014c11d9231063e14ec14a96e720be11f490a8a5b23f914ee7f5913f085f5abc1c1942e863f11748f7423b9402003c913406b86aa051c500800f1fd6001c18a8dd5021e04cc42e88c11fae03f48a6818929a614cc3a999c7052a35cc0359227245a4854837817308da368a035d14d29a6014c1c191c4801f08ec7eb85d9028e3f5c8a6800f01fa01ac14386f303122804a6985330ea6671c14a8d73063e10bc01c81672b2a216429d91ff15bb0c84427453bab2a2174460816708e2174c56e856c885f051c2e98fd8863f45347eb818901fa051c29994d30ea6671c14a8d73050e1bcc0038a011efe3fdc82a9049007205cc23895bb009e21547b3406b80d608ee0038147038101ae7eb85d9229a3f5c003823b0a76003c07e80f30312051ca6985330ea6145428b99c7052a35cc18f8e1f00d609e471c842f22c138e608685d32dae14fc9084e1f821a012c01a96ef08c2482218fcd7301e63fec830810f20a2013c18f4d7380ae11cc045453b828e174c7f3423b800e28040a3835521323f6c087813310b2210c11d974d1d6508ee1908a01229a3f5c007905b0bb2051c7ed94d30a66486428a85170a2208ec01a827922ba10be059929a8477118ca499202801f17640c494d30a2e144410f8162800f45347eb81891402051c3bb81b30e9e001c00786f3050e3f7475a8e2301d649d482e8035143611742328641011e481411d8f6500ae44e407b82950115003e3bb874f06aa3b047f580eb244e48c471c84a90162210442b86a524ea41ba003cfd70bb214ec00786f31fae10bc0d98a01028e534c299851106420a1c1aa8007006a11c4232949323fd001e82a80071cc514ee00782870de63f5c2178a01062a17640a381b329a614cc28894931fa1003e7eb85d9229a28047eb800f01e635cc21781b3028e0d54a69928f0a2a145c42c88430a76012c0868e1f1d6e0c7e18f96ee9c3f03cc50d80b1011a12a4276929b006a09e48b2453b81e639a2217d7210a22451a007cd73036606240a3877706aa387c759921f252a03ac82d959514362164046800f011e210c443853b1ec602c489b805101ee12b414a808b23e61174509842f006a145c8fa827922b935ce0d98315028e379c72d8d731fc63f6c25480b110824f0c94a8f830bb2051ca6985331fc214440b6846d0ada14fca498fd4a52b1ddc0a3874f24eb29c4b904fd794023f5c2079298a0cf1f3cafd87f3024139a6734971320cd3f5e7eb840f24ea)))) (q (q (ReplayFast.packedGroup 6 0x39da738cea30de63a7a1a3cfc90de63f2a144c289068d351e73890c720064ab46a390ca9f2f2104af24f819f02461c22f918e9f0311ac23291809e6744f423091029e5f13847998f2e9efb5e14019428988ce11bc8c3428185020a248934f79a35e40d48de846b050e00d27afcf8d0de63e5a7aac4e1227a1bcc7d64f3381e2409c08696cd1fe6073c3fc916e995b3cbc6f68e9501e2103c813912522ea012c6564f2f9f521bcc7df4e95a1861bcc8714283a06a46f48d7912d1d2a46e4025816908d60a0c0748d929e4f1f3c1608f271cca14940e14f2785823c5629581c29e0f0fdc1ca4eff857a03fc76886ed064a387c1fb83129dfb1f3cb8186a90fee0e52778d2ad006a4032742c04f009a407273ac04d00923b5272fc16b0746397a730ce752e5241da11ec4e1255a404480a8e61047939be140828921613996b54829331f65cc2726c04b1c9922de27092ad21be39cc8718e85214e435c25488410bea5202036cbb309c238fc956806d106a22dc4208e651cf63bf477885371cdd39ee73d853721e53bc67788efd9cea5d5c7834e5f89c213248088e5f202a3ffc80484a90bea2f72778c5f5094610b2769c35b1df93b4602a828d011508f67ff90012012089c2fa84a3047a57cc2164ec3880e3df2758c35d06c2406274dc4e1255a11bc230949322053a667c7835b1f113a3e07380f11d853a1686f8e732eae3c0a732d1191e225d5c73f4e63881a5f2a730cfff06b640126bbc35d2de90fc613a83f11aed396e79a908703a640c272bd6e5210d394e8698f35039a40c2728d0d3038e40c26a7cd4f1e9e43bc0e6904489a311fc17f84d0894b1294b7585371082190ca404e4f806a3914726c0491da5392607680e11ec9391601c969c9c7b3e3485a90d104fa3eb26b0c0f11ac138ee9568eff1aee20c2169c46705a537b60b8816f02ce40126bbd0a320e90e7676b8f331e4e3c54795846b07390a3e7d79195230645c4147902a9a8f05ac29b464b8c96190c31c8cec94ef17d4bde48919d6a5c3c7b248578686671a41ecf992166430435d90168e9f5acc055808f1ea519ce7898e81011e398a2d9c40d1f5113c60288dec87e301540454347a32a11ac8c1428f851245b2099c2272cfd04b676d8ef103a2073c7684007825a188c3bb81470e9e1bc41478007020a47b47e881c113d606242eb94d30a661d2c3a9851508f649d4ce396710116209425d8e6106660be415d4007851e04b43118007028e0d546bb94d30a660d1c3a985150a2207043d499c729de5c841228189044635cc1f881331ca219ccc4a8f2f1fc610ec42c80751086563c6b74133828e35dca698753338e09141f887a9051e1bc4111821f0a22583c19981330bba24bc2e343f180a216cc6b74133851e1bc40968623028e35dc299834729a614543a987a9338e53bc0c485d32b86088c6b98333292e0b54161821f048a14440e097210a2e1d2cb07927b0eee1d3c1aa83f100ea11746ac8d6f143a023417a82f90dda206c3cc8003026613c442b80ab107a4f0476594092acd215e0768fd689e3395c7268e551c9e396c7298e3b01ce09f46b2413389e229dc6a38a1b0156210442b889102664a3a6a3c4ef01c23b7c7aa8e051ebd29de7bc8e3d026a214c42e93c1118215cc74d8e8f1cca3a140ec96f287e335cc16a843b2df6022c6b584a1294606bc3a883f110361e642788fd91fa63f7c7658e591f0203b46a344f19d3213c4058884110ae22449479595026704d409981730026412caf8902089e329dc7bc813510ba23042b984f11d6138f671e8e491c0a39127bcc17302ce3992278c13510b2217446188c109e215cc9034e9980ce018c09a885910ba210c46085731d1e5d4c0768f5e9d1f3ac40738e489aef0a3c00385d90b9a469414785cd0bb2160c111818b025a188c0a38fdb1d1e35dc1e28051244a48bc7b98ebf24263a2407684a90b893a3e0a380bd05823a3a147c12d0c46051c37881c3017a02e41a3828f0e8f12042824347816602f40a394d30a66145428b929b087601d48e2428f828e06f40e1927b0de20a3c0288d590b0e160c2c28e1f04961ea47ed834925e61d1c1a38e470bc607f4ab14e4780a206f440d85cb1ba2201c0fd9916851f051c0e180b9017a06f40968623000e0d5414785e303f2391c74782c11d31391e0a3800706aa3f6c74c428f8b0a160c2c38147038602e405e81bd025a188c93d80070eee1bc440d85cb0f9e0a3c747808b004a66143a994ef220e2092147c35504ea092c7ed836d17420a3c8f78e471ef23ebc7db8fa31f363fbcb504ffba1a63f9e20691769d1f1ddcce3836d0ea60634745c53914265e240454e899d12489c23292049d1311bc23092149cc30414003814706aa175c29982210bb617446b98fb51fc6214c42f919d206256948c84e519ca23a3c7448e8b1cc23f8c23781730c963402797c0e101da3cba7f1d595026a05cc8164fe186861ea27edc29305320db2730ce611ca13e1e75a8e4b1d82039c9484e619c823a3c7448e6101ce3e1a7ebc0e11d913f46a7785d70ea6534a7c1cf8301d203c47444f839ce203b48654e479f06434480190b5214a00d411386412ae1162e2c58f0101c239c271fce471c7e3f427c1d27d1ec73d8c8174f0b9f063c2a71fc0ed01ce38fa7e8ce7901c23c2a723c0e901e2038c7234fc39036) (q (ReplayFast.packedGroup 6 0x5cdc98b87cf2d6e06f429685251f190fc63c880f4847b02f411e428181e2012c0b4974f2e8508f6119823d050206d455980f581ea025c9219562873b425c0e39058850308f4378858524f60a021a3d0030de64052147d0cd0de64462140c0f5012e558c06c8fc3332d08f62c182330b0a08f42ba85870baa2c241f88e6305010a26cc68376850306d47348ba104321bc4140828901723782144c87910aa21dc41c887d051e003c13a82971cea0a243b9866f0c2a393c1a3974f1f4e551c7cf43479f4a551c7ce428f8102295433c878d0dd218b43b99276850306d41408ba101720a3c02a808b051632b2147ce69043221ecc3a90bf08b22d0c1479223073a0d1c7e7803d2e0d0e7693e835d1ef10a3e10c887d2e9e2f7c01c8346850339a45d0821910f2215443e80070de20a0405c800f04ea0a5c1448fab1d8e0f2c7d74289ab2a3a62140ce69043221f4144828f1e5e2d0414082c728ae0dda140d54f073a0a04c114b419cd261d485f845916863ed401c8bde87e308cc11e85d51612161c2c281b51c3e2d0437880b907e2378400782971d4637d420590d7200a119c71d4e75a4ee52ecbc64df5836a431c86184671be92d065a08e3c961308f47238b089c9f012c73a4e47881e10348b94cad882232b47bc8fbc96133fe405c98e9101a17542c3823d0466161400386f1037a14b459d90cf0636391c6f0800f052e52ec337929d30920f4c5844e4788163a5259ec40d081e45c2528ca5109ca2cf25a0d2ad257a3d547784b3ba196102c86d423d81fe08f42c38af99da20e521fdcedf15f240fa11ec5d5046616142b3927b0aea161c11e8b411cc603fc76886f11f1261d422c8b43036a39a4160954f2f82001c59d83fb25d609d45ef8d7701c6391c7e08ec89aef553c5a18bdf0432488c43c887b2e0e220c8f591552f6244ca5efc0f1043221ec43e8835193a28fa59dc4591cd22cec0458a5104ea010459e84e5167e0864911974110f52d06378858501fe001c119927b0b0e3e2411e8575037a14b416282c10c2663a407f8ed10baa159cc3a8e6316812d0e0258e849683294459e84e5081a46ea59fc0e3081a3ce259ecb4316822cfc69e8b3c94a32d2c1e98b18847b03fc3788585000e08cc2c38ed10baa0b041f88a51036a3a8cc2d92eb053661d4956823d1c76039c2778e8f2dea35dc7cb8f110c6a2f7a71dc1b51bea393a59dc999132226744c78d3d1329294637885850466161c07f83f11da20b1415e80b30fee175416087cf31d206f44d4813d1dfe4bac039829b1ada1aa424f841521ea294459d900d02d6436a59dc23d02d64382528cff91c9a5f1c01e92ad167638eca3e8851094629442154ba181de2e82723c0f101c63b2478b8f3894e729cc76d8eeb03b23fb271ecf5f1f2508ce05e82329c3f08ec5d0423f847e0c845d0423f9e6638f2119c47d0a561614003823f0aea161c2ea85cb0466575c96b8e471c3e3adc0e293172ac61034c224e1f809605a40e781cd239e3f148ea8f4b08c204340788e1f04ea20da723c5cb04661614295852308fa14a411f85d50172161c00386f11c8e3ac475bced31d6d3ac6aeb82c1262e0b14991860f1d160c94b4a8eb11d863dea758ceb11f81391e2e582330a56391c11f4ed39f160ee2723d6a308063f12300c0f101c63ce2119c5850a56148c23e8529047e172c05980b9101a161c21280090f9e001c37887f70fe61d540de959707823b4c1bc82331c8e3bf41fc86291cc60f344c34233806208c4af78233330a18041654efd8782365c7cd4ed3884a002416093171da20af41628efd1f12183a75bceb70822102486a45b38b6610442048fba9d333ac409a4e6982de39a211fc47d0a56161400386f11d3215d42c385cb01723b4cac4973707e23e8caeb866f25ae17cc7d497c701e608fa7d4d005080a401a7d1c0b30b960c5421280090a52148c29587cf0fe61d540de95ad0782565c9a78f9b87f206ba11fcf95006a5654230885921b242a4443835f047d3b4e2c285230a523a642c385cb062a109400487cf000e3b4c7c6c3b92e223e2eca286709da71614295847d1d3215d42c385d50b9602e437883f11da6575c96b8f33081650da769c47d0b0a14ac29185291d3215d42ea85cb2bde203421280090f9e1bc43fb87f30eaa06f41e095971c8e08eca498ed32f8d3cce76990fb201a3e4c93c910c9da71bcc799423b81e608ea74cc47d0b0a001c3788e9904ea161c1dc80b907e309d400783f09d3314a423e85230a56161400386f11da615d42c385d51d323e3480190cb1f5a565401a95892e1a216423090a52186221c864835f05fe4b5c2f9861f2da642d274cc0ff05823b4498b8ea31d323e2614d800e9d3303fc16281bd01323b44c3a860f25ae3a2c799832508de03646fa90051c9f00d47c74df59d323ddc7588df51c9d3a660b580351f123a646a28f8a9da711f429585850de2037c03185d51da656242c3800f1bc20a6c85a8f8d20062e848528227021a565404b95e110a53b4e2ea852908fa148c29585850b0e172c86780df000e0b0498b8ed1037a0264162860f1d160c9406c8ea301ce13bc2758bd71da65bd2751cea320193e5e07384ef1da62f8a751cf9321561aec85c4e9f884e105420b8453201539debca8f971b25004601e804b02d6344ca3e9795082a004442080ad08a6) (ReplayFast.packedGroup 6 0x1e441bf985b0ce261d413a82950d3a1a6c34b8459046a4d3cad1836f2f8218dc0ae81632dd2036c08580ab06ea159c1b98a3f063e115c190883702de5f1a1bac37506e70dcc18d842f07a60efa0aec6710d36014c0ae8423033606ec1f8820e884700cc6b78422801b172c006446588d611948f54347881a100c8d440f5ae621dcc128400d80220604006860f0aea004400681810a4657ea006c34700221bc4aeb80f5001a15d4c0180070de20d1caeb80f5001a14ac14485250a5a004402987cf0f2219c49b583971cca1a7434d94572b1a022422c84231b4e02cc16740f58f6208ca006c347000e00341448a5515660e5a006c1ab0aea00440c085291af2003421981bd00a61f3c0cd87911b4e568a006c347000e0ddc0d58575002206042948d79038a575c96b85850baa1e4407a8f272e2a42fc05586412c9a2e842d98f67007205bcb668219001a21dc43d887d27822d647d880cb23ae0b648ae4641815642fcaa986410b6600e40b7821910f621f45ac8c9d24211906aa980ab217e38f474a8e9b02e20d74722460f827a15d4afd4347868e00440c085752bf604f4291c11f03790dd6aa9864b0de63ed4867816f106e013c0248f2c868f0dd409e85250a5a0d1caeb80110302014c3e785750b06058c3c886710d361a5c22c84230eaa369c0cd8a0108630fc40df442f977a2e8c5d88ba71a7a2eda1bac347156600442c1837525e6201a1dfcb0f16f22dcc5bd8d3d16e90dd65598a5503020e5c76880b903850d1e93d86f10022161421795d708fa0d1c99192f30ce10d1e32098130aea190400380110b0a10bcaeb85290a4614ac96b85d5077e0dd40de81f526d6183c3b6834722190efe212800900a61f3c2188bb3016a1e446d3875486eb16140088007085e575c3208425001214a4291852b0f9e616c0de81910f2219c49b58b9d0eaa4bcc3078335062a616403d876d0dee24e449b88c925e222b41ba8a4f0fe60a8c1eb83be949f374c1e7989e8edb180c9d283cf19a501ee527807b0eda44ba527c3d30c051fce0938c4b18be4e9c61f40f58f2206ec07a8a008c83004421280090a5206042ba8d788c07313cc1c8cee88af45e486581cb210510be21280090a5206043e787f3151e419a1bacb7916fe59a4b048b7a868f2cfc206912d1f7a46cc8de816f06c20dd2055c04f009a012478f4011800e161400880ab031a0a541dc40ab8b9602aa147c029149d02ae0088585000e1bc467680ab2bae08cc1448394846712149ad40ab99da004411985850f9e001c3fb87f3085e14b4292813d0aea17542c1860306ee502c0df96b90eaa08c4ac68efd2cce09d414982970056023404e84570c82393c31b828f047e29dc43c887b276220d4055803d116d0a3e3208b4116763a5414783470de605ac73f8d9321ed180e3f987f70f9e1bc42f58755046206fcb368603052e19dcbc28cbd1df919066568b628c6f18dc3208537a406117c8f944f1839e07347a3439d81be5e8c71f4283809e4a32108cded1eee05ac7c7420da7da5c8a008c5cb000e16141198011031a4c5c164406d8a5a1494b88401184660b2400385670b0a08cc53985750b0e17542c1880d002233b403686f12bae19bc141820d09e235dc19299aa841b1324aeb82110a6d01b667686f114e6161400895d70cde17541ce82330992160c2c38007041a01b46a3d0e707fe436a036cd6d00d90836aeb880d0b06161c2ba85850ace001c1068d771a8e5f1a6bbc0f909e20c9406d4d6d813a03e4278832501b133b6295842e976756fc338423f847e05a40ba90270de640ea45bce711d0d004600882330591004611985d5085e14ac26485250a5a160c2ba8a730b0a159c00386f12f862c2400881bf249222dc141c40d050529de7318218916f20341fc85379cc62942008c42f0a561bc42c28a730b065f0c2ea92ad0a4a14b4119800716120e7400892491c7e01b48848e7921b64034878816b095a39da036ce4d116e397c0364011800e10bc29685250de2161453985832f862c2411985d50a5620342c385750ace5f1c1ce86f12f864ab42648bb319da351c07c8ed10a6e397c008804d0096400229bd0d721c6429c53b8e72802339ec41893b110a2398425185371d3e00447394d47b1d23fe45284ced81da39f2217c233085d32b60778f8296c73e0c07980eb1cf12d765a1849e96b3192c31b8834968700acc2b4b41a57a3e0c6a390c2961361d41c3929694e729cc2c295d70ee61bc43629321072929ce3b98a730a5652ea539c7f30fee1dcc2f582330b0a1f3c37881bb29761b1421995a30c1e5e146d38073197a495a324cf110c92405251fcb0916ba18d45ac464983b243b2320c461147d18de32086490c6e33b2096c12d14e52c2631f8b6295e70b04a5d4a558e7e2bca527c02d035d1d2628b8513322d0e76378866f1cde192c871423f82d205d481a423d8f22293a119c5cb046616142b38007047a5a340c696911ad64c5cb9b83b930ea09d414a97c1101a15d42ea83f108b20e740da823f17421d2405e8a55081e3d8a52aca5116810e7611e818d0b0a001cb48968d1ad65cdcc3a8233101a15d42ea83f108b20ee414a97c104ea01cc98b87cf0ace02cc05e98e914aa2e84584839d168214b4292813d1ada3e325a0cd7702de05a47bf4b0994a22d346f386f323f23be252ac007031a))) (q (ReplayFast.packedGroup 6 0x2faa04cc785289a163404c8ed10e7e0e6a141c1710366175c2c2800d00225294378828304664bccae0428382e20114ab1800d0022529429c8bb5244a375408791a505061bcc14291c8850700e41418e891b46489433984ef106d184e12386128ce743fcc17861181ce03cc79a45fb8eda3dd22f8c1010bc508961449415308905c60e1800d002205c411295c08b172c3c88e431fad8251149724171863e05c400680110a6f1bc41c3c5e30b064a1a18fc171008a0c7c1c34523a39250d48d3439d95ee258a1c3c6f10b0a0e1c2408171001a141404080df01f6001c3394387801a05c41b3c0110bc50c7eb7481ba82e316140228007059a003400894a50b060704b74925b0bae14e40e0976d03164c5c1118ed1294a1bc4991892f244a43fc378833304ea0a4c0b8831f1f0e39721a3c0eb01da465a166c011001a0b349ac9258859b00442c2800d294a1bc41a382330cde003400886c5059a1a74ae04347801a24bc0229533001a0044a5285390bae001c5bc8c9d063f489487f84a9058b31f41e98bd682e30b1427784ed238644ec7f2916702e2148a162cbd713ee31ea090c7cf03020484afd42bf83f6518a144cf63219d08fe6bc858a844b175cadf4211969a428204cc58f0b1a2732036d67b01150116008800d2b9d00461a38011036a01b4008852b008901b61a38011036a0d1c0088119001a01b40fe94630b722534112406d8b72004429586f10b0a1724006806d0be217b42f586970e8659d47268801177e246c04c9687177d01b63c880110a4a14b429586f10b0a0d1c00687cf0eaa17042e685830422388c3fe83c116860e1cb8d806d2a924c8c6894211802214943e7852d0eaa08fc008852d0a5618441a385850b9207e42e685c1001a496c03b880107822d0c0a3971b063e18dc7528b9d17be1db491c8210847f0d1c008852d0a4a14ac2e481f90f9e1d542e6839d001a0d9c14482311cca03d47279875167a22dc13a82950a7208fc71d42119c7e3a0478985c5220902667528c171b8e324a008c00d1c82364c0d586f1001a0d1c2c280110b82121472087cf01324c8c15e97c326f61ba43c68e2f0ee616943518af30782568a04cc585002212142e68e410de2003405c8587001e0a7468940119cbe0d1c2e085b91cc2160c00898dd08a60fbc5a14011801a01743e783471c8216e473087fd002206ac2c185870b8217242e680990b0a07e429c80b9000e0afc16082bd058a3b4498b86a9107a08446af841b1ac200942fd808b04ea37e429b42bf967a298c5da8e1f2e3228fc837401181321dcc00882be9cc3161c006937b0b9a17041a38e410b0a07e47308d4f147e3dd4890906f1fd6038cb8c4e618642188c160824d0772294272fc0bd1c81394691c91209c9b1214bc64e458ee61b1450e4e418b9a070a71ed031039e45fa71dc5371c3f2cf491c8e530de62f7a6fcc40d336937d607180e91c95379e07680f301ce39021a8d0d31e26405c1a890c097bf3acc8874b599eca3ad40478b588a6f2f7cba284650a6d0d1e6f385c9068e14aca5a4ded890a19dc14b97549bcf0d1c05e85cd0375368e0b381712079364e49796949af303bc9444d778d960b3a6a3c6f323d12e8605e81ba96131a34cbe4a639742387a500d19722be46fc82e8f6501ca2c221a3c5cd037a1704c0181bf0b0614ac0c385850b92001c006925b068e1ff40de81bf030e001c006925b0de228042f68cad14c6344c676c0ff1f11298e006925b000e06fc0de81870a56600c1a3852d063d2806295852d0de2298c500866e94c70034ab198030a56159c6768d4714c533b60c39317177e32b2531ca632b9a443a531ca6319da3f9c59e4347801a1bc49bd8347264651a4528ca632b6d0d1eab1812d0ace0d1c98b92df052a5f045288d76868f558c0968a63068e56dc676c2c12f822942603cc0719d927364e68073066535de8ec8401232d35b67b2909b03a64172342c5090d09301e603909e9a8f66d42068fb29a27298c7fd4cef989e41fc80b81d521dd33b651f9230995b1f3c3c8806d100132767488ec10de63ad2627cc4f211e073c7fe4c4f8396521a5dacbb51f7119ce96f8672976b3fac3798fdc976707247a74b9d968a2c5c1e88b2696f348848d186f324612dce7d98b731df607347fe4b7586365dd25b9c1c9038e3ba25b1cdf916c607240e38ed696c73c040e990028a7714ec8cb4b59a0ba3f7450d8eb49683394484346738ce62ed259fc03520dd19ce33984111b452cf694c90d29677439c80681d520f52c3e8fc8f70961305ac1a841f783ee5ba234fc499014d131e347869f098d2a3e6c592b494ef0bc4199428380960a0a232cbdf08ca5d12539c6ed0fee640245bc03d006e22da52ad7ed168509ce1168272949f05d46894a018d8a606a3f9cb3d16750d1e1a38d468f4b144cbf694a732fd1e8e1bb839a8c970af416286a88c831a4ca6b460f8d1a64922d9c63f0c6a324a108ce69042114e623b84588a470d7c6a24457855252ba217c7cf30ea637495792b68847128c68943bf8f461c843d24375814203721b9c373080a10448754373a2fa101c86740119abe106c008400d8bb200321b7d7052df606ba190c7732bd50c7e2928b0882bb1a4cc5b40118a2a14e2006c007001a00443da838303024c5c3e785670aea17542c185cb101a5a44b9b83b906f6) (q (ReplayFast.packedGroup 6 0x1454a644ebbb0560e7a75bc46f305d28b63588a2c94b7139468345c5888e1712459c33711650d461fa832914b60d42758c7d11d613ace0a485489d63144c75c4ea3862a53e274fc7870ece589274dc48f284d3a66073982e9d2b1b9c194980c9c8f391c87c46938d261a6c38a4387870e45fa749c27b050a452259dccb5000e3a4a0e7c1cf16753a4e5b483cf166532d665a83cf12e13a3e874917b08064332743c9eb05923a0e1b483b88ccb3a0c15495808cc71994331808a9d0b02440498e4a9cff1a4c34d87188d3f0ad434f4e7b809e01247ac4e798a6611eca674e778f16371a73ac47f1bc139ce1a192b49ce30bb41fe4e6f9cde072cbfc4e6fa11a074477b4e69a0fe3c4c0eb90ee8483103c201917e839f073c0e581c7207d073e84581cf1fed08d612082349ccb35bca6480329cc73d2c82081cd21d5398631f8d2494c314245304e5f8ebe4b62309c6c50c2539760b68179200939360ba8169206d390691490690a7e483a3a6c7410e9a0e6238fc509091e1c7a71fd0bb21f938ee08699ae9c471d1429843e587ca4d7a70fc6cb0c824cec26782af05563af26fcc47b2e051eb63d687a70ea937c62898a469bdb020ccd94dc78eee58726d1c16b201d27c64f887ec9b3706d42994d938eba351a6bcc7592a19098615882609aab1a541864d478ef2595c3cf4d278eb61e7a513c6d13266167a3e5c7cb144d348e1ed8b3299db103420194b30f4132d659b83cd164532b63b49498993b1b9c194977f2ac6607264bc73d0e8a1ee263dc0190f711e8e15580328ed7630c3c5876b0f45302eac199e4980f301c20083ff2185301e86a840b21892fa63b494c8977f123ca13995c976b179c356926a973b3c3c0ec901296f31a4c34d871a969b002425684a31a452cfe1fa839496331b94c064b0fa0a641bc30b90249607484c919861722d52bce1478b43023e3df21a8c2a913ce1b9c1a84ad99fe23bbc0e69072956712142408718899703bc0748e8c84c30984186432d8d7a132a195c32b065a022a53fc32f0662022a53dc3db07be2c2a53bc7c70efe51d49b34a5b8dce034606894f88997132c38d4a3f8bea56724fbcdc715692736356963485df4fb4177496385f64b92176c2ed05f21aa24a6d11720ca07347b6491b8e7e0e5a16ed15305b20b7479241d5923625340ea81d71dd1253677d81d91ff9246e7a7904503a6423a476c8ed1e12402c0e9907891db23b477981cd1fe923b60e481c71db922de3db8b031ff121a6cca8b6a82a321dc43c885f276255cc0a8484bb2f2447a41ec753196916ce23085b2900303b4b8947e1851a29da3dbc19116991e4e0bb8df08ae3118c2b8476d88be296a3a3c78330291d0e0b392848d471edcb9b423b81de08ea345c2772af519a62be8ad8824719a40914273851609ca339c6b1318d193e3c995248c6f1b9ca11461987ea366a2fdc6e10d1517c63bd8d2684b709f412d45c58db218622d9c0ed0b8914de36788ec8a47639c8134389824e18c462f4079b21201e476b81cf1e010e1e6a391d886cf0f7432743519bc20c2a000c0012d050d26827906b0c2e408a18fd0d31e2603941a842cda38e57dc8d242c5b0f217e2141c37322e646b420490e0808b16cc0224233a6024c1c02142259d2612a425691ae8423084407880ef2325084686780f322150426126832080db042403641f7864e0c94045417181e2038c7b04123849a212a090d5ff0df101ee03d911e821703eca38407ba142071c83640459816325a008c07b017a003400880450a6e048403dc07b0a561bc40068011294a16140228367030e042c0a383870bc64e04c72829328163552085c07b0a5a14ac0068011294a011429c85d7028e1f8410f831f09923a9487f82c4808b011405e800d008a004409186f10216178a091c045024306dc03d404580f60114c01852b0b0a003400894a50de204846f68b09270213242d685d709fe32b40b8944f024505c626485ad16121f3c0b880db285253da091c22502450486378800d0b0a01ec16681470242120428296911a2505c6a52998d0422048e51f85228243003400882cd0bc5035624088688157130c4c04099987e0f345f9407b850605c405580990302014c0068011294a17c4adc95fb03ee00bc0138123188a0b0406a85a924b60d240de8d0d0bae4c5c3c881ab064204843ab90ff00f62f5c5f58be928662fca055c09902e2003400882330156175c2618ab3100607dc5d0423382e21bc4055810b890227ea055c0990ce607143c8800d002256e453f982702461ffc34b8d2b02e20fc41c694a5005e3114055868d02160e241bf85f102921bc492c92f304662ed485f800d00221ffc34b868d294a1f3cad194570c6e48942fd80e71d7629ea339c09900a605c4008800d2b9e609c53f95b906fe00bc0138a8f001a0044a5285392ac643fc59483cd163117c604c8181001a00443e7878529ce512cafd86972eb50d9e2429322850702f40b8409982e202f4006801102e202642f886f10e8e02640068366813305c405e817101fa0034378809905060a64aea4283801a062c00894a50de20264ada85d7176a14e49128e890b0a001c8d283b90de603cc13a8b3e81330034008804502e20a0ca528539063e1bc40c580fd0366026416085d7294a496c4d4858319da43fc190836d180e01ec5f98bd70b5e) (ReplayFast.packedGroup 6 0x36d60048e709b67002473b47ad80121eb2325c0090c9536be0048dc695e7002457942ed80120bb26d4c0092e3d0e76004839c9b4b00247224af780122bda6cfc0091c0d154e004855294e3002453842bb80120aea6c7c0092b0524a600489289b070024b854d65801237326a8c009311d28760048a1c8c6f002431b4d4980124d12698c0092f0934b600498fc9a57002494f4c9b80125f6264ac0092f75324e0048d30988b0024acb436b80120daa605c0092e211c2e004870a98130024a874be9801253da5d2c0091a552d76004964496a30024ad144c580121312499c0091265046e004811a969b00249674b4780124aa2354c0090d511d560048754958b09a46ca48af801222ba539c4473291113620b844c8d2b1a5434e871493fb33fc2238cd693ef00243c4941113fa154c035856092b7600c09647db8c8e15523bdc77b074e18f43cf461b8192111cae545eb8fd65414a9185ea8b5b16b43f5453786860e6a277c759327e256c473895d11f61abc3ed861b0a6e60fcb2c804d04f213bc4fb4a4f8ef618d476486da8d9f3bdc3bd86ce93ef05e47aa495fa5365faa177d2e5001203e417746cf8d9e64da42dd4c1222120f6ad781268d2f1a6c24e8d8f0c4d1a3e0048c0a8bdf0e34aa683fc8bdb1bac71745eb8f022e922d6c7790f022d42263c4c71cde41f40eb8f0e898f39bc875439180120e420e7c4e5039d072e1ea81ca897f020477944498d961122252c7111de1034619380d088cb14545f443718e8a20f204dc09b097d0bae0bb8e4c85d316bc98193530e421234395895f0b2d0a4699f8ac483db119c25241ab81ce0ba20c1c4631ac904e63618dca80b302945ae40458fea29ca01ec4631c09002600481ab036e5e3a004cf89001210940c1805500ae3e1c01e83710baa06ac02284a10b5a36d499c81392d3227da022c183007a0dc42e480591c5217540048045095a34b401e818306e217547c48f870d1e1a5c037805700ea14147c6871680b33e247c38e30807b3e240c18f870012109434b868f098e00f438a83711c5a172c0f68d9f008b3e242f585ed14ae292c3198a48807b060c0048425098e0dc402980591f123e1c02b8055008e014401e8e2d03da01145a684a3267236a46c18d4902d2073423241ed80a2015c0048425098e3e247c38e1d1aa2128c5a38a3a83070dc40c185d50b9238ca09cc139001238545278df683070dc42f685ef0522060c7c98009084a131c1b886970d1e07b46d98da90946011438a85cb1b5d01167c485ed0bd6011464a9673193507b60c18f9300120dc434b868f027230242c3858303da1bc438c8da506560bac6228b4d094603fc6c4885a988b00242128e03098e17ac2f68c451c3a324c6e04c4580123e3c47188bf084e311420b8e1283db04e400481ed1b3f128c70d41ed8012109470184c71c363e242f585ed03da01147184c938bea50b46494c459c22002420b98cd1b85302609c81831f2600241b885cb1f161a5c34787150012109470184c71f1217ac2f68e371c4201140f6cf89001217ac2f684a31f1e325464d88e32ce622fcaed8e1283070dc47c486970bd61a3c2f681ed0cde1c6c2e58daf06e217b42f78183052315d462241839f120dc424299fd052209d42f685eb0cde07b4b7f86f11b3e3e4c004803d1c1a30240c184a31f1e238c45f8835084e05d420b8dee9f270dc4716ce290b9638b27c7c4a309ed3e3602a82c113ed120608384811b113e2e2518e20982f0a5416549f7801210942f585ed182e27da706c00908be119c7064f898b0a0dc26cfc1391b5203cc6cf4f8780ea01cccfe4f85840a600a7c1d7d12b7a5f4a749cd6f0a690e3e1fe838f2a9939a63e892a283a33a4c85641cb9cd207440e58efa9e073e140e68ece84a3183c164864125ee09421bac3750d512b6656c8f831e06074c8024f838392071c76c4ebb9d760e623b7d4410edd3dfe28994ce9cbb533c23f85328edf1dbc3ef94849b4739747268da321b93df63cb839a9ef70b24ca082ce9ef31de4b1687a0909f09f44274f77807200f47e64f6d840a29424acc6df05cd0b7616e917f22920b8479a432db34613f4371832d0d2a4fa2196c71d0d7e25641964f678c3e4b8a25fc4bf08353d8e2b6939309e921ee39b873d0abd0006025887710f6217c00088349cbb05dc72e4f619ec2466c13c91609ec309f414391429ebf56c4a948ed08caf195c8984f33ad6a3cca7aac46d0aa93ce62ba933e9e670ab4364860f0c821aa2797c5130a6908be365822e9e2f01cc03883b91bc53c4629c8f1682af18bc788412982ae04a2030c6b900c10b1635682c48ccf199c21b91349e5b24641ab4f278ec60e946a34a278a12289a20fc41f08b53a6e2848e9a9e3f0e7c1cc968d1ad53c5e9bf845a9e234e047774edb888e3b6a18cc6d9088e236c49084df06324bba784c5850bbd3c06940933488931da42c292610872112277fc6dd088e357416d84de9dfb1da46b79644861f1bac1874ef98eb2307c3b08d0a94ef17a453b4ef7a8f25962779c7e1053661d2778d5291b013bbe301983c96eb0a8c1eb8b749dd71d643ce4edf84f2095a76dd2ef05c253aa25cd2612936091c25c4ed78ef254ba769c6eb04da18b225cc6cb09710d5e473875d0d5a18fc1ab8ad081a31bac0684ec9b05260fa20ec41d1abd3b0e3b999229d7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4b4581c51cb65d1cb9a8e91011a5caa056c2410a5a468c2a6919d085a3ee4048919708da05b46084091a32e11b40b690870a7a14fc8c881b71d220d1c04884a9015a2114453949309ee462416981ed082a5f348d345b1836e3a42216c52d210e468c0b381110482465c0978859108615348ce85dd08da5b5c29e853f2322524c8c484a313b63a4407e97470c2235a4216454d8b9a4692296c52d03623ee2296d1a30482465cbb68f3502ce04340fe957d2ead09062e891a483fb06cc7484151a1a6012c8d281510b9207f48ce91890a5a524c5a091911f7214fc493415182a217920fed1a521a605a402591a30b9246740fe8f3501c636ec10c8fb910f223dc74881b52db6421a0fed1a50b92467486997a5210e1e4c7489563040e09020a8d0d302d2012c8d191970bc65b0c43b887910be4ec4644908702a23cd4bab8e91036a5ac47dc4151809605a48d196c310fa230c43c886b01e207f42a695631d2212a40a884f70a7a00442e385910b6132268699881232d14b62df853d0ba2434c02581770a5a019c7098219206221dc42f81548a5b1744869804b19123a44ab1852c99131744869804b19112d065a08e91036a421ca49919108c608e629f82389683012c07494932322118c29f93be8f27468c0bb804b01d2086443c88f72312215443b885f2b7602447dc8b41206204446ef96e30a7a1e4a5a0c04b1c262d046ccc53d277d2d060bd811702ee012c10c8877278237ac7c2816322fe080c79a96f322920e4c1c58c9491ef11a4b844793a92646422a5c24103fe46920fad19d009607d4296cf3501c64efa04ec0312f3d012e7378e910a9607141098d991682394c81891a52f4a465c2a6809d0a5a012c71e837b1ce206148d184a9259209d473b91a72b0a23dc0a383b90d461e643c9919c9ce339c48d14e7784fa0df48a44e719b3240c47dc810d1cde3a441098e53234a2d04bd291972faa216442188009cdf366410995e71ca51536236846108ce46748c891890a9a524a733c0e901c63a4472cd7491e6936661098d989c2711a4231918923221064abb454b8426344a296c0df01ad0e160fc91a486f737ac0bb817502d205bc8ce917720623ee4c01838506f614b42a587549b7b30345fe85af17b93666689837f048135a60388085010e1bea216c167021a00d4097827510b221746b48d73118a23048d39189085a191c9ea4ca386b654ea448cf6f1ea61db47b2474f9c922244724874e957f3cf48dd84d52369250670991c086a72afc772423192820ab4973823106a527de07480e11e1d27be72492c886a70ab4973933d052602f41a982210df636643f8c43509910d4e93282ad25ce4cf414980bd0fa6610c0a18d99099210d42958c9514fe177c2f287f10f16206a0d0c3530342497a4a0c2ad017a36f4aaf4899a4f6328a436c007029920ee53c899d152223bc55343b78a0659e20a2c21d0dca1e1440c941f0b920182002c0050afa007440c83b70ed2144441d82ff028a250241dc7690afa52220a2c5bf13ed00760a2801d0cd619b440c86fb1075051605e801d0cc213f4011883f075e4b440a2483f8f16206444c401d907e206427e8693268e00742c281b72b8520fe40c883b89fa67aa2d9cee51cce413c2d990588a533f4c72c8fd90b663b2a0f8c5291815065e254883e819f033c82881ef040a440c20191d0819f0714067885f10ee065c881840302d247441038f5b01c608620cbc0cf10c220ec0e281f303d207c48e890931eb60ef40888093032d033e0e28e6f1d5a39c488181f303d207c48e890931eb60ef4088809101c227bc067886c9cdf39bc8818e71838a100c0b491d103fe55648494e6f838a06dcb588fd49cd31bac96648ff890a022c14e99a09137536424788ff113534560c9848f329d321e2be8010990b16e45a18c838b7a114a62ec6350c623172640d0b71e3a073480d468f888218ecaa2447380a6506a035c511128215d43b484730d1e01ac29844738aea250428886990ed24dfc2988473259a10ec74f8383306531fe26d88db2ab5309621c948897b31ac4c424b9581c603c426d439f8afa087c1cf47e39c62321c3f183db07be2e5461247e3948232143f195ab17b11f8e5208c851cd220546418817190238c464383a51a2a31fc3f183cd18492e56a328b949cd3290492d8c849c6338c46128a4126d23212520ce6914820f4c6ac8bd89cd30f3c6124e4d83ce5fa2722c011251538de2e098ec9c630f347188bd89c6720442e094e69c631ddc1e7926719090dd6a5783748f131e243b48e2f8a221d52716c63511dd38a638186a89c430f5492e4e1d8f024c2c28492e89c37536cc324e158eba0e947bc4bcd800e2dfa0d1d23b03462f343d1c2af0f45130626084bb0d51249e0b6810d124d384e29f91b48bd71d64a3745ad8bd616b2708c3d52a2d147635b851d11a62f6a706c20107352d1e35f8b46991303a49df493b87a62f6a28ec6b70d6632221cfc5bf12761d4c3cb816107ea653428e826b073d381e1e783d3179d3816151893d0e6217f2701cbad0636339a6fbccbf06362e8a6ecc51131b12b163c185c48abf146428087972c8e157c22a815b15890fa61f48dd89bdf0ab43854af7a8320c1c57b4dcd8736063c6f04dcb81f6513a004c0091cd1371e00495dc86eb00241ba4dc380124be26e0c0091df9) (q (ReplayFast.packedGroup 6 0x3c4c05881b703663dbc76780551e4a014c77486bb1e36502c92d80bd07a627fc4eb85af13c61dcc4d485cd1e5d02c602e8f1300ae3d7472580b103623bec7b78e8501de3d4c22f8417095a109c45f8841015d03be058814700a63ba402e8f13016206c477d811101c23d0402b8f5d00e201cc0b7852b1ed614fc2ac40b19c96015c7ae80551e4a014c77480231d9e1aec78d80ef0162502cbcf87df1eea185cc4489ed07a62b6a058c0531dd201547928ecf0d763c6c037802500e601d46ab83550d4a216442180fd0876540c00384a10162392407584bb00960aec382833315da0f3c17c92c7144903f676780531dd2015479286bb1e3603847a0836529e103be0298ee900aa3c9435d805d1e2603bc1aa80fc81df014c77480551e4a1aec78d80ef281503f602b8f5d1ea6117c0298ee902ce392c07086a510a6216442e88cb10862314460874f0bae3dac29f8f830ade1134cb78a6a81df3d4c0298ee902ce043402b8f5d0be641c4097405d8426045c0778f1b02a2392c6fa81c3006e502c2f980531dd205a402b8f5d00aa3c9402e80fd1ea6181c2958f751ed609f429f999281fb015c7ae816f006e017420b8a6b10a220c407e97ae82a303bc78d82c1023f103c02540ef80a63ba402a8f2501de3d4c08f81510d763b3a0a8c0571eba014c77481b502de14ac77d82391ed5047e0778f5300aa3c9413b803b00a63ba40b480571eba01746fa86bb1d9e05bc2958ac11ed503be02a8f2504ee014c774816900ae3d7402e845f01de392c6fa92c901fb12b47b740ef80aa3c9413b821300a63ba408f8ecf036a2dcc07782811ec903be1098053023e3b3c0da8b731df6015c7ae845f00aa3c9413b803b1dd205a4039805d01fa219c432888d11124d7469a97b101de0b547ba804b0e224baa08fc0551e4a014c35d8ee8822f015479280531dd2051c76781171bea03bc02582c10d763c6a08bc35500a63ba40a38ecf0d4a216442a803902d2084c0708f4100ae3d7402a8f2500ba213c7ba81171e360d9408f883104f2012c16081c2823f015c7ae807100e6355c22f846108c63d4c7b28f6b0c0e56445a8411786aa014c77481471d9e1a9442c888700aa54ec79240e180a63ba408b811f02a20384767416f88be118c7a9852b1ed505460a3811f022e014c02b89dd0f2e1444970411f86b63c6c08f82c10816012a08fc11f06ba3b3a08fce4b022e014c774816b1ede103478981b11df604447b9815310c24ec440085d11ec9045e0298ee900ae3d747b9853f1ed60154792827b02d6017408b8f6508c217347b78f131ac238ec767852b08463d4a08bc0531dd2015c7ae8f730a7e17247b5410f8666012a070d48f0e85023e04780e1143503f60b49558815b182c24340918592183c320866480d3038401b93cf2ead012e0489031009602b48ce817721a605e48bb81731f72045c034908702ca37ac8d285d103de5d842a99197232214bc0db918922363a42056c04b0a9a434c0ba9177012240c40b78fb91bd6360a034c06901fa434a034c0ad0a7a0244818804b00d20dec2ba81f481fb012c048903103623ee40b98385233902b60489031023e012c0b2972102c6152c869404b81fa434c02590870a96024481880ad233a012c84381810aea5472025c0ad233a012c2e491a4809703f4869804b015a46748d180912062465c2f180f1032e5b0c2a78e9110ee21e443e93c110a2230c0878151040a080c8bf8f351f421944b8d949305aa0b8401884152312452425183cb08ce10a47b384f70c86469a0a8c18102c6558c017971b1f41043e07e90d30096468c8cb96c310ee4f040cb8e9101e2178c04890312aaa396207ec0ad0a9a4672056d1a5012240c40568fb901fa06c484391a31316174429e919708da06dc2b68e9111e612a41a3975e81fb159c048903121a617842f2804b1cce384c6cc90d3012240c42b385e1015a3ee40bd811730065b945458203210e45fc79a884705c245241c18a5081d3120c6f040ad8ace024481880e902fe03f486985e10bca012c7338e132d9a4efc08780ac81fb4694048903101d200e46f585d103de154c8cb846d01fa421cadd810f2db221540a8853d1d22593c0168383229201340f188372d7e09dc8d38d292251078eab1861081fb17448cb81ed01f903a68bb80e903c507b6bb6861083c70d7409a41d18a2239e207ec09120625c8429e81e302fa047c8d185d12ec2465cbb68fa11b0a12a40fe40e98ace0244818885510f203a486985e11cce0d7a074d17701d23a4442e88c12f2e469c42c8887012240c40be80fd03a2120c0f641d184820244818917701d23a4442e88c12f2e469c42c80390ace37ac8cb85dd08da07bc2b6853d2c9e0b4c02e935d03a23c141c6860507262d32169c091206207bcab14241a2ee03a4748885d11825e5c8d38859110e159c12091970bba5d1c308424181fa0244818817d090636446f082972292328c89440e990ba2304bcb885510f22164443815105a603a412090d285a7469c048903106be0b4c869435f80960862169c48302fa04140f6cd911bc20a5c8a4912906be54ea0a8c85d1182216442185672346024481891970bca177423684a902fa15b44ed80ad8a7a395a048c151048210b47dc8091068e16c2048c2410a5a468c2a6919d0bba10b47dc8091232e11b484381110292) (ReplayFast.packedGroup 6 0xf34a618be512d21ac427288db11f6288c37a843d246e3054683863517f219a40c04151812202b49db995f31a605441068136861f1b946954277879a306a0cad58d0f5902b60488c3f146202b4126815118da30c4272848b032a204463882770f1e1e34625891f024d09de04880ad0b7228c41268151032a4d3c636800d0a2620446388c3f1862122c2728dd1055600b401482770a8607d42ad4277987e312c48f812703df34ec11697ee832b30fc618848b18da13942dc976b335252940088c4b024e17842ee891f0f06088c2e28c710a0a0e243c2860c815b02445e980ad026d0246caf830f079e0f4c0ca8bc3041a02420caccb5061e4f641e783d301220ff40f78bc712ae25a446d8bc5032a2f3c373824e832b122c2728a232c4606520f7c30f01220ff41e783d3196a4f644e785b726c21e5c5e28d970d36530c13b97fb12d207bc11b8247123228b49d28cd32fed0c3e1e983cf06be374c187801b16dd0d7e1e783d3139e1f44ad080bd2972054412081a309810c3e1e983cf178a657c1268cb503de0be60648c39127e065a126c79118d105460a882ab1ba105466968150832f1b4c24584e509b5054605e94b909fe4ceca76966281fb1b740648c7e812304dc1e983cf178a04dc1e983cf27b202445b789cf196a065ca6180fd12d207bc47d86af06366354615815081230f3c1e98cb5055202445e293890dba530c0f789690d5e23ec17c8151049a0c545e3830907520b2c2db89b885f352e42b198f0849b0f3c1e98bc51ba605442728d07062a0c3c0934137826e657c65a824d079a0f641a38bf30552657c36e8091271207bca00896911f60be45fc835f17ca52e495098f109c2305418a96230cfa1be21afc4e52692341c18a830f18290be6b1c936117ca1a6c7519348849b09345f9824d16fe27fc1a38cb5026e4ed406481970b6e03f45fc81ef33724b545ba424d879a04da0cbcd97005209ea09bcbd318ea28c40cb995f1b2e32d40148137172209ec04c4137b2be28c45e981971b2e0aac01488a5324102b61ae83cd07a60264caf820d18620ff41548cb507c228c43e8835f18da1afc64d83292efe1b9c13b82f90596127424d85a50b42346405c9563071e553495f85b706ee09346d397d708b606f409b97050eaa198c6ca8ab301590d7ea00896911b623ec3588a23310a10f491b8127088e18d4625866918e108361fe87d1092e1b2c6da98f0832f0f341e98c3f0b720d742dd8cb507c216dc62599b912d223ec46d889d01fa31b410681971722032461c831b2eea30c46159268832f30fc2db8c4b0b760aa404882d30b460d7c61881973086600c6a7435f8dba1ac4272848b26e231aa106c3cd07a630fc2e885d329720f346369929186102463e8956301220c9ca28820c81fb657c07e828185520ca4bbf9563270d03f6caf80fd2ac6518ca9981be81fb657c65a836701fa0a041aed3d91bfd0a06c6985b732be32d436e83d3079a2e446188c4b0192122ccdc87811e921fbc4b489670946236c4738f4309be524c2238127118e1e546388a932ec903f6caf8cb506ce16dc07e834709161b7412782810dc60f3c0938bc716de186ca824347a7b2308217cca310fca365c014827707fa2e4413dc0dd12c109de1558c9c849f657c3f2824f017202cc1018cb501ae0be46cb82ab04f609dc1fe83cf12c22dba17cc7e5049e02e405980d7196a03f43e886bf05f2326c1548329270e55342d292bf06fa0e3456c840b16c50be62db8cb507c21b743f283fd05020f3c5b787ed019225a46a18f4f1a36174c169829f00110b4e4ad81bc8503122c5e98bf916fe66e43c080c912d23d243f78d43094e65ea13bccb517e6308407e848b04ee080c6cb827b16fe0ff44b0427b8d7e0ca4aa6822d059509de36e8bd307b61a6c37386e326c22dfc60a8bf9088e66e44b488db09be0324c4d8cb4849f093c13d8bd32efe4ed45bf8c2117e609dc07e427baefe03f41e793d9178a2dbc1ef827784ee067ca318cb507fa03247a38f490952390a13bd63b037e070410f9533300632d41fe89610ba60752127d77f040609dc1e793d9178a2dbc1ef977f0a02093c0cf9463196a0ff40648d5b0b9e3d3a13bc4e12efe03f41018bd317e630845bf93b509161404127819f196a0ff40648d5b0fde16dc3c08bf8849f1afc6ba81bf0c820cbc37d40fd81fa634c5f240fd8406374c05e94b901fa0906382860e8473374c5f2420393fe0f3c4e741fd98161ef20fac44f2c721464bf687d1299e045ccc886970ee642720f7ce07183507b622391d2830307bc5e892fb13f207bc5e8823117c607b40c081f483db307c0f798e317a106060f78bd103da3004981818083eb49ec60e41efa4f64db20f6d27b183a27e41e78d8717a1077e2c381de83c749ec60e89f904620f3c5e84197892e633ca244181964254149b38b7d146e304a0bdc55d10f61444cb3948882eb3c2c27883fa82df1ab43b185f6822f1e5c08b4151978a4d245e1412fa1de2ecc8474117b14a359207ec1a31a5503be05a869e81c3123451340b18e6e388a02ec05d1e2602c40db8ecf00a63ba407083550d4a216446280571eba0154792802500ea1aec78d824f017a10ec44885d70a65038602e8f13016206cc0db8ecf01c23d0402a8f2500a63ba435d8f1b2816496c0778d2f24a60de492f40ef80ba))) (q (ReplayFast.packedGroup 6 0x4742211c05700a2014c8ee864920863b9c29f8f5a87970144029899114ce0f3c0ba8a0d09ca0ab47188d11267508ae3ea800d0002033c40d41dd87a228d2067c5d30b9601c4037805700a201cc03a8817102620645838b011502077454c8447019e16ecb0789a5077228141a083a5138e073479b41ddb2d237a2067cab115022c043ac853d2866171c53299c9088e2c0430a805700e601d433a8acf0c66033a006c00d03ba0e4c53741dd801a07744088815150229bc02b805507961e1c315862f14ea29f44d783df2ef24c1ca0041dd801a29bc65e8a8103ba29e4010801f00460094570877900ae0154c9a896711ce08ac53e86c713b267b43179888845764d44b488fb14fa28ec358822b0c7e22ac536422b80aa01440219835062a4a744d741dd997a4d02006c001084607744098811001a08aa0eec1dd15ae205440c8adb08e60f4c4f64473800e2b4a0eecadf0ba6172c23984ad15b60f4c0ee44ad902e2b4c31f88ab156911ce2e985cb0fba259c473877933da0772211c39300e6108c65e881b08e6015c02a988888e701d44558678884732f402b8055102a20641e587870c5618bc3d98423085314bc583442380aa014c6f1839b07aa0d0c1a5933512d223ec9dc83fb144a0f344f943fbaef20d261e989aa83bb07744f6434180e2015c028805300e60d541d283b9206a40cc26a8ed8854f015c0298511159908ae65e85bd151107760128075028e610c99f8e190a6504b602b805100a6415477084d52095003e93d881a801b174c038806f00a2014c0398075197a1fe440685c10b72003c56d8ad315ae266454f87c50efa04b4247943f0a120644525965b000e4e04481890113da3cb455a400180e2015c029807303ba32f4409881100022b4c56b8565000e003454483b913da01a61d2894120710006028805703ba08ac038806f00e6204c03a8811001e015402382a707f6108c7ac9157240209f4000920702da0d040e681d3157242440d98d0500d23aaa1a0c5df043e266c31a899c8003000429e805100ae0774115807100de01cc40980751022003c1fd8423240211bc7ac80e700aa455c13e82a7008e1764008910112fe05a456397448003014402b81dd045601c40378073102601d4408800f07f6108c900846f1eb2039c02a915704fa0a9c1a084730bb244040b48ac700025b0a1a0ca8d0c6a2a42153c05700aa014c1a4422b80e201bc039881300ea20440078cbd00ae014c5378a7514f218d42b28007001a299c4ec83b9074a250481d41dda4f612b428c84290456159454c81dd1572177c784856715221d643bc87dd12ce239cb2941dd80ae014454c86dd0426087c4c8981107c225aca038873079e28341f58a9913220f844d880c9249e0772115d27b095a1464214848f0f92015c02a805100a614241a98d050a5a1b74a1d878112ca4c64b2d81110a6e1764903853f1eb2383c8ab80930fae1f641e783d30e6a24b4115834105be0a9a29bc05100ae014c1a98ab902e25b6a296d27b085212b42c8853710322c043be85410bbe159c296844707262b7a296cab90a12123c038806f00ae0144029807300ea3d642a28ac711d2269498c852c8a83014402b805306a601c40378021003e01cc03a85d9043e481c4d2853f1eb207640e980c9280e42444e483eb035d14de256927b0a3214be57a80071bd114b6b2e820a8a33014402b805308522c1c1a9848f00a2014c2b28a952876142428c896513464c6410f99750b3d1466247805700a2014ca1d850912ca4c642cf87b703a61764bb844bb8a7e3da2256d27b0852015c02a805100a612ec556995f269e12b44d1869b0bb215d455c8a9506a607347ac954909e3111c56d44bb8aca49ec21487c500ae0154028805309762ac44bc8a8328761e044b3835309e2264c0a583cf142214642ef8ab90ace16140b881cd154e35347918f590eb233ec2a096df0456250a28cc05100ae014c1a985d9240e0f8429f94071eb20fac06489b289e30144029821f0416067425fc3cf142112ee4d4844f095b144c4d494a7004a01d42ef84678362533a22fc05100a6087ccaa444f835211361e78628885329f42148a69135206a4216c3cf141110a6540842914ea10b42b28a66885b1b440118a391476001c4ec83d1141202f415684c90872557a214ca81103229e43bc856514ce1424a1f8a3b0852159c2ef821f131e52844b29319079e2824a51848926864932214c779072629bc9b3896711ce3bac3178633270229b2211c05500a2185c79184d522b50fee02b805124223dc426a922287971e1c56e43a9875e14da1c9c05700aa0e3e3719548870b015c028805311d9043e378806f00e60b5418d810e86f7570ca6685330ab61dcc17f41d18bba17840d881d086cb56c4991435f897e0cca127c75d0eb6001c60641f58eee362c3aa41ef8b7216ac2d4869b0e8a58aa0a8c6b133da58ccc424137812202b40fa8137049e09dc00881510b7207bc63385e10bba088c4c0949883df024404c80ad079a07d45fc815117ca122c127827709ca4edc09b8dd1055616e44088c1d123e4d3c60a878d03dd07d6056824f01224edc09b8dd1005a00a42dc93612ed61e3c40885750a8607d42e1424f849a04de04880ad32be04dca4f83fd06be09dc3738099079a093a1afc091293e02b4caf813707fa054465a80990da2) (q (ReplayFast.packedGroup 6 0x33c53681150f3e0e84cf6931113b10456b188a6f0d7218bc38e86930e2a1a7402b80550c5e2c0c50a8a7d28a628ec9818a690b7648fc6da40cf8ef2015c02a80cf0c5e18ccca88a6e819f1d643cf97f707420d6c11b960d13b101861ea800100ae015402888c700c243fc909916b244a033c537861712d22594581891910521984536831114fa52c43af86b30bee128c00e8a3a80c300743f28001000a01842e3821f33d503c654f85af1495018601280750b0a37c465685e503625c8c21d869b00c1033e9b3933514dd031e1a593c8815b54644c4407994a62a8ca1f8a8c802f1ddc605960c8027007c0128825022d00361c98ad68003000400680cf02ea02b40f18013029a205c57d4013815a078c00b83410002172c00983a100aa014c1a188e50735005e53e881714e9004e0068001019e4d9c4b388e728d60d5405681e3068a05d44b688bd12d224844b5877f0c2a174c028807300ea03c443f88dd12a21e7c1df8441088a1c94393801302ee15b447c88f31112215442896d3026a10ac00b93bf14c6180407180c70259005e0bb856d1182185402382170aaa09e412a801700f20144029807300ea3cfc29180c78e1e19da00bc1cd0392031c08a801680f31ddc028805300e601d409686770e1e01e47958d3f1d8e149c605412d9d9a0da478c401384ae05b42b688f911e2223442f815502a65ee41f080130d063b7c20940f1801a0004067936706aa02b40f1834512d224842e985cb00ae015402380510c5e18f431d82eb045203c40968e3f04ae05b4c51883326ba3e44446888910ca0da40aa844725de096c854412d808e5d140b48177025903c60068001019e4d9c4b688bd12d2236c36b85d30b960154028823b01e2038c26e86171e4108ee028823b08260f5441294d284af014c12b42298c5e003400080cf26ce25b445e85d30b9601441f08473045208ecc50447380ae015402982151c7e05b412bcafd201908a606783e1001a02b40f183450c7a18ec1aa936712da22f44b488db0dae011c41a883326ba228c471888d10b208a4352825701920734191841284af095c26e84df091613da12bc05500a2185c0a38ec48453015402880530452185c80f84d51da908a649086d70f8e17a402b805100a618748248edd209a13dc26980c9094e095c114890885d7015c02a804700a2014c4e382eb0c025d1464084730c2e40ca1a2c983102e25fa1a0c1e3015a000400680cf02ea4d9c4b388e712d2236c36b877f0ba601c402b804700a201cc1a2898314fa27fc3ae83b90ef60e94cf68341248e271c31d816d08e6268cba285bb172a123c556447380ae015402880531902073430b8f36868b205c4f983a528d622ac55e41e3815a000400680cf02ea4d9c4b388e712d224843bf85cb068a18d4003847303c63794cf689d883c7015c02999ed03c62772239c63526ce25a4490805500a629f44ff99610eba2a5463183a1085b3df43cb875331490d1653c8afb068a22ac561434580ae014c9d38a9103c72bc493340ad8002003406781750faa1f9462c8001001a033c0ba936712ca20a401180ad03c629e453387590b6e0d141f983cf14762824a2a9969017a0ab4aaf41e3815a000400680cf0dae172c0f18a3914d2583c148c3d313b1078e0568ae9015a078c24494a31475078e0568001001a033c0ba936712ca4c6453c8a690eb21424b2d8a7703220cd492f842c815b003400080cf26ce259498c896711d625a446d86d70efe1f940568591263a123c0f1853d1bca142422396232cb6171c2a48e1d09be11bc08881c502da039c27b955111c5078e0678001001a02b498e817505222a4452b996907a6078a148c001001a033c056931d0b22000400680cf26ce25a448c87e50b960f4c23984bf07420154cb481470522171a25fd36712ce239ca3599690fc6498c543447380ae014c4ee89d715e2522421c842513d218cc359947a815b05d42e985cb015a0d142db83d32c1e27721a2c51926ce12fc23988d3068a17c454e4519954e16dc54840ad888e02b455385bb133a0e140d484ad879e28a2056cde50c5e111c9b38969124201c4037807300ea667c056939d0c4611ce1e989e2815b16ec0568429ac1e0fee1e98986815b1f541c281a9079e583c05641758c2a174c010801f004600943cc88151032000c0ba8aed15c20fec55185b70b762a344cd8447070a06a41e78a2487f71e649b3896711d625a449088db0dae1dfc023848f160a2a346f28509088e4bbcb118e1d0a92137c13e846f02da039c9ca4175a6ce25a4490817507f629f44a88b0515290fee1fd8a5f160a2a5452d8a7c87f718c4b0c8ac882eb1abc9b3896911f61b5c0ba86f708466214003831507a6015402883fb13ae2d9caa64175884605d4582822a88470f4c00389d884570f4c00389dc82eb18c4317936707a625a446d84471446001c4f4938113ad033e0068001019e05d44088815085105d6000800d019e05d411583cba4f62c1a115c615101a17042dc85bd15f62bb431a86fc82eb01cc00686150002033c03a86770ba6172c028805304561fe43fa85c10b7216f41e58a79029a267441d81752ce61394561938114ad0f2e039861500ea19dc010801f004600943ac83cb15c2266c5518a8d286623bc529967327022af21e5c75900ae18d41e58423131e111c3679103080e) (ReplayFast.packedGroup 6 0xfe000800d197a01cc03a803f0cee04d412b928b04b608ec2de816b133a05e44cc863501e105ae09a8257251608ec063816a84b7095c9458135018e015c02890ff1336289465e8ad300ae008400f85bd0b722a3455181af088e064c84a4257826a031c65e8021003e095c569825b0b7a16e42e085cd151a266c0d784470709096e11d813484af015c02880110b7a43fa09ac021003e008c0128ae1026a09562ba8010826b32f453780250046007c0108ae1007e29e431a807300ea19dc02b805501e2299c2de8b0281e3015c02a8053242a458c29f8b0e807f008400f8023004a00fc570892f021e26ba01fc03f01e204d41fc899a826b04d407880c700224a2c4c4876513460f44003898682f32a34722899081e304d40638cbd038a08ec2dc8179151a2a245068a830bd203c445886ab0d5e674454a4179838a031c11d85b9026a014412a817901e1095665e8127153e14244978953136d08ee02b805121fd07b602b8051269904d602b80530b7a5e82078c0c701e204d44d840f1818e03c409ac16b289903c63c289bb002203c447789b30b72177201fc1350a1a031c01f8cbd00ae095411d899103da266211dc0c7007e095402b8021003e0144029823b280d0956010801f00a2014c4c795b9047716e40d781d4818f1e441f780c6807f0f5401f823b104a2e9478b423b87aa1e14063417981920172078c62f0c621ee43b389b4807f32f402b805100e601d40bc823b0f3219dc01f89bb136e18d402e9215244e13544d7403f80e632f403a823b0f3219dc0288255007e017417080f084ab0f5c512423b82f20f5411d825504ae0f644c242579c6626fa12ac17907ae08ee1ea89ad1452539c1ee85c1131100fe65e803f0c6a29ba01fc3d500aa014401f41f3935a043c512417987aa1f3c3a88cdb0dda0aa4354400d800200340bc81f304522a041ef89af0ea2336c6a483db141108a63c893dc83e7003400091d902f207cc7e3805723a61184028805d01ce1bc411488e309e908a6029972d208907ce006800123b2015c8e9846100a201740738053208a05e4378822903e6473429591df0a7e05b47b1422981ce13cc46f88e127824ec4b789753211e06d474e41f38946478a0f1c3db14610726028805d00ae014c0e44179801a000402b805100a601740a9817903b2072650c905282f303c4028805d00ae054c17081c9130a24bc0bc41c9b1ee03c4028805d00ae054c170821f3276067474a89c907b626b20bcc07100de01cc03a89a5130a1d4466d8d4907b626220a9d1d909aa474a09ac5c1043e178a08ac5e70bd22ad2067c0cf1492263452186b31161033e15186e11a36240c1e893f913c5011e02a80530751003600080cf001a0c4453e400d801a033c08a800100a2017402b90ff0ff6011cc7b89a3019205ac99289c4822b00041888b06819f0034000805100ba01c4037807300ea045409a80cf150104d608a8001026a0f3c0a9416b80a20174038806f00ae014c03980750b720dbc6b684d520a6074c84a41539d2a014402e89311de904d600083cf1262282208ac00131ee00341f683cf146903c6028805d00ae01548ac84d522bd033e4d280c91d2a2722030c05100ae520c02e805317be073426a9052801b0004188800c808f0004188400d80c20004028805d07aa01cc03a80cf266a25a44b28921022a0034078804715920e4c33a815315b5011e48c800107aa01cc03a8135008e0e4c33a40478dba1f1c028805d00ae0154744995112fa2ad42f386b310c6011c902915f09ae24b416f97fd136d011e028805d00ae0154023805301ce1354269905322b224b40b582df04b904d6490800100a2017402b8055008e014c03980750c2a1a3ca2d8675161e05ac0a9897b026a05d490280e7208e20cc42088890002014402e8057240a039c02a91590e3a1a2c46782c12e1e3aba0bac4d50c2e457a09ac1352a89054e31998bd026b135491340f18002018408a8153001b0f5499a896d117a2594414896711ce1b74028805d00ae04d40788afb001a014402e83d500ae0154029807300ea185433a871d161e0c541e78413145207341f6899c81e3014402e83d500ae0154029877902aa1d646a3862f0e3a1a4cca8831508260de41e780f128d62c3c50b81cd07da2652078cab5024e52c4c8994a301e1055602b80551592349ca35862f32a22b6a08ac3d5266a259c47380610002045457d817502aa1d744ff805700a2017409a8afb2c622b6c1ea838130ee014c1df8de50ace377454a417587420e9498889fe822b0004b188061022a2b5c3ac815507420e9498889ec82ab1b74028805d00e2015c6a381350c5e1c743119316822b0184000805100ba045474a89bf019226741f684ac82a7018400081531d2a26fa0a9c00100a2015c87f805d019226740f9840d290504b6ab68d34822b0f5499a896711ce25a4030800100a20174038805700e63a5408a862f0c460ee409a812d074a26aa09ad1bf09aa46da096c05100ba032402b80550c5e1e6c8b183a5130e0fb4226411580023a5434787590efe17a449086dd00a201743cf8de52a8a3bacd0183a128b605e426a8567025a67b408a412d80aa014c21689b0822b0004028805d00aa011c02980c9018a0b7c5008d451a3644e44f782c11d69033e3f283d514f229f43ac95230ef225a44b3891911ce)))) (q (q (ReplayFast.packedGroup 6 0x8e2b28a94804301bc0ce81a90026064402280010042007c011802500d201d453485af147613f42118ae080eb0114a1d896912ca23ec98c80c72cb601d44c940c7808a1b7400084e10cfa123c2458a4309fa2a8cc6a86f913660c54159933a80eb0114a1d89652632000427080572cb6588c07e8a9f246e26ca034c9a3155a29f41f0806880df011402e800100a2014c037845f018e268c0f180f11cc6175c03a40f1808a268c518878114fa34e44b488db0dba1f9400084e100ae0ff4106923714be02b4b2040c780ba117c02287e50002015c02983cf089e2624504943b07c225a4490807507fa48dc09381ed1aba2544223862f2426413c2ed81cd177101d602b8053239e410429f91da80df01140c8807480bb0644022805d033e06742df806f008e01d603a83db079e2ab40348a7c80eb284438f8a0880df00042e7925a80d33a6ccdc405d800217242e78013004a01d4034806f0352168c2db876f000217242e885cf008a1f9402b805100a6011c6a7805d28ee0ff40e6923720a602b41e78c9f141102b62788a7c808f011c506406f80e601c403a806f06de01143f285c700ae00042e4805315e21f4c00f80250a22045a034c0010b9e01c4037807300ea043c1b78993266e268c2d7898d09fa266c00383fa802701a405680130b76043a009c0ad0026264c0ce80c71421004e00080690b92173c0568191008a01c4037807300ea03c41b787d300c226444c7859b105625ac00995152a46268c3e6899c8027015c0298af107aa004a078c00100d2173c0ff819d0b7e0114078804507b6478a056c06900021744034800100a2014c2e78caa80d301440298069129a00042ed922e80d3000402b805300d202b48f081e70bae15742ed8061132102b602280ad033e06741ea805700aa0f6c508889f01e328246328a0c80d3011403480f1015b0f541ed80ac81e301a40788993021f06a44c483cf13461b241e68771130d03c603480f10aca2642078c0450f021424c81898e80d3011402b80533042067c0ce83d500d218a4508855d141a1e042849903141101a60cf819130420f5403480c7879a278cad583cf155901a691780450002015c02985d50aba01a402383cd2b562772034c7811229011e1e78a94808b0004038806f00a2014c0398075008e01142e785db00d2031c4a689a50416067451a83cf079501a6022800109fa2bd402385d50b9e001c502806927fa0f4c58340699602281402b80530aba2a640388073077201a2063c04514ca031c55885af0795031e000806f00ea141402380010b9e176c02880530baa01c4039806f00ea011422f89a510b61c3440c858b16021e6cb0783b93089011602380010b9e204c0378075008a529c282404580de011c063800100a6173c2ed880d01e20114c7640f18042007c0288053035e22dc4c483cf1345011e07880c7026a011c497810f079e07ca087caed021e2712067c203019e0f345184047b1ee011a067c3d30405011e12680470042007c49881ae808f24c4023879126a1011e02386e5000213f43e7801f004a174492081bf0c9649bc03880730772344a023d62f0dca000427e8135197a1f3c038801f004a01440298785028a243c10e8115093e17440df864b0c6e651c31780470dfa2dcc4c789851322033c4c4413586220004037807528821412006c05700aa0032078c0f1000201c4037805700a2014c039807500ba05ac09a81790b9248a4831920b222a07340b480e30432269443c85bb0b7e4ec44288a8115622a642d7843f08862994ba9842713ea130c8fb417981e204d40b5800100e201bc028805300e601d4cb185e110962a642c289a51602117c105819d0eb22ac40c88a350a1225dc53284fd15ea001c1e88a04826b00042e885d7245503c6000805700a603c427e8a65026a17442b28a9902eb112c909413582d601442b3807100de014c03980750bc204d454c80610b5e2ac4b07995f140a26945b981a903b904d6038806f00a2014c03980750b6e16fc55889a50b5e32aa078c52f02d501e654f844714d1018602b80531c8100fe2b38116801b1954ca840018002003401f813502ea01e40308a6501e22ac42d7922109ca2a02078c07100de015c028807300ea2a0487f81c909ca16ec2db9205134a03c454c4061800200fc0068079026a05d4030800707a6275a030c001001a00fc09a817900f205d4028805d00a608ec12b82e914d2139403080c31ada06cc0d88b5884af08ec357825713264c6c4c74257843e4bf422685e48477001c148851332be001c02b802500a2014c03a90ff09ca0fec0308d6d0b9a119a0bcc07902ea043c003834882eb01e4087805100ba015c02a816b24b6271452f86b102f20c5494e830915b629f41ea932909ca25a490288fb02ea62120bcc05714fa4d2449a924526ce48dc56d416ba4b62c1a09ad9c90002003401f8079004602f4aef80072abd03c6030853f0b9a486a03cc07924b62bb203cca7500a22bd402e80570dba43fc0e480f1029a1f744b29319026a2a340b5899b043e16eca418aa300f235840b4848f1472596c05e84c919ee5c642f2852b1ea239520b5c05100ba015c1f080c902a626ec1e783eb144904d602b805121fe008c2db8aa32606294c05e95df32d25154aaf40f1960a015c02890ff0f16011c4f983cd144a0d2c97d99130b8d) (q (ReplayFast.packedGroup 6 0x5cc2b6432d803a0cb2115c0bd04550a2e3b984ac845b022411640f5851603d2189c3f5062502463ea809089970f8453d44bf8fa63cca11ac2ab04690d5e46483568973061474344ad886e096cc91422d8ee610dcb9897c081eb248c1bb822d086e196407a44a58e6e246a24fc9810a65117e2de845e82f715d40bd448185e64b9223cc4851bc111ce34582db1595119e242807088bf1e3c999437b8a220dea227d7a700623d9a080c1010041092614c847b020e249202ac29b00a904fe3bb9923049204fa226c6d10da6330a225c14303790c4e3758271246e0584189845101a60452224ce6b1c96073474044458a42008a220c3e3091e064c458872f0e461ca43988686885b1ab473043fb8bbe06dc26441d18b6e58ecbf681d086bb1afc2c385830baa083438c434786ba0d1a1f5c1b7099d087661f83fb166e31b4372821d189630641f58c54884f144c605421d98da16f410e43fb98da1e641fd98f688473ac409343fb87f605344058c7087f7203c4048c6c803724bc406881100350fbec8b8c4503790fb629a8d0f0a650546319863518b5006e0a886ed1c6e204c21483ef00361bb41fd83ed1886311c21383f3024e25743c6985b246e56bc5168c3508f2320a1f6c01b07de204c21483fb30b60fdc2e5842307d910a63b0875910da0602213cc431416311c2d784ee884750cc6288349186d0fee624943318a505460a883ef8b7a616a0a8cc71189630fc0a88c6d102624ba0a8c01b18aa1df4246800709ca2f4c48f8127317605421f6c1271a3e5f5c91b873f26fd0ae62c1802084c70ae41f68b8504c60fbc5c697cf17221d641fd8b9310261b9405684231702109ca198b86884f051c3bb85b92c1e160c3d24423828e1afc3bb84fd3346594405e98433296069c01582a687f7098c1f78b8d2f9e2e443ac82b907da2e141fd8b0b32be2e1ca19813517010fee13183ef171a5f3c5c8875905721ddc1f68b850efa61944b489671232239c056814717121accbf38b81287e2e1cb0785670b06161c3d087a5041a102c2e5804a87df001c15cc3ef17262dbc15c83d317210fbe1f78b910d920fbc5c892592f9e098c3f28b6f074a1d743cc8b8d1036318c31f88ab17110fb61f6996907df0f4c5b74263971e1f345c8826307a62a5c5b74263971a0f4c13143eda4f62e421f5ce170c5e196c1e5c8ef024d098e0038b6e846b098c11a4061824e1d74b2c402b8556612a013c02b004e02cc03043bfb0ea4274aa441b9b0ba06fa08dc11b188a06e21d9c3e11a450ec639b873f1e3d0ea6959892305a10e7e1a1877730065cbc6d44095812a0a8c1508822873b5364ca480c909d60a84b6f82e2872708549c28412870b03ec1ce40cd846e0ddc06697f686df1b8c28086c086d3146c038994682c30584a9043498d5e1d64cb0844725e21b3c49c840b307d04860908230868b132c86780eb1cf90d062c38020865710cc0114045808a2fa20fac1ef18ce17840d88f2e800300040fa4311800223fa175c001097108c6000823085d300041cf41a38002068a16fc0010f450ade000855e8567000424042a780023a4a148c0010891097e0008dc084bb0004252425b8002198a12bc0011cc908ee0008c7a8457000470f421b80022bca10cc001065508360008a7e83ef00040fb406d800201b2105c001302d080e0008a8e83e7000437d41ed80023a9a09fc001027d078e0008dac83bb000466e41c9800235620d3c0011a1905e6000825e82eb00045f8416b80020eca00cc001003105a60008dd082ab000410d4139800204e209ac0011b8904860008dbe822f00046d541158002369a087c0011a3103c60008da0819f000430c40c780021dd2056c0011b71022e000986a80f300046cb407580023652039c0011b1501c60008d8880df00040d3406980023602030c0011afd01760008d7c80af000415b4055800248f2029c001076101460008d7a808f000448b4045800235c201fc0011add00ce00092b8804b00046b34023800200ca010c0010115007e368812080271ab4941400d82ea48aa000c01f001a000401084fd002601440298023147600942e785d10b922dcc030898f0b5e16ec5344025935229a42d7943f245e206453c4023803e003400080210026011427086dd287625a446d8023135200fc245931d004a136201fc013004626a400f8001004213f402284e1007d008e022801f001a000401084fd0026138402880530b9e17442e48b73004626342dd803f9486123cb1183931495008e022943b12d2236c36e800109c2122c98e84d9004600961c980788047657c214401f801a000401084fd002601140288053003e299c3f1931d1506657c4d489910b9e17445b9401f8aea0a9a006c02124f6011400687790f022bec0028a94801b000401084fd24f6297c53e848b008a1b7427087e712d2236c26c800d32d22a541c980ac801b49ec010800109fa297c53e848b09c2011436e87e712d2236c26c802315f6259c473807100aa007c012807313fe0ee41d299ed248e05543b9800d15b602b430b8a951b9e144401f402380ae001446380ad15290086010927b00460f3c5764023a4f600841dd8007019d008693d8013004249340674021afd2001c5124013a4f60174009802100460004023806909fa15941158a8c808f159454181a9008d01a62d785651481) (ReplayFast.packedGroup 6 0xc8c867848313f61c34a0b43239c160aa46d883231c161bac94985e08647131424195a913f61aa4386852c80770b6c24180df1b620a6c19186cb05de07141a782f721d600ec0ba89251f2a5a8c809434f84ba0b6a191ce0905b708440b882db05ee43ac01d821101be119c2ef42dba21603b473e821105364bac108870f223d0b661b0835b1f2a0614870403b87fe438200bd0bd044e03947878315068a019488e801721ea04b401d82d52d2904b618a83450422039478784c308f6037c6d8888f11061a2c2f997032d2a326c4c0403babe2096488086152599005e85e8017223a04b4bd84017a23a17d423590bd04fe0c5416a82db1e1e5ec44458883119a194c326861517721cec4508799042242f416c90eb223a00ec23597b111065afc191801722210c8e0b6837f2025005e21282371b62063419183b910ae149400b4323a17a447487a85f504fe020419197b108e6100416a88851e1e43ac42096ed20fa5d34b4a8e7c86275a540b8c1712216039c78743099666032461d42b792520e7a15ac49d00450a262e095d684f31e343e783f7246e09c4ad7980f1e0e1294c3f8b4d2ec10576a5180bd02b909461d583ad004108fe31f89cc8397188c0f194bc825f072c09741618626058491b82b1056a0d3c6ce423b841a60320f2c115192907762ba85b72c765fb41bd81b1056e177a0cac81904761f0204ec09d2ded06265e080c91985060e37593648217529c7bf410586ce2c4c59c403d8d1a355201ad56306110056156924b036606242c282ad2c860b2408297010792042c0d881a90786084c1bf83d513d60e8400a81890f32638cc8e8d77097e183c0f985dd08ba1ecc0e4853306ee0bfcc18946503ca13446f3803d0a5216cc01a959502ce34047b0403d807a060c4f88bf507a6330a01ec4d11a0a0d4ca049207095200f4755418392da22f40c18df70825060e98183d317d5042e00a85de820b00542ef81052fd206c4ce04105855a64740828189059235dc307964306ee042c14b87a7032a12ec0d8805682175814c618a4703620f22082c5dd002b06240ee8015020a176c3e041058592590c1568d77323a00540829701079206c424f401583ba06243e9801531861e240c481dd002a0ab4164964331860f240ce836b0ed500560ee81890f320ab4167860f2c860b244f5970107860f241bf85e1075e4beca32837d04a2042cc18803100065ddc3048e4f047e0a240c1919f23323a348178f81230a463429f801513c9060e25c853703060a1c13c91688307060c29790128a6f103c88044b9881e52fa144c85b0512103c9539013030644020eec189059207742f087b31c8d0daec0181c2832b0a5c3e98c9303290776241829703e50626c7182ad323a12fc40d804b0312102c8e34189855a590c1649701078627ac3e9838106d606240ee83b886d712e40e141dd83ba0daa268cfd920b2485c01e920089771ec4268853287db12ec772423b9032007411d85370f5e19841f645379032150411dc8190a6e061440c823b139606dc00c9255323908ee3b481851032040c11d45438d7e0b422a0cc97148d08ee3c5823a8a4f150429389d28a8320fc2c288190a6f1794281850100a514be0bb93968a5b177428085e103da011ccad45278cd619b40f9452382a63d3a28dc20d328d14663188232828b05140c044f386366432278c3b9262e305a225c21f0b7e1782217c81326a90b0e40999a284d339d40f1839a843b0a6cb2581f3017a11fcb924059925e1e442e085b90f9e544c28c86e500b2098c1e68b7f06863f84699807505862c6202cc5190b8216f4a8985b9043a148c28085d100b2179c2f48b5f16ca1ae432a98a709e210ba02cc5230ba2146428085c12a261b942dc87cf0d7e09a410684f10d52016422544f1855e0af40dc42698a3217042de84f32a261b9428d821d16a61afc29185c9166e0a8c28486e1125e651c317852d16ca19541348ea909e201d45b586b5120a244c0a199cd28f5148e28c86e5301a170428c821d0a4616f4a898b3705462d4c28d86e10dca13cc35f832f0e2a18bc296852716c914b6284848d0f922544562891d263224b425385968a47179c2f49972843b146c3c8851933620f5437285c10b7a544c279848d0a46312c10e980d0d7e0cbc38a862f11de049c293c36f03e66714106421d8b8216f4a8984f3091a14643c899b107aa146c29186f1043a31c42938bd30eba312c28486e5125e138428085c90ba2535446c88d711924c642cf81910d7e14b438b844b041914b6284862f11de049c32a826909e201d435a8143339a17da293c5b90b82544c28c87910dca1f3c3bb8343028e149cc0685d107dd149e2e085b90f9e0b0e3bb8147338e0b0c1608a1d0381148e372852312a60f342838ba517f1148e22086ab0546064c28498f5325e226a28dc5190dca544c04c8d330d7e0edc7f0802100ea603438a8055090a52aa28cc5c10b7a544c279848d125e146428d8cbf16962e8c61f86b10daa63d4481890726e6381228dc92f2a26146c5dd8263079a2f3228dc5c10b7a24bc27995130a32142459d82f912a631b228cccd519522d4c5d38c4b0d621102279c92f0fc61424a898c7d168a2e6c4a98c3089e3317c5d88cb712a62d7a277c62d2f9a189a26ecb190b8d135e49183a901fe0b2a066c5f30199134ec9c8136895b))) (q (ReplayFast.packedGroup 6 0x2cea05ac0bb016a3c7c1d8834d04ad019e2dc85bd0ba6172c03298e31026203440883cf0f221f3c0338777028e0fba033c7f50ff21e443e780af1b4a0f3460d8c0317e606045fc8c0d0a1218fc4a988ef16fe019c60a40afb0c60b4a055cc8f172e31dc3f180670692322a04bcba1294602f42648499092a0792033d7d7246e09e43b9937e80cb2044409806500ce06441fc828931c6025c10f83f930ce1704c7699dd0156138406a80af0d9a0f3c0938069187502aecee85c10f22665c2ef8567015603561e78c5081570fe405583cf187502ae0a68759015602be1e78c468157123c3be85090b3e240447588e70a8e1e840a499ab06e5025e03280670322087c1fc98670b8263b43668791332e2034409828931c631b467e8cbf19ce2eeccee83d719aa111c03491cf09c214e42ef406580ce064410f83f930ce1704c7686cd101a2044409828931c60194cee80110bbe13840038975013202340348127079a3052046cc03079a3152032c191043e0fe4c3385c131da1b343c8999733ba1abc00885df09c202343ac8dd70c6a1bd449c88e72cb20ffc206806506ca43b2046c097015602346eb40ab879e314a04bcc3d000e0f440c0408d80d20f3c6244069891e111c522965a80cf087c1fc85c10862083a032c3a1081a301a01dc3a51805005ea9496e4801f005c108803b0652005c01d85e30bbe05c4108800f01be49ec192805107e2206a01dc00f0626005e00780df007602cc00b90cf01ca0364787401781be00ec04680171ebe42f2031c383050500ee00780bd002e42f401d911d00c601946d88097036a3e5403490cf05820bd4857864b00ce0d8471c4069802e01a485e4097802e42f404b80ab05e60bc410740ab802e02ac85e4097802e42f404b80aba19e01a607280691e1d025e00b90bd05ea41f493d800f017a005c85e803b223a36c432582f305820bc485790eb24a6131c65a8067077a2cba046c10d219e0394787800f002e42f4b4a80698606100487540678be617d46fc90f4802f005c78780e5219e003c033808d05c243ac0348db100760b0485780df2b8e43841ad82bd1a6e18545dc92c1223e13143fb86ee811b005c78780e5219e003c160803b223a42bc69a888f110604c404b8069802e3c3c072810d219d019e00b8f0f01ca433c19480171e1e0394867800f00ce023416a809721ea0b0401d911d215e01a451f4097801e037c0554067802e3c3c07290cf001e037c03390f5065202aa033c0171e1e03948678329002e3c3c07290cf00ce023416a8065012e09644478851001e00ec88e80df1b62035488080af14d5035623a8505097a2fa204bc0171e1e039486780d5001d019e00b8f0f01ca433c16a800f0076447406f86e7012e440405590f500ce57c406ac227058242ba033c88f10a2105c007803b223a019c21580af858217d485740978dd61b9c159911100c6037c23a8e6908aa116496090f5082a14f42508afe811b005c78780e5219e00ec03180df0c2a2ee423a808d1cd21b9c22a845921ea4b0420a853d0942025c03880d4812f43d478780e5219e003c01d911d21c20b0485781332f61023630a803b17721a4400b8f0f01ca433c046800e802f005c30a803b177211d422c800f012e5cfc057978681ab2bfc88840af89c25f1c4de4017801e005cb4a408d9b62192a00bc017001e023486782c1215e01a469b408d85aa005c870808d001e094c18a80af0616558c0fd8201038a41f480981112a96224c6a540af862a005c1808282802f003c00b80af06525a52057c0170532003c01d911d00ca037c1608333017a42bc16a82271302096487a84cd111d005e046800f04a6433c05790eb002e5a54046800f04a600ec88e80651b620b5418084c5060a5f1406a90af044e0964447812d110604c6bd890f481ab36c418084c5060a440493d82c7070a4bf410080d520261574888853f19a1005e867800f007636c43788017215e0b1cb4a83f5070902be046800f012e5e1c1ea825305520c2a046c00f2d2a0c1c17d90eb0802433a007c03b0262003c0f686e91cfa27dc1a280ed22165b2c85e82fb0e762ee406f80d9011a0194984833309420a4c0578cf1215d07b673e80ed221604c400789f7068a00ec06f911f0baa05d4c3a81ed0f1e201c17b873b1bb107b601d83451cfa27dc076910b0262003c88f94bf1022037c0ba90bd30ea07b4bdf91011772333c29f90132f6e06fa0f6d11d0f36438414c969b0ce1003e00787991cfa03b488589f7068a00ec88e80df1b62447ca5f8175217a07b4870829906660b5417d983104ba2fa415d8305215e440411395f1111e225c44188c12f6215c487a82492025097673e80ed221600ec032869117720974bac88f884bb018c033857283db037c1a28e7d13ee03b4885800f0742447c2ea803b3186557492482f70fc2497c1fe878b1c19003e007911e82eb0a3440f4131868a39f4076910b021b1c4c88f4069a15e0d6c870403b85b600ec78780e5219e097416d803b1e1e0394867810d21c227dc73e82c1215e01a416c81332a7604c2099c2d5110220e40998131a17a0bc41ff90ea821b00ec4fb8e7d1e1e039486782c1215e0b6c03482d905361c44241806300ca037c1598175124a3e54809810d066607b4098862110b217ccacc403b80760d14b4a803b068a02f401d834505b6) (q (ReplayFast.packedGroup 6 0x2c8a1dfd27b17f10ec693d8c02875b49ec60a43aba4f631f21cfd27b19410e6693d8b9a872349ec5a24385a4f632421bad27b17c90dae93d8c3086cb49ec52c4361a4f6337a1add27b16bd0d4e93d8cb6869f49ec64c434da4f630321a4d27b19990d1693d8c5e864703ac9e8431d869a01e2189d27b322a04da187d56312c6183a186cf4f01ce4762185ca21007d041608291e6860f0d0c3bb83fd020a60ac75d8e0106e2363a15ac4210a420ad2182c34d315508d61a68234860301942de962f26965294346869b0aea376496682230bba14cc1f592c085f7040c09841cd9b6e36340e68d5685eb38ac18742f38e061c2469842f1a83254cc2f242e1af4a5db42f242db891e076c4388875263225b42cf872b32b90b663c5939f0032014a130c30d310e0c2a0e8c48b01f905ee373821904c101ae93d85b72c7205ec2ba81dd00d607b40e842d3834a497a163c2932b19014e9fd940500a50af671482ce820b132c082420f841e2c941ec8bd485771b8c010865f0a350ae66a7946319dd0ace3bf8518851b317ca328bb0851318bc319883c84f31e5c7174277a07a4394b6d908884bb11fcbc64259a45e489425191fa84930f6c1ef8262847f02240408504844b0894c2991b081e3109427096132c2a19ea05ad63b0b6e03c405a423d8f02007a107c3db041d03be10f926e81a7066c06980ee844f0e946c94211907a098a107c3e1162907f6a8e9803037507ee3c581fc83db019440d417182e249ec1e98b6a83cb49ec5b541cf87ce064c4594171800e06020afd7bf0bc905462618a0e824b0f8c22380c91e8903c63a9834d024a03c2099d8f525026802098c6ed29da01da08acb1b29862faa086c03f022e050c09e80e58ee6008c01f84330a62599415c40d5877e19ba05dc0e5112902d63cb8d508157006c1314083833661c2033c6d50639019603298e310262034408806730b6020c0558263016a0c6c05d8b3718e2001c22f85751bb22f4c21e875d074a1b3c09395d701320dfcc2796c122e502eec71806701562044406881300ca020c05d80b4819b00ac10540bb8d5e616c131831b0f221f3c003851108be15d46ec815f087a2cec1e98181149e049c37484512bae2f1416f8391071a0be43b999df25ce2f0a05ac7cf18da29c470340ab8106204c40687cf01560f3c538827681570f3c05a880d010602ac35686b1079a3034a2a8be481572034c71806500ce020c05580b5026e02341e68b230882026205ac0830f9e29c2055c7cf14e2616c05d408380ce616c03298e3102620344088083015602d405dc3cd079e2dfa05ac0b5079a0f3c18d82a307ae2c8c5fc81371806064c284889b013102d60a680b5079e2da460d813719aa0cdc3ae8ce70efa1a1205ac3cf177502ae05583cf010502be0568b5a8157001c5d285070106019cc2d8065102620345b48bbb0a26339c4a98cbe8107638c033985b04c60194409880d1022020c52a9463015e0c6c08680b52bae049c05583dd01aa04cc31a80c91e9a0d9479440b59022203440998e300ca019cc2d8263021a020c52a9463015e1e443e787f70262033406a831b026602d40648d31022a1d543b980bb179618fc798986d1ee102ee06483d30176312a098d4630e7a144c50e80d5016a033206ac0d518e102d60998131016a312a099c973187d04c606482f901761b2c5e1410d9022203440998e300ca019cc2d826301062954a318007015f1e440a68b33188e30ec18483dd1e961fdc05d8bcf174a144c05740bb86aa0e9479e837d2d1a13bc229934d024d020ec71806730b6098c03287911026203440887cf1352020c05d814d166631b46238c5118762f3c2149433074a30b404b81270dd2575c05e86cb06ea613c1be84ef2a9234ec20c84ce81772034c71806500ce26a404180bb019b25c459b40bbb1c6019cc2d82630daa0c6c0088811101a204c03289a9010603346388c3f189631545e9877d0eba0e9417c823f1862317c04b80bb024d0336033985b102201944d48083019a03561e98180819b204440998e304c610a400889a907a62f245e28bc728660d245e1812701762f2cc0084f31272109446480bd019a639205dc6e90f9e10e4361853306ea600c1fd85db116d020e408880d1026638c032806730b6098c04187f7174a1e44057c343000e14540a68b3318da311c6288c3b085250cc6168097024e13bc1be94ee812f23bc317938102a1020e5d2877730b6575c338936f06e2049c491868d01564c841ee866f01aa05448f2406780ca638c409880d1022172c2e785d30ff21fd4033808324de2044406881331c601942e585cf0ba61fe43fa8067010616e42de87910f9e02bc59b8c6d187e025c0de8c313006073a057c0af016b0f4c5e340af88521e4405781bf037a2cb4c01813d028650cc05a8b26810716e43c887cf1b4a020a055cb35166e2ccc59583491651020e2de85b901761e443e7810d0156020c09885333006050cc23839882632d0c64a9843087502ae05d8b430b12389c05594a3087502ae99f98031c4e049c044968d086a08f478382d50036094c5938c2d186202ac3f18747184504362dc8b430b7a1e4409680831c4e10d4086412d990a5232086d4932c4e189206ac14d18a630f462e8c4911de2cd2041c083010e5b9478f40bb974a051c3a4406780ca019cc718813101a) (ReplayFast.packedGroup 6 0x246447d80430df218bc2709381099266049d2407d817a007470386af079e0f4c048826304920c6c5e2933524da25a43eb891911f6010cc6a862f09c24e041da84c9287a4e9200ec145068e0f3c1e9809107a2060400e81e326064d9c03e812687a305141a383cf07a602443ac877907a22c54a50896912ce4c0c48c88e717860bac9d286b32fcd0f460a283470ef21d6435f83cf07a602441e88bc32ffe02f427e98f3076a06440cc8bc52e4a092411b820b0fba1094417824712d21f64bb793a487a305141a383cf07a602441cbd31d178905161e783d3012204dc329962f178e05141c3943303c50e1e03286e50d7e02f427e842f3346652c0dc81a7043905161b5875902890b7621085608453050cc4c41ef858234720b8c86f01ad057e36e87e882a70ab4362812325da5f82097c72f0e5624aa092c06503dd02be0578c49079e1492057c0af3162331c29288d32fd20484665819129961f8a057cca731c633642928231322a1f8c98e8cc6808f05c40a6401780ca24bc03299e900ca08a40978017008e108c5aa4047802e04bc032937b0a1a011c2118cc51752338422380c931f256e405795330ba2638c09240af815e14e40af40af9eba44144889463189d011e00b812f084632ba00bd8e3025e01949bd850d0f9e0e5c00b8b0d16c22d245a78b330dc217a424783d1088e0a8c58f804711ae247426f84d91db613840a9841f0f2236ba023c48f0dc21f2449686b3015d005e032850d26f604bc1cb8591070e32e45cf8c3b07c6064c2de908f017e0a3c8f185af18f217c48f492e305ba011c00b8d4e8be318bc9c08e1719650e1e032850d26f604bc1cb8387079e098a1c3c0650a1a4dec09783970dc203242de8127188e0e1c47785af0c5e078c04b8e17029916f61f181931e9e518c847439788ea115422f845107f610a42478a73281e63d2092c68d18a22d545d48caf024a0f8c0649493128a3d247a38f43094632321c3c263024e0c2461d8d63188d04966288cc516aa2ea4657812519c1011e08180650a1a1f3c3c895b933621734a9495b1072e36a40238af8802f0194adc850d002e01942868317b00606f2139c1b30c1d04be032850d00224a2c09798e30c0504be0e280650a1a00441788273025e353c03295b90a1a0c5ca8e952914a109ce03298f9044609cc0d9813084e7088411181c500ca143400898e32b721744c7c869d0d1a1e4417887cf03aa367cb27802d072e0b2c1398d2905ba0e1c6ea83bd04c50e5e3bb873f2b6257247689317072d04c6098860e884701942dc8803100a1d14cd243ef80ca16f41809962812302445e4436b8ec21d7c5e541e38cc2078cb008c2e83c70dac0f18c330cc62c9c32c866112521f8c4ab834307de30a42f884228cc3374c1b5465983c630cc1b58c270cb230bc33087e3140e1f643318b2703c630cc1b58659185e1d643bc8dd329420d0c0a3896912ce53bcce394f11232239c1d08237185217fc3d08425155d198e1b5821f1ba61ddc1a18d33028e49bc3d499c729e2070c0cd8245017200fc745466186d665a46e946598cb20dac0038dd283c70dac0f18c2d000e0f4c5e143ef86d602b46e941e386d601943c88c6933b61b9432987cf1ba61ddc0a386bf076e0fbc2e685d1044239cc29981e30e2919662938c2c8ca70194cf4465182065722326c7bf0c361ee208bd98d0212045c21b814300411926a2c84de8c7b105431d83cf18ad18ee31d81c9180918ee1e984148c6b00142e385e08c5b3934963462ba14241b40e98f728a5706dc0a381b10a56173410f89a9249a175c26485d90b9a3a948508dd30b8918a61fe91e680a71e2c0294101a5e60b24a84992d328e120c080415d8da6246447d85f90dea627411b84e1062a0572310d3ed2f465c8a024c0491d311116381864a80031f4422280008c3b00a4016895e8c370c4c3da960e851b49ec1464619a4f625d2046d27b011900ee93d803a847349ec11c4189a4f6062202cd27b00b1113693d844c849f49ec1274347a4f60d1a09bd27b026d185e93d8dbc8c2b49ec7014611a4f637da306d27b1df1182e93d996c8c1349ec4fe4607a4f63bba0abd27b02ad181693d93b48c0749ec59d4601a4f632d22fad27b10d10e2693d8388813349ec04c45f3a4f6180a0b5d27b02d5171693d98ca8b8749eccd645b3a4f6666a2d8d27b307516ae93d99588b5349ecc244597a4f649fa2c5d27b2841162693d941c8ae749ec4d04571a4f6267a0f6d27b03d915be93d89c08adb49ec5554565a4f62aa22b1d27b15cd157e93d8cf88abb49ec4e14559a4f629722a9d27b1759153e93d8bb68a9b49ec5bf454ba4f62e9a2a3d27b187d151693d8ca88a8349ec5a5453fa4f62fca29bd27b162114b693d8cf48a5349ec6604525a4f6335a28dd27b18e1146693d8c4a8a0b49ec5e944f3a4f628ba268d27b1455133e93d8ce8899b49ec5ab44cba4f63152263d27b1991131693d8ce2898749ec60d44bfa4f62db225ed27b166d12ee93d8b64897349ec67f44a5a4f62ef224fd27b1a15125693d8cba88eb49ec5b44473a4f631d2235d27b1a05117e93d8cd488bb49ec6794455a4f632fa228d27b177510ee93d8cc2886349ec652442ba4f63422214d27b18d9105e93d8cb0882b49ec67543ffa4f6339a1fdd27b19f90fc693d8aea87d749ec61043dda4f6))))) (q (q (q (ReplayFast.packedGroup 6 0x24425d8de5274e18bc9c0835a812350ec4b488fb1232259c2c287690f021f1c3c3937706b60244317864d099a14242478a27176a1f2c5688191053e12f419a83c881231d8c35685f70bf260d40218425046e14dc18a85311c4e02dcc30803e80cf0f74250896f0f021f1c2b986f1008e1d743ee896912ce246447d88e700ce0d6c356863f17da54f41ab998b008617e4234856b0a1613ac13f912280cf0f743ae82ea80bb10e40ef80bd0271015e00d8540803f16e40fa401d8d8a234c0d09457021208b421981f300460694c38401b803607241e9801d0036048402e851d28ca015c97d924d03220d2c708801f030224ec58d8b770eb23b5c4b489651232227446d88292886019c3f28b1b0ef22fac2e3848b07d21a0c2708213312e33b2033d46516ee1b7c3bc920d0c2e2fac24583e90d06032427384a309c6103c10a82e31a8a17fa02ec01b28ca015c97d924d03220d2c7088121003e0f4c3e2809703021de402e8b71162e3b5c4b48965105e236c98c87d90922019c5df8bd680cf51945b886df13aa27443bc85090b26143c09787e305420a94906882117ba238c68b8bd707d21a0cca48461042e13da02ec6b70b5e35e202bc01b31c6048492681910392007400d863b003e0f4c5f3860d07e616bc4aa88fd0b362fd2024c331143d007e00d98e32c02006c118801f003a006c1e982ad00922f6c5f38e212a2a20ac927930e8093006c457804907a6015c00e801b0c7616145fd94330ebe017460740578d6e006c1568049003e00741e98e2100ae22bc5fb80670f02397c5fe40678b0a0176091866703e60174a32834b02a60b4c123825e80bb206431a405780360ab4710930300921da400d83d32652015ca509301163a024458f40578e561c84927897680934bec00d401f815a006c11880ad0a4e1f6400e801b07a61da400f8be725f62c5c1f0946516ba22bc92685070322012200fc3d3003a02b402b801b0fb216bc97d852717fe277c4f0863b0b0a1da43cc87d316360f84a32834b0f162d744578115249a2ddc1698c95036a00fc5fb896912d6064418d86130f0223ec439808b003e08cc5fe8067095213b42518643272a3a8202bc0ad0a4e006c3b48b8b0b0a14d499f850700ba015c1e1819d07aa06441e9801d0fb2006ca3280490b5e2c6c5ff8b7705f22faa024cbdb17ce27443f18b71162e2f84c2a87810d021b7c18d8a2712d2259c5df88b9003e08cc344889d11d60e4c237925105ce09f402440ad949a006a04bc1c90035022e10a814b03b50076c8a801b8036007428980ad028e1ddc50987a52c1e34cc2e681c3308602e47f08e8a803b006c0a38007003a1ddc1e7808b18a21afccb48d3306863f8473999c700ea09140558a130e961d14012830b1a62009c0cd86e30dce0bcc183408b8116006c0568147000e0f3ccb4809718b6311c3af87810a1250cc0f180bd3086070461d821f03220ecc5df4097803634cc0a38777012e284c29a80ab041a01d42eb85d51a26092c08040978d7e022c00d8147003a0f3c3a587530a2a145c01294ef338e025c01480b3004e655c0f1830b1abe5dfc179821f0b5e36d412491e281571afc05681470eee0834a549895004e00941539985015602e474583110496624a055c1c30382087c5a1408b8036001c00e83cf18de022c055863d0b5e078c05e986f09fa5c94c4a8435041902aecb48c4d000e31bc54b8c73015a31840a387772c1e159c2c38583188234f43d281270b96172437196790575022e00e83cf0036001c6378a9718e665a4626877d015a31843af86b32962257448c97e703c602ac31e960f0ace022c2f540abb2d250cc62640978d7e02f427e80cc81231b8c35f87870cb620640ca836f06d21eea045c6bf0fa218bc31981270dc63ae43ca99070a3e1484312826f05be043c95b407d8fa234cc15b402b836e3a92012c1470a2a145c4af803e803b005c1fc801b068600741d794ee803b00ac1e7802503c602ac0328017003a1b9418787fd06123dca015c01b079e00940f18fe11a660d0c3c88065003a4d2cb15802b0d7e0edc03a80210e361c54242847f0bca07bc752402b98a2311ca1f814c804b019400e801b079e1b2c05e808b00564d2c0b480251876311c03e809718a202440a6409782d201943e787770f0a512c50e81bf0382174409d820a812300741e78b330f9e006c3bb8147012e0704093878d143901f610f94c6804b1b2c05e802b02d204d41c3401d800e006e1e983cf0f8a024400e8e070d5e00940f1848d0b5e006c13186d5063601f437c8949127224dc39287210e460dac3af875925e24c64468892d0d8a06042ce84b5095e0a7c09180a9084a0b3c8988657066618bc09380df0db65aacae88a6a80fb627c0f1401b879e0f4c048802503c6006c1cb8346804b007470381370d9602f403e93d90f9e005c032820f028a63c4a2382ed064a004424c8025037207cc2e887f0841f019412a928a828b007403e93d9079e0f4c0328e0704c60c6c02595292b622f1400b81450f9e02f436586af012204dc58a92e50192354c7b985fb0ffa04e414f86a92abe126411a81f30371051603e93d907aa005a03ec01d1c0e0f3c1e980910fca01f410797ff178a06442478a2733ba2f1a03ec07d31c208dcc788315003a381c36880bd0d5e0f3c1e98091178a4cd493689690fae) (q (ReplayFast.packedGroup 6 0x10a41e69969098503be077809f115e07b2077c105013e0fbc26183cd0852519404f811d01ee112c0a68475098610ac07783ff30ca0f34214924d03220e943bc875d12ce239c3cf896911b6051429e856307e2114436f8231073e1234906845d0c8e11541f4868309ce2b547aa4145829a10ac3bc8e1a823b027c2be94ff098604741e68428823b22bc04f4105b2d2027a07cc14903a615842838bbe81ef15d404f40ef813e16dc04f811d0352027c4948136813f03bc0c8845f08aa03dc215809f0e3e0ffa04fc09f035203ba07bd8e3013f1154077819108be10a404f80f707fe123cb2d882b12d6057c329842a81ef067c077409f885211d41ec845508be03bc0c8809f08a203dc1ff8b430a12123cbeb98f507f6240c3c18bbf08561bb41fb82a9063103de04f84510852115408087d108be03bc21583cd09861ddcc0580790b463ae46d983fb029a37942d8862f29c1027e22f8455085211d454283ff013e10ac07782d528c6032403285b9294a29541fd845b269903be22f80ef0856638c00b842907ee0fe4228847508aa049454283fe81df115407c8429079a130c07b80ef08e903e607b932f08e903de22f83e1249a027c22880f704a609c46ae83fa81ef493421480f7079a130a07bc45f0dba1e041f092ff12ca4c64926842912ce23ac04f845101ee03e4c7a83ff0fa225a449081051d620fec4a8862f0c46181a082c3430f1636cc1d785071d660e6a07cc48b091e0e7c91d83fe81ef117c21e8447246e0fea04fc4290dba117c3c083e125fe2594456931912d2248444e81c50fca0b541e680c91a2a0ff4261894b2a820ffc1a18253062a031c3e883712656117475c814d333e0fea031d3bb0b321f8a02dce6d2e1e3bea027cf031f310136a2e91d28017013404f8383009a018c240809f001654cc1c682828017052c02680630902027c005805b009e0c0c14182cd01ee5db40be8171002e176c29e8271078e051408283d9239e47548f080f92f02472a0a5c04d00c6120404f80bf029646641c191c1080a10448ed830331dd052e026809f0706027c0268063029612040278aa52a66176418182cc8297154429c838d0716347c48840f9a59a099c6b94063813e08040f5804d009e0e0c03191cf1bfa46b407c837280c7013404f838300c608040f5814b080e0a0c6f980f88297013c20391b480c7027c0f58db1009e4404100804d00c603e607c81750d7e1a82026c09f02a601340f59532809b013404f90bd0296080420191508297013485e815325ca4514204804d013e052c8a84153809a054c8a881692eda0f1c026976d21020ef400d84f282d301340a99151080642f20a9c04d05ee451404f837f0816452a0a5c41106fe452a0a2c04d009e269c7ab8996820b013402781271eae28ca038d0452d463f1a01ad1e71ee607648364015844600542c18070802b051410f801502d217342ec8105031605142c1821f044607cc6b5803513d505160a9821f002a05a41fe814b31e217642e685d7028a0de41c08e3516a209620a9c2230335052e10f801502d20ff416a837f06fa088c2e685d90bae069c03896c108fa11dc2958f77029500562e685d90bae062c00a8103034e01c414c83c50b1a5a34963862d28ca5fa41be83812f2656c49d690ff1606054a0b4c0170f9e17342ec816905320a5497987ff0e6e1d14605419b8b0609420b4c58303e5059e302826307be11ca0a9c01b0929052e8b58f7320da3fa49198b03244a484c13e81670355051611c83cd0cc104ee04884be82730a5474141358f2a1892091c22100a9043605c80b3021904860a3877731e61afc15483290092009c1658d33004a092c74541158d4e650a05dd63903b900ae09084a1022a13340ee86bf02461b8c4b78091097e015ca1d896711ce25a446d89650dba122c3e887790f8e12841b7813506b6179c35a875b125a0a7c354849b2e06114c05d87150e3618bc177879d21fe159c2d08e5d0056179205dc091097e1b743e385e72876259424586b5125a259c473896911b615c42b984e10a06136426d843f02721d6c3bc86f10c5e1c446a3879d00960a142b582d7017504e6cad976532a202c42c38ed0826b024425f86dd2c62195427084d9087a649a091c96f012212fc02b943b12d2248446d89650dba122c3e887c7097617a46f28d07088e18cc977862f09c2137c1ad86950d261ae435487731e221b9c9078537094e3392090c11500360e4426686bd09fa125cb1c81ad0fa225bc02b812133120d6a090c091097e50ec4b48921333e12ec371864b3345045600d81e48123024423a98e3097a001c087c3cd07b904061fb8016819b29c41ee40ad888e12ea048c065012224c425e4091877602b4032824d0f22024426640ad80ca0bd41c3409180b2676a023c05707de0e44272805700ce011c00388af0c01011e00d86f1008e1b4c25f87dd12d223ec048839128aa61f41ad40918de2011c25f87dd12d223ec46d88d50da6122c0cb80ad2691019e02b86d30de2006c25f896f00ce0e44358848b09ca024402387dd047a25a446a88db11f6065c056cd41015a0d6a05bd7c70b9617242e6910e815b1dcc18d809790921b14339409180ae006c033839109ca1ac425f896f0de250ec11e8d0712d212ec3c38a2d0dd616a2033c007003612fc4b7805707ba019ca1d89691242) (ReplayFast.packedGroup 6 0x212c01582830352171a015c00100ae372c6a78381109617240e6819d0356069c0ee802b0b8e2d0c0f78267143a1cf40198e78805716942dc802a80af1794351818d03160f1498b40478d9602f47bd93ee80570a841fe400180360002007c1ef2b81000609d800103ca1de4015800f07c64bfa007c00f008e12f43e980cd000207941aa896711ce04ec1d28a9b0c5e011c25e80570696259c473800f0f2e00040f2823132260b4c906835b28d612ec0f5836931d60e7a02bc047097a015c51b806e80af14dc02384bd001e04ec00081e5300a48341ad4047879a003ccb483dc805700ac09d400f8276003c015c6dd00ad003e01584bb001e3ac4189402b801e164409d896f00ae50ec4b48921008e064400081e532c2667c6f2802b322a0d6c31784bd2e4626a43b9849d0b963cbc09f810e801f015c4b780c7015a015c4b780c7088610f4048800103ca029c03385690ad6159c266848f027650ec4b293190a124f6c2e3896711ce25a446d8919008e06443bc87c70ae615c43ca80b3246e0e3c1b48537048e08f41ad85e70eb6349c4a181130196003c41388351062238c42880c509b6024c40e833d067212f4bf483dc818b1db427b84a728f5003e06f80c5172a036c6f0800f02fa0fb2065c001074e0792063c09112de00040f280a70ad215ac2b3813b00ae50ec2668509091e171c4b688bd12ce23ac4b488db008e1de42b985710a92136426f8111029e138404980e710ca177c426935d0426032c1ef83a7105902ce048806703d61e544b785090276015ca1d896711d625a446d8047000207943bc85730ae218bcad786250a6e10f4a4994eb0a920de40628111029e0d6c432864726b9029e09d805712de50ec266896711ce024470e843d088e12ec0338795027600040f2877906d218bc123879d0eb60d6a023c96f008e259498c80a70166011c4b780c702de3ac41ee416f92de011c05980c7097a2594456896711ce04ec00081e5066e0f9429b8ab72b5d031e4b489210002079425d80c732c2015a063c13b097a00040f28779079a031c1ee839706b60d0c1c886330d6a3492063c3cd07ba0d0ca2f80c71a6607640e540b3b22a25bc02389652632029e26683d12cb501be1a5896711ce04ec00081e50ef20c94cf683dd11a60f22023c13b12de50ec02b400182de0eec02387d10f1602440c183dd075e0d0c6d7807d29fa0e6c28f92c3060a01bc00082b507fa0c0c17e80b3014d060e1e6816e82e31064982416f82e212f2023c32b000a05bc023832a82df04ec36887c707b20f8c0b7853700ae4cd44b48171097a0a8c1e6991907ba498c1ad4171915e0caa0b7c2a907c60f6409d86d100ae4cd44b488db11f605bc25d97732b5e48dc1ad862f087a1ab402184df062a02fc0c1416f82760f8c99a896912320cac3b4857702e205bc318835a87c704ec1ea83db2a3212f21ecc4cd07a3123c02b432b8122019c1e2403f854e00fc09e832b0a6105be288800702e20f74298835b084a05ba1e4c42d06b5027ecb2809e82ef1bc40bb40bb8176027a090c121013d00ae015809e878f111404f41318de204c2140c281013d0126024809e815702ac04f40898112027a126c24d013d0bee37882fa85e70bcc04f42d985b2027a1c7c38f013d0aee15d809e857b0af404f41518de2054211fc6f1047d0976378825c81ab1bc406a412d8de204b21e2c527013d0f0e37899de832b065404f43bd8a86027a11dc23b013d052e0a5809e876f137404f43b3b1b6027a0a2c145013d087610e809e827f04fc04f436f86de027a1aec35d013d0e7e5a3809e86bf1bc41af4397b1a6027a120c241013d0016002809e871b0edc04f438b8de266621c3cdef013d0e0e378861486ff1bc430843799d86027a1b9ce95013d0dc66e3809e865b0cb404f436bb23a027a0abc6f102ad0da6bb2809e86af1a4c04f435186a2027a12dc25b013d0cd673f809e86672de404f43318de237b2197d947013d086610c809e841b083404f4329b01a027a192c6f10be90c6637892868623272c04f430fb20e027a0b5c16b013d006600c809e8613279c04f4307aefe027a17bc64f013d0bd6a84809e85df592c04f42ed8c6e027a175c6f10b650b9eb0b809e85af58bc04f42cdb2d6027a161cd49013d0adebee809e856763cc04f42a5afb6027a150cc9b013d0a66b28809e80eb01d404f428bafc6027a141c931013d09febcc809e84f71bc4ac4426f8e16027a133d66f013d097eacf809e84b31bc4a944255a826027a128d2bf013d093e3788676848f195404f41ed8de207b2122c65f013d08f632e809e8473206404f42358e1e027a116c707013d082e380809e84031bfc04f41f58dce027a0f7c6e5013d07ae371809e83bb1afc04f41d98662027a0e9c329013d06b6389809e835713f404f41a78a06027a0d0c32f013d067e27d809e833b140404f419b8e2a027a0c5c71d013d015602a8532823f047c59e417b894a2eac5d794cb173105de32895c9020e17920bac6ad056504ce1f3813282175fb4085413f827e5d7200fc065003d03be0e280ee82e31dcc61241698b761882044c08902f501a636c806882bf16946af41538eb2093a0a6c01b013104e60c2813882971b941614145810e0a2a08ec0652c550416032934a8017002c73d40f782ee664a077c2d504f5027e00d809f01de))) (q (ReplayFast.packedGroup 6 0x133c000823111321234156965b015e15d4294809d036a050c04d836b033a083204ec2311e7201dca8b409b834a077415687d3036206d40a185e506d60af410682350836107424340338036127c15680a703ba1f4cc8a80a925f602b4019968d09e206142c381df03860274145809b078e0e1c2f2409d8462027400e95ef25a100ce1a5925f322a08c421883eb074a0ab4059828b06d6344c72381b50066173c29987f3084a0274253801d04fe157c0f5894f08d502ce1a5925f03220ab492e83d505a651940009915082a08c4218848d0fa602cc0da80c50b0e063c0a4815b11ea14240c497f4818b068410680750b061794299841b078d02ce0d083eb074a01241de81c3046e050c1068075028a03d42c185e50abe08d4cb7830f08d502b6156801b046210c492e83d50696497c24f83eb074a1d74053804903ba06cc11087c3015a0ef427881a1041a22ec11b8075028a2464112855f084a1ad42ff40a9a5f6006cc8a8415093e0fac1d2823108620ab405381dd0696497492f83d503224eec48388bd015202b610995270f8502a6053801b046210c4c8a84150696497c0c893bb1206235448c82ad00920774a3280db1406000424f83eb074a1d7405680a90b06161c01984f1041a391a056c04906d60ef40e181a1046e050c09c802100ea3cec8dc8e97028a0324255951f0bfe157a054c2310862645420a848d0152366c21280ad096212dc14584e10d6a17942af8235003900ce0fc85cb006502b61188431322a10542468425013a12dc00e86b50abd029e05683d3015a08c415680b32662519492e800107aa029c3bc87ab12ce239c06299ed0c5e007417540c5855a49741ea80b3046251949988001014e1eac4b388e70ef202b4cf686b131c664542c480b30da2519411880c5070612341569331000249340c8925d07aa029c3d589652632167c09780e112d223ec46d86f306fe49a403b854a818b1ac4156925d07aa51949988001014e1eac4b488fb0ef2581c11993490c5e00741a940b3b1c602b424f82ad2662519492e924d03da000450183a50636012c12c9249262e06247a040ad803608c41ba82ad26625194000854d05f214fa00ec7732bda0072053c4a511320be429440818696545c1ea9465055a4cc42d682310696545c1ea952324be0644a3282ad26620004c89920d2a0a05ea03bc3d51e0214f4247819107aa51941a587d30922167c395850f32ba25a44b3896b11b6239c439807706ea0e6490687890d06652406494d5069e226410a846103c20e94a35973c80ef1b741ea848f0322167c395995d12d2236c273896b10e61e5c29e946506961f4c1dd80770aba15bc2a6920d0f120a342528e151e4e11c4323855501ee05b40ed407787aa123c0c8859f0e5665744b5887312d2236c2839949019210f40f0814925c1010600087e50b8e152c3f18683329253542518213087a138402085df081a07c455f406d8a26172c2c185850b0e01b403b80a5047608340c582f503d60a5c33a973b0ee62cc2036c5cd0b0e16142c185cb0b7600043e88591010216940fc806d014e2f7c2248cab09522b8c40040818b9a161c2e585bb000216dc04081fd16e502062e585850b06161cb91869b047612742db85bb02d24d8c06e8081015a4e0c12740ad8b9a172c08f40a782d2518c7128457023e020412785ed066101b611d81dd054208340c5869d28c601b2052c007062501de2dd95630b9a172c00085b7062e2dca023c1a907f9004e55d8b9c8013004c3c580130ed2029c02e80bd00121a6403b8b092b7e0a4c1638435020e325401082210385002636580470a2649c4a5381a30011011e118804717920f3c1d840478462004c3b480a5008e029c18a858b00ba02f4365801b0d5a14141f5844d0a7e0f6c247933502ea25a41d688fb32321bdc14f862f05a20ddc31340a7817a35dc11582ab055e577c09e82a70bae070a023c76900ba02f43c28c87014e011c164822f052a1efa053c0a7190e11943c287cf04621da405e86cb020604c405681c11e5e28740f381e933ad02b605e81030f9e01743658143027a0b7c1688293058e008464a84f90991029e64384650f0a1f3c118876900ba02f436581bf023608ac16f82d12abe0b1c0148933041e06ba052c05d00360d32009c05d0462004c9d1834c802701740c08153046218fc35680a5002608dc2fc88c91272029c0c083470492345a053c231017a1b2ca7d831500860d1a009c6ad030218fc02e8153017a029411b83770bf2232449c801309c2528c264864104f60c54c3a983f313a2fba009c1810c7e1ab411b85f9119224e41bb82c5002619ec36686d5062a0354c78987516f5029631f80bd059263941da831501e1024e1bb83c281230aa491b95af0c3e034477695f480df1d643ae8504807b53ec164992b0079019e0ee836f0575015e1168af6809f479c0eb8f72805f00bcb274033806602940278057005606ac2e4841d04aa1e5c16e404f800200cc34d838d27da353c1e081dd0b8e029434d87971efa013c0d585c9083a0b7412a404f8bca066c2bf847880670ab40ee87d300020b0c1cf82b9057e07ac2e383c10f2e00cc1cd82a50752248c26b81b525e65b441378ed10af61792019c0050002077402b84f10b920dc413781851ca2012c027828723e2103c88a9235202d00ae00080571b96) (q (ReplayFast.packedGroup 6 0x2e10f8001001e002c2e685d706e60d9c314400b8442088c033821f0002003c00f819d0ba201d41068275009600a422c8e352456002c909846300563fa40b9802d1d7e06ccab182ed21420ff4027402d807203ac7868322805738d40ee8001300606dc0d8862b04820c1c6e1402986f614440db87970ab609041648ae5065d007e10f80010446003c1b985dd06ce0ff48f191df23b211b406d8f4f061a007c29e80290aae148c27a88e311c24f0c9d884ad2eae3f1c0db8e9c805302040d881d4803f087c2ee8011001e171a00bc3bf088e0eb200ac26300270f342a640118022583c1894011802217240364011814a02ec93980a50022004c10f807900525cd4000802d0442593c00b80150bba01d404483fd00690056bf69273002601e401480150a56080c09b401780261764939960f026d0046009800f0602004400f401380261e5c49487d100f24d84bf680b5063a1a9c34d80170f124c9c2ba87732c8e5ddc04997ee802f02ec009c017005601e401480472f0e65540008013116e06a402a85e100ca0ff202ac02b00f200a40239787002e655400085d51095011ecaf85e300ca00ac03c8029002e000406e88b7008e004a015c02b32be01e401480d701f6178c2ef93632fda4d3c2c294a703da0cd402a96f72ff5015628980550eee584202ad273026d00ae015995f002e000445b81a9026d00aecaf8001002e004c3e88777084e657c00080171096005ccaf8055005601e4bfd826b060a1d143c585a703da04542c1821880ab5fb403c802900e6657c00b802b0bbe1784bfd826b048601d40f6878b0c360e6a015c079005201fc06b8001005601542c7884b056207b413581d3013d015603c82b10bbe17840c7861b03da082c0d6981c805722dc0d48141026d005ecaf980300f200b40b19827010e042a006c01b00be0194497800f00021e440068017000e01ea00bc00f024a04740d982fb04e50036c718065000200342dc84d300fa0152006c00f00020fbc003807b001e638c04680990056005c03280110c3200342f085e51c5a098c0938059063613fc034407b801e638c04680990056005c0328301044618640068e2d04c6049c18d806986be012a02fc01b1bb6003c08098e30ed2321c3c287cf0002019400b83ef1c2e017c178817729fe07ec317837d0a0e1454be694e900d2146426583cb0a8d01a603483cd0a7d01a603484c70aa60e0ca1c84c480d3254c2a588ef0a9d016e004837480af04f415340238906093a006c01131c6064c00381c500ca008c2ee90a1294a17845a197772e4200341e683be8047015c0c9805b00220194c7182e1038a0a3c5a180170ff61ff43e78da500b21b2c05e8d310436008c09e8533086a524c12e812d02ae3b047f58f75011e41ba02dc0650022071402d892f05e1016e0e28efb0186016c2f28b73300606ec0a8853280b73bec84f85d12136139426a85b5212a2434a4988431542016a02bd8e3000e026202ac1c51096518c03d402b803600ac26785290202129402a98e30a361104356805d0a5900ae01580558ca60002015c899099e00ac02a84b8805714a4c71851b099e064c44c86b10882139425280690dda00aa02ac48d31c6146c3c686e90a5228b448198f500570414057400f8ca6638c04e802b028e0194126800f0036019402c808c805f0f341d8402b805601940f7802f016617342e882230442077402a819a805f00ac111822105ae01940f780572b861ffc12885d103164cfc299825f005e09a2010c245047a008202bc0650b9a003a015c02b037a0004059802b002e0b5c7c2805700ca2dca02bc0a70166005c16b8065049a1f3cb608057076d029e00b806503de029cb60832e814f005c03280b305ae3e14054802b8166093401581b500ca03142f287cf05de2d0c0af81b9014609bc1b5402b816609345a18065018a00ac177815f03de1f3c053832e8057005c05987fb0f9e09340f78065018a17941168a1d05de1ddc39f821b05ae0c442f28b4302be0dc405181af023206740158dcc818b03140e180c50166172403281ef0f9e031c1ab80a70315031e2e48485018e03fc14d8340818f093416b8065076d031612681b503721f3c0f781dd1a6102ce032800e815b074caa640a996e60002053c64b038500de01b80ed09525c9c9d896be8143088400c8194813b01940a583b30137010410e4081ab8614cc982841929a1004e0098e6280ef08e4019406381425e1a019c1c9006501062c18587041900ce15697c9006500ee3cb8511010e15e40a1815b0a6605c4a6740338036007601980810ef20ab49988001294208c40538033322a020415693310696497c0c8925d07aa0004a32896712ca239c98c803b0aa615341cc8a9b091a18bcb2d801d0a961e5c03b809a807708c40538033322a020415693310696497c024946501b61b7c4b293190ef20644156925d07aa0004a3287d30076027402083ab14c21512020c9652632018c4b488db07aa123c5df965b0a0e010204ec96b10e6259c473896911b60e141d88417098e122c92380c90c9100ee36f896711ce0644156925d07aa0d2c3bc87d30a7a48343cb82790eae026c03b8683007615942b68361042e08546a38f790c8a1f6a04dc53f06a60e9454d953f0c5e12540f58369083a0e7a040d2fb003600cc0408965263249340c880a7322a) (ReplayFast.packedGroup 6 0x2400f801d00d6132a004c01f000e00343688013000260444b488db11f6008c01580bd001201741e683450a8e1ab43b1815d0c5e0e24318863f0422146cc6a994909c210f4adf98c4804700740098001001a001c00f86d1302225a447d88db0f2e05345ec934909ca065c17c862f062a103c05b80bf002a56bc01e80230172064c1c48511022d008e24686d13022259498c859f0e5625a447d88db07c205349a484e5005a103c16d401f806200760038013000200341f0801d003e0d2ca3299130462497c015819100460be420b86d10fda259498c878b091a167c28387691811008e2a580e10aa5007e00f862f000e004c000800d07c21b443f68969113a23ec0118015063660d433f94d90299008e003801d003e18bc00686d1002600041f081370fda25a447d87e5004600ac5ec814c804718bc05e98e131e2171c1498315064e19ec02884e10992048c2ef401f801a001c01780152b5e165c09b80130002008c28283bf07620eb40c9801f01c200aa011c01d0f32001c3c5802f002a56bc001800d0b2e1b44009800107c204dc3f6896d117a0f34279851909960844284801f006e00aa00fc5090da200041f087ed12da22f44b2931912ce23ac4b488db0fca1b2c05e98f1029a171c4a283150e8e123c01199bf1bca111cb118bbf0726007a01bc6b10ed2123407085850f7e0e8401b84131bf6053201bc6d107c21fb44b388eb042e103c0e38d210466152431c852e805f001c09b800d002600040178505077e0ec4542814c805f0c6c368800107c21fb44b688bd12ce23ac4b488fb11b622741e684d10a32132c3c08509072600bc0a6401f806e3aaa00ec007001a1f9400e801300020f8436881370fda259c4738045003e18bc54d8505077e0ec40c980e100b5007e00680070fca00740f6801300020f8409b80472b5e0ff400f4047801a004c00083e1000e1f9400e80450da204dc3f6896711ce011c1df83b1075a38b40a64047879a0e9403040458302010e1e6851a805f123ca6c80fd0cfe0e74021400d800e004c00683470036004c00082310056638ca328a0305f210ea011c4e900bd004e003801b32be013c023802f008a008c009805d0055004e01187730036001c00985bf00ae011c036995f009e0f6c2e0844d0fda00bc4b488fb11b623540e284e5012e065a011c01b000e004c2df8057008e01b4caf804f07b6170422687ed005e25a447d88db00b200ac5118bd90b86008c2f94059808e001c0324057808e0eec02c404f803601cc97d85468027001c02383bb029a006c023995f000e004c017c48f005d004e023801b00ae001c027801280af006c023995f000e00bc023805700e70eec003814c804716140114057808e001c247804500ae07b42c2802300cb0f340044057808e087c003801b336e178429c9213079a005a023d2fb32be006c2a384cb091e194c0228473024e4d9c4b4892133ba14644a8962332c20e2427280730a35008e01181ed05d2008c0f6802b008e4bf402c40478ed2011400d80070ca6011c317844d009e07142cb87e712d2259c46a88db00ca015c26c84db002e212425984251c4e14c496e850700f214643e5998d069101e66838067879a049a032c00709ca015a023c44d008e165c3f3896911f62f6402bd2fd0299011e21d88f508d613945624023843e194c022801b089a001c22585e509c20e2c11f80470772008c02b847b06320fd4528405780561ac400d8e2725ba0164cc685970fce17ccafe404780561ac400d878b28ce18bc97e86f500b224d42cb9602808b01e4032804701a601ec03380d3043e1bac00385e509f2015c39b87390e7a1cfc3b487730126618415492f5008a07dc09e81990251015e3758ebd00ae5ce41588ed30e821304058407b8dd607b42c287690f0e1194277826d00af015c12b404780f2019403d81ed0b0a011a03dc06500fa0e2c03d407d843e019c2f2407b87ea024203cc16100cb006c02780070a9a0f34032404fb3ba013a036c3d70b2e182c1e6806d0a7d013e02780790776001c0a6804f00f20f5c003807b00da4cd203dc3bb068d01b64b488fb18720f34036407980364bec2a3995f00364bec2398519099650ec5138969032223ec61c97ff005501ce148802a80db00240154069a5f60922033c3f505526094ad7809104e203442338159167d019697d826280bf123c7714059809e001c1a340558916123420b402b803600ac218800f801e013e107800c808f48dcbeb876926fd00e61f08000806b1dcc10f81bd010606fc0a1813d0172096caf680e48057006c023804f073200ac1ba82e7024100ae01581e30072000401a87e3039e00441c2404f806a1f8c3c08039000200ac0f1991b12ca22b498c86df0ab20d9400883850b8a04cc6e4893d0922124c19e833f1042242c2da4047806a1f8c01c80010056078c0038375039e0c4c1c240398056078c1e683751a663f840038075004b1ddc10f995f028e02ac0418025142500ae97d802b078a00ca015c02b06aa00041f080350fc650044b5887312ca4c644b488fb113a1b443c0855906ca0c4ca3283850732493c284831b0116596c5df86890cfa0b944ac983531aa09f40608eb6806b65a41ba83cd03c600c64578032805b123c26c87ef087a03e2015c00706e900a6018861c8017088c00580330b0a028200fc5c723cd)))) (q (q (ReplayFast.packedGroup 5 0xf4a51809b066500f600883d3002900de01486df0d6a2bbc2fe84d10129004e05e8013041900b61f0802c806b05e40748394802b00340048007006a141411c851b074a00a43bc806f099600dc000821f002a06acbff82b3076a610c2a38191003a08dc09587dd177e259c3998a3c802b002401b8001000e077401a85050472146c1d280290ef201bc27984d1099600e4015848d007a007400a86df321638544b4896712da227447388bd153618bc2388025068a179c31986b50c8e019c484830f053e094c1bb82cb062a104c1718ad501c65d12012c50500521de401e80153216259c4738a9b0c5e087c012403d8012077402240378012001c0148239006a146c3bc85052942259c4738a9b248e18bc2b3803704c6074c144803f068900de00481c503ba00d401482d5006e00f40d5994b017a151c0dc85d301dd00f600481c505aa00dc01486df000e00d428282390a361de426594a112ce239c9238567153618bc4b483e103ba0e9403780390056123401e8191008e01241a285e70c662b4435a806706b224240f5830f026a0a7c1bb82ff22560b2c0ef9316809300240ee998d007e67840848437058207cc0df4047801200a41f085050472146c1d285090b2a14648f091ab0076174c98b8e8e807b00240148779091a52844b388e7248e2a6c238862f12ca4c6445483a52cb6167c28c87330a1e5b5c1b1823706420d14319854705ee019a01ac0090052001c11c83cd03020ec43bc80350002064ca50872d12ca22b401e854d1a2a053201ec009005200040c9872d03ea0acc18381d3055200ac24698f50b3e0efc28387970aea0a041309563007a094c1389057075900d600481dd00520f6ca91896912ca4c6401a8015008b0fd418382b703a60aa4166987304ca043201ac009005200d401581ab2ffe528c0c88489116a167a01ac00903ba00a42468aef069a677401a965d077d00fe00481dd0ee6663408495ed086e043401f81f3059e028c0df402f8052548c99a8528805b007497e80008053001c016800d079a00ba013c0090789009604187730d8a515c08495ed021a3c5401f402383ba0aa49588022800f003400380110049001e6998147000e067403a820d04961ea4979836d267e099c14e835c804b011469981470052001c0ee8777004a02ac2c18a1327320a9c3a4830b004e0bcc00540459a66001c0d580bd002602aa007c00f02cd00f600785ee8073003c2c44037801e0ff2018c00f0b8d00be0078472805b003c1f5402383ea02b200fc155019d007603480388027067c3f8400d855a0024024803303ba01dc16c816b00a5002600d80070012007403583b1079a) (q (ReplayFast.packedGroup 4 0xcc004800500850036004800300d60014317801b005200543bc8a9b128e491400c800d0356382402584012a4600a200cc029005a00ba006c00900520dcc2d5800f25fd000e00480030c5e006c01485450dba089c1e280ae80070d5429e803d007e00440018031001a178c70485e10d465182006c0090a7a00440018031007a0d54110822300325c3401091c72b8a0e94909801b0c1214a2001c00906aa00f410f800d0bca1a8c29e801f006a0ca4025853b14a207ac07995c50bc6081c1028277050a10441d283a3290644140018580806b0024242821f041a061c0de401f86aa00f410f800d0bca1a8c004821f0bca010410f8a5103fe178a006c009078a007c01f8e09043e00f40068a5103fe5182006c009007a087c01f800d1c12007c10081c506aa1a8cb86817f030a1784bd281ff29f201c41e9800e803f00f401f8e090096087c1aa801f0bc21a8ca0b401f8012007c70481a7043e011400c970d1eda00242e481a7043e07146d18035040e011a022c0090b923824100821f038a05940ac8045040e011c0c281bc808f012c8f8827708220c7c2279476808b00240ac81a703ba087c104969501b2018c0dd82af0d5206143a6401f80123824025819d043e14f41a882a907ea02140ac9825003e57142e494770812013201fc0090356) (ReplayFast.packedGroup 3 0x440ce8005001f002400585e4801b161c00d800d00220052006c0030012001c013818100521de411085e505de1384015801100aa14fc36e991f12d2236c0ef8143007613642f09493002e00c491b838f038a08a40ac801d06fa01c2001c3550626001400d8009001e00a41aa8313079a00e41e2800300660c2400c800d0a3613cc1318b83005601542a393350ef238544b4896712ca002c2b388db2632179427094d509b20004cee80250a320d14284965b0886179c568833b006d003e0048003001e00b4014400f8612003a00cc0bd0012000c0d595bf0531003600d808c800b006c00a4003803600240068003000a))) (q (ReplayFast.packedGroup 2 0x12c014800b0d9a07d40f5930b003a153429f83ad12d2236c77f400b8006002400380270022006c01481810ef20054002800b001a005cb868a5107aa1fac4b489210c5e14fc4a883ad071a008200bc0090022006c0028015065d004e00480bd065900160048041000a00240068012800b0024006820d0012) (q (ReplayFast.packedGroup 1 0xa43bc83b1001a00ac246800b077e15d4cdb800f000214fc270807507c207443f7854d017e008a005c00900060044003801b076200ac2468005002a) (ReplayFast.packedGroup 0 0x22001400d8015002600240018007004e004400d80150302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38284 : (runProg 6 (evenMask 217) (s38284,get4 s38284 0) p38284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h64 h78 h86 h91 h96 h103 h106 h110 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38284 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3259,Z7189,(R u1 Z5 1)⟩,⟨Z748,Z4309,(R Z7820 u47 47),Z748⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5394,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2598,(R Z6600 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z169 68),Z3488,(R Z7329 u47 47),(R u68 Z169 68)⟩,⟨(R u4 Z984 4),(R Z4552 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5676,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z6792 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3737,(R Z7471 u47 47),(R u68 Z373 68)⟩,⟨Z1169,Z4728,Z1169,Z1169⟩,⟨(R u112 Z2073 112),Z5867,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2893,Z6934,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z581 68),Z3962,Z7660,(R u68 Z581 68)⟩,⟨(R u91 Z1374 91),Z5223,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2278,Z6206,Z2278,Z2278⟩,⟨(R u57 Z3011 57),(R Z7050 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,Z7222,(R u65 Z25 65)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4405,(R (R Z7839 u64 64) u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u65 Z1703 65),Z5417,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6670 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3546,(R (R Z7396 u47 47) u64 64),(R u65 Z214 65)⟩,⟨(R u53 Z1036 53),Z4634,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6858,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3789,(R Z7488 u64 64),(R u65 Z427 65)⟩,⟨(R u32 Z1202 32),Z4949,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z6965,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4115,(R Z7683 u110 110),(R u78 Z631 78)⟩,⟨Z1394,(R Z5265 u103 103),Z1394,Z1394⟩,⟨Z2332,Z6306,Z2332,Z2332⟩,⟨(R Z3075 u64 64),Z7093,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3375,(R Z7262 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z891 86),Z4480,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1771,(R Z5541 u103 103),Z1771,Z1771⟩,⟨Z2678,Z6719,Z2678,Z2678⟩⟩,⟨⟨Z289,Z3633,(R Z7422 u64 64),Z289⟩,⟨(R u86 Z1114 86),Z4683,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1962,(R Z5750 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2784 117),(R Z6883 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3835,Z7567,(R u78 Z478 78)⟩,⟨(R Z1256 u27 27),Z4997,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2204,Z6058,Z2204,Z2204⟩,⟨(R u121 Z2935 121),(R Z6991 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4245,(R Z7724 u47 47),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨(R u112 Z2437 112),Z6378,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3103,(R Z7127 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3424,Z7285,(R u4 Z151 4)⟩,⟨Z944,Z4509,Z944,Z944⟩,⟨(R u4 Z1825 4),Z5576,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2703,Z6752,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z335 4),Z3690,(R Z7441 u47 47),(R u4 Z335 4)⟩,⟨Z1146,Z4709,Z1146,Z1146⟩,⟨Z2030,Z5828,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6912,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3880,Z7625,(R u91 Z538 91)⟩,⟨(R u30 Z1305 30),Z5047,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2239,Z6118,Z2239,Z2239⟩,⟨(R u57 Z2953 57),(R Z7024 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4283,(R (R Z7791 u47 47) u110 110),(R Z731 u47 47)⟩,⟨(R u32 Z1563 32),Z5359,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6450,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7165,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3291,Z7194,(R u1 Z9 1)⟩,⟨Z752,(R Z4380 u103 103),Z7825,Z752⟩,⟨(R u32 Z1614 32),Z5404,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2605,(R Z6626 u64 64),Z2605,Z2605⟩⟩,⟨⟨(R u68 Z173 68),Z3495,(R Z7352 u64 64),(R u68 Z173 68)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3743,(R Z7475 u110 110),Z384⟩,⟨Z1176,Z4921,Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z5871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2900,Z6939,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z589 68),Z4068,(R Z7666 u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1379 91),Z5229,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2282 106),(R Z6224 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3028 121),Z7068,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z7229,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z4412,(R (R Z7845 u64 64) u110 110),(R u1 Z823 1)⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨Z2662,(R (R Z6690 u47 47) u110 110),Z2662,Z2662⟩⟩,⟨⟨Z228,Z3566,Z7404,Z228⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4641,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1939,(R Z5723 u103 103),Z1939,Z1939⟩,⟨(R u117 Z2752 117),Z6864,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,Z3800,(R Z7511 u64 64),Z436⟩,⟨(R u86 Z1212 86),(R Z4968 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2176 106),(R Z6018 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2920 57),Z6973,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4120,Z7699,(R u78 Z635 78)⟩,⟨(R Z1418 u27 27),Z5288,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2344 u110 110),Z6326,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3086,Z7107,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3384,Z7272,(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,Z4492,Z899,Z899⟩,⟨Z1787,Z5556,Z1787,Z1787⟩,⟨Z2683,Z6726,Z2683,Z2683⟩⟩,⟨⟨Z301,Z3641,Z7427,Z301⟩,⟨(R (R u86 Z1123 86) u94 94),Z4688,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R Z1972 u110 110),Z5794,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6895,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z493,Z3859,(R Z7577 u64 64),Z493⟩,⟨(R u121 Z1271 121),(R Z5008 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),Z6078,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7005 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z707,Z4252,(R Z7732 u64 64),Z707⟩,⟨(R Z1498 u94 94),Z5332,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2485 112),(R Z6400 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7146,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3430,(R (R Z7289 u64 64) u110 110),(R u4 Z156 4)⟩,⟨(R u91 Z952 91),(R Z4524 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),Z5580,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6762,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z345 4),Z3718,(R Z7457 u110 110),(R u4 Z345 4)⟩,⟨Z1154,Z4714,Z1154,Z1154⟩,⟨Z2036,Z5835,Z2036,Z2036⟩,⟨(R u117 Z2843 117),(R Z6916 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,(R Z7630 u47 47),(R u4 Z551 4)⟩,⟨Z1328,Z5052,Z1328,Z1328⟩,⟨Z2250,Z6142,Z2250,Z2250⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7028 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z735,Z4292,(R Z7796 u64 64),Z735⟩,⟨Z1573,(R Z5364 u103 103),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3233 u64 64),(R (R Z7171 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u112 Z3296 112),(R Z7198 u110 110),(R u1 Z14 1)⟩,⟨Z756,Z4392,(R Z7830 u47 47),Z756⟩,⟨(R u32 Z1623 32),Z5408,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,(R Z6642 u47 47),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3501,(R Z7380 u47 47),(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),Z4612,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),Z5685,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),(R Z6828 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R Z7480 u47 47),(R u1 Z398 1)⟩,⟨Z1180,Z4935,Z1180,Z1180⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5962,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2904,Z6944,Z2904,Z2904⟩⟩,⟨⟨Z599,Z4088,(R Z7672 u64 64),Z599⟩,⟨(R u91 Z1386 91),Z5233,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7075,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,(R Z7237 u64 64),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4416,(R (R Z7851 u64 64) u110 110),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),Z5530,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2667,(R Z6702 u47 47),Z2667,Z2667⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3594,Z7409,(R (R Z254 u14 14) u22 22)⟩,⟨(R u117 Z1062 117),Z4648,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1946,(R Z5730 u103 103),Z1946,Z1946⟩,⟨(R u53 Z2756 53),Z6869,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3809,(R Z7545 u64 64),(R Z464 u42 42)⟩,⟨(R u86 Z1224 86),Z4974,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6030,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2927 57),(R Z6979 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4220,(R Z7708 u110 110),(R u78 Z679 78)⟩,⟨(R u91 Z1429 91),Z5301,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6340 u47 47),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3095,Z7113,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3408,Z7276,(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,Z4499,Z914,Z914⟩,⟨Z1805,Z5562,Z1805,Z1805⟩,⟨Z2691,Z6736,Z2691,Z2691⟩⟩,⟨⟨Z315,Z3672,Z7432,Z315⟩,⟨(R (R u86 Z1127 86) u94 94),Z4695,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z1976 u110 110),Z5809,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),Z6901,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z515,Z3866,(R Z7602 u47 47),Z515⟩,⟨(R u121 Z1279 121),Z5026,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u121 Z2943 121),(R Z7013 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z713,Z4265,Z7780,Z713⟩,⟨(R u30 Z1507 30),Z5337,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 Z2489 112),Z6414,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7153,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3462,Z7295,(R u68 Z161 68)⟩,⟨(R u91 Z961 91),(R Z4538 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),Z5584,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,Z6781,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z352 4),Z3725,Z7462,(R u4 Z352 4)⟩,⟨Z1160,Z4718,Z1160,Z1160⟩,⟨(R Z2052 u48 48),Z5856,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z3910,Z7637,(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),Z5196,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2267 u48 48),Z6162,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2979 121),(R Z7034 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z740,Z4298,(R Z7805 u47 47),Z740⟩,⟨Z1594,(R Z5370 u103 103),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6510,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3243,Z7177,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u112 Z3307 112),Z7204,(R u65 Z20 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4401,Z7835,(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6654,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3522,Z7386,(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z4620,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z5696,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z6838 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3780,(R Z7484 u110 110),(R u65 Z418 65)⟩,⟨(R u32 Z1190 32),(R Z4941 u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,Z6957,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z626 78),Z4104,(R Z7679 u47 47),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),Z5255,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2318 u47 47),Z6286,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3052,(R Z7081 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3357,(R Z7245 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z885 u22 22),(R Z4470 u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1755 106),(R Z5537 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2673,(R Z6712 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3614,Z7417,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 Z1069 117),Z4678,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,(R Z5743 u103 103),Z1950,Z1950⟩,⟨(R u117 Z2780 117),(R Z6877 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3828,(R Z7556 u64 64),(R u106 Z470 106)⟩,⟨(R u57 Z1244 57),Z4978,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6046,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2931 121),Z6986,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4238,(R Z7719 u110 110),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1446 u96 96),Z5307,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2430 112),Z6350,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3099,(R Z7117 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3417,(R Z7280 u47 47),(R u4 Z144 4)⟩,⟨Z940,Z4505,Z940,Z940⟩,⟨(R Z1816 u103 103),Z5572,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2695,(R Z6745 u47 47),Z2695,Z2695⟩⟩,⟨⟨(R Z330 u103 103),Z3683,Z7437,(R Z330 u103 103)⟩,⟨Z1134,Z4701,Z1134,Z1134⟩,⟨(R Z1998 u47 47),Z5815,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),Z6906,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3875,(R Z7617 u64 64),(R u91 Z525 91)⟩,⟨(R u30 Z1293 30),Z5042,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R Z7019 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z722,(R Z4272 u103 103),(R Z7786 u64 64),Z722⟩,⟨(R u32 Z1556 32),Z5354,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 Z2499 112),(R Z6438 u47 47),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u30 Z3178 30),(R Z7160 u47 47),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3470,Z7300,(R u68 Z165 68)⟩,⟨(R u4 Z976 4),(R Z4544 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5659 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,Z6787,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z366 68),Z3730,(R Z7467 u64 64),(R u68 Z366 68)⟩,⟨Z1164,Z4722,Z1164,Z1164⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2883 u64 64),Z6930,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z3942,Z7654,(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5202,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2272 106),Z6174,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3000 57),Z7041,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z744,Z4304,(R (R Z7814 u64 64) u110 110),Z744⟩,⟨(R u91 Z1598 91),Z5388,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,(R Z6532 u64 64),Z2582,Z2582⟩,⟨Z3247,(R Z7185 u47 47),Z3247,Z3247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3260,Z7190,(R u1 Z6 1)⟩,⟨Z749,Z4310,Z7821,Z749⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5395,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2599,Z6606,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z170 68),Z3489,Z7337,(R u68 Z170 68)⟩,⟨(R u4 Z986 4),Z4592,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5677,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z6798,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3738,Z7472,(R u68 Z377 68)⟩,⟨Z1172,Z4729,Z1172,Z1172⟩,⟨(R u112 Z2076 112),Z5868,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2894,Z6935,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z583 68),Z3966,Z7661,(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),(R Z5224 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6210,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3013 57),Z7051,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,(R Z7224 u47 47),(R u65 Z26 65)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4406,(R Z7840 u47 47),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1706,(R Z5521 u103 103),Z1706,Z1706⟩,⟨Z2659,(R Z6672 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3547,(R Z7397 u64 64),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),Z4636,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,Z5705,Z1935,Z1935⟩,⟨(R u117 Z2749 117),Z6861,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3791,(R Z7500 u64 64),(R u65 Z428 65)⟩,⟨(R Z1205 u22 22),Z4950,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2164 106),Z6006,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2916 57),(R Z6968 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4116,(R (R Z7684 u64 64) u110 110),(R u78 Z632 78)⟩,⟨(R u32 Z1406 32),(R Z5266 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2334,Z6314,Z2334,Z2334⟩,⟨(R Z3077 u64 64),Z7095,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3376,Z7263,(R u68 (R u65 Z64 65) 68)⟩,⟨Z892,Z4484,Z892,Z892⟩,⟨Z1776,Z5551,Z1776,Z1776⟩,⟨Z2679,Z6722,Z2679,Z2679⟩⟩,⟨⟨Z290,Z3635,Z7423,Z290⟩,⟨(R u86 Z1115 86),Z4684,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1963,(R Z5752 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6886,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3837,Z7573,(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4999,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2209,Z6065,Z2209,Z2209⟩,⟨(R u121 Z2936 121),Z7001,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4247,(R (R Z7729 u64 64) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1495 u94 94),Z5328,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2439,(R Z6390 u47 47),Z2439,Z2439⟩,⟨Z3104,Z7139,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3425,(R Z7286 u64 64),(R u4 Z152 4)⟩,⟨(R u91 Z945 91),Z4510,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1827 4),Z5577,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z6758,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z339 4),Z3691,Z7442,(R u4 Z339 4)⟩,⟨Z1150,Z4710,Z1150,Z1150⟩,⟨Z2031,Z5830,Z2031,Z2031⟩,⟨(R u117 Z2833 117),(R Z6913 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z541,Z3881,(R Z7626 u64 64),Z541⟩,⟨Z1312,Z5048,Z1312,Z1312⟩,⟨Z2240,Z6122,Z2240,Z2240⟩,⟨(R u57 Z2955 57),Z7025,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z732,Z4284,(R (R Z7793 u64 64) u110 110),Z732⟩,⟨Z1567,Z5360,Z1567,Z1567⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6466,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7168 u110 110),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3292,Z7195,(R u1 Z11 1)⟩,⟨Z753,Z4385,(R Z7826 u64 64),Z753⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5405,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2606,(R Z6628 u64 64),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z174 68),Z3496,Z7364,(R u68 Z174 68)⟩,⟨(R u68 Z999 68),Z4606,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5682,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6824,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3745,(R Z7476 u47 47),Z387⟩,⟨Z1177,Z4923,Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z5872,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2901,Z6940,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z590 68),Z4073,Z7667,(R u68 Z590 68)⟩,⟨(R u91 Z1381 91),Z5230,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),Z6226,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7069,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7232,(R u65 Z30 65)⟩,⟨(R u1 Z825 1),Z4413,(R (R Z7847 u47 47) u64 64),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),Z5527,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R Z6694 u110 110),Z2663,Z2663⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3586,Z7405,(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4643,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1940,(R Z5726 u103 103),Z1940,Z1940⟩,⟨Z2753,(R Z6866 u47 47),Z2753,Z2753⟩⟩,⟨⟨Z440,Z3801,Z7513,Z440⟩,⟨Z1215,Z4970,Z1215,Z1215⟩,⟨(R u106 Z2177 106),Z6022,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2921 57),Z6974,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z637,Z4192,(R Z7701 u110 110),Z637⟩,⟨(R u91 Z1422 91),Z5289,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2345 u110 110),Z6330,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3088,Z7110,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,Z7273,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z901 86),Z4496,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨Z2684,(R Z6730 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z302,Z3642,Z7428,Z302⟩,⟨(R (R u86 Z1124 86) u94 94),Z4689,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1973,Z5804,Z1973,Z1973⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6898 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z500,Z3860,(R Z7585 u47 47),Z500⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5010 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R Z7006 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z708,Z4257,(R Z7773 u47 47),Z708⟩,⟨Z1499,Z5334,Z1499,Z1499⟩,⟨(R u112 Z2486 112),Z6402,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7150,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3443,(R Z7290 u47 47),(R u4 Z157 4)⟩,⟨(R u91 Z954 91),(R Z4530 u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),Z5581,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,(R Z6763 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z346 4),Z3719,(R Z7458 u47 47),(R u4 Z346 4)⟩,⟨Z1155,Z4715,Z1155,Z1155⟩,⟨Z2040,Z5837,Z2040,Z2040⟩,⟨(R u117 Z2845 117),Z6917,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,(R (R Z7631 u47 47) u64 64),(R u4 Z554 4)⟩,⟨Z1329,Z5054,Z1329,Z1329⟩,⟨Z2252,Z6146,Z2252,Z2252⟩,⟨(R u121 Z2976 121),(R Z7030 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z736,Z4293,Z7797,Z736⟩,⟨(R u91 Z1590 91),(R Z5365 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7172 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u112 Z3298 112),(R Z7199 u47 47),(R u1 Z15 1)⟩,⟨Z758,Z4397,(R (R Z7831 u47 47) u64 64),Z758⟩,⟨(R (R u32 Z1631 32) u64 64),Z5409,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2611,Z6646,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z186 1),Z3503,Z7381,(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),Z4613,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z5693,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z6831,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3775,Z7481,(R u1 Z404 1)⟩,⟨Z1181,Z4936,Z1181,Z1181⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5966,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2905,(R Z6945 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z615,Z4092,(R Z7675 u47 47),Z615⟩,⟨(R u91 Z1387 91),Z5234,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2300,Z6250,Z2300,Z2300⟩,⟨(R u121 Z3039 121),Z7076,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z7241,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4419,(R (R Z7852 u47 47) u64 64),(R u65 Z854 65)⟩,⟨(R u106 Z1746 106),Z5531,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,(R (R Z6706 u47 47) u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3595,(R Z7410 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 Z1064 117),Z4674,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,(R Z5739 u103 103),Z1947,Z1947⟩,⟨(R u53 Z2758 53),Z6872,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3823,Z7546,(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1233 u96 96),Z4975,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6034,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2928 57),Z6980,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4224,Z7712,(R u78 Z680 78)⟩,⟨(R u91 Z1430 91),Z5303,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6342,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3096,(R Z7114 u110 110),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3412,(R Z7277 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,Z4500,Z917,Z917⟩,⟨(R Z1813 u103 103),Z5563,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2692,Z6741,Z2692,Z2692⟩⟩,⟨⟨Z321,Z3674,(R Z7433 u64 64),Z321⟩,⟨(R (R u86 Z1128 86) u94 94),Z4696,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1981,Z5811,Z1981,Z1981⟩,⟨(R u53 Z2809 53),Z6902,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3868,(R Z7604 u64 64),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),Z5027,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6097 u64 64),Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R Z7015 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,Z4266,(R Z7781 u64 64),Z716⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5338,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 Z2490 112),Z6422,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7155 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3465,Z7296,(R u68 Z162 68)⟩,⟨Z966,(R Z4539 u103 103),Z966,Z966⟩,⟨(R u68 Z1848 68),Z5585,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z6782,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z353 4),Z3726,(R Z7464 u110 110),(R u4 Z353 4)⟩,⟨Z1161,Z4719,Z1161,Z1161⟩,⟨Z2053,Z5858,Z2053,Z2053⟩,⟨Z2878,Z6925,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z3926,(R Z7640 u47 47),(R u4 Z561 4)⟩,⟨Z1338,(R Z5197 u103 103),Z1338,Z1338⟩,⟨(R (R Z2268 u42 42) u48 48),Z6164,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7035 u47 47) u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z741,Z4300,Z7806,Z741⟩,⟨Z1595,(R Z5371 u103 103),Z1595,Z1595⟩,⟨Z2560,(R Z6524 u47 47),Z2560,Z2560⟩,⟨Z3244,Z7179,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3312 u96 96),Z7216,(R u65 Z21 65)⟩,⟨(R u78 Z785 78),Z4402,(R Z7836 u64 64),(R u78 Z785 78)⟩,⟨(R u65 Z1692 65),Z5413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6662 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3538,(R Z7387 u64 64),(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),Z4626,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z5698,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6851,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3784,(R (R Z7485 u64 64) u110 110),(R u65 Z421 65)⟩,⟨(R u32 Z1191 32),Z4944,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2909,(R Z6958 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z627 78),Z4108,Z7680,(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),Z5256,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2319 u47 47),Z6294,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3072,Z7083,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3359,Z7246,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z887 u22 22),(R Z4472 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1761,(R Z5538 u103 103),Z1761,Z1761⟩,⟨Z2674,Z6713,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z269 78),Z3617,Z7418,(R u78 Z269 78)⟩,⟨(R u86 Z1103 86),Z4679,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1951,(R Z5745 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2781 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3829,(R (R Z7563 u64 64) u110 110),(R u78 Z472 78)⟩,⟨(R u57 Z1245 57),(R Z4991 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6050,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2932 121),(R Z6988 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4240,(R Z7720 u47 47),(R (R u78 Z700 78) u110 110)⟩,⟨Z1447,Z5308,Z1447,Z1447⟩,⟨(R u112 Z2431 112),Z6358,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3100,Z7119,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3418,Z7281,(R u4 Z145 4)⟩,⟨(R Z941 u27 27),Z4506,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1817 u103 103),Z5573,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2697,Z6746,Z2697,Z2697⟩⟩,⟨⟨(R Z332 u103 103),Z3684,Z7438,(R Z332 u103 103)⟩,⟨Z1135,Z4704,Z1135,Z1135⟩,⟨(R Z2001 u47 47),Z5816,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2819 53),Z6908,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3876,(R Z7620 u47 47),(R u91 Z529 91)⟩,⟨(R u30 Z1299 30),Z5043,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z7020,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4277,(R Z7788 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1557 32),Z5355,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2500 112),Z6442,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R Z3179 u64 64),Z7161,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3471,Z7301,(R u68 Z166 68)⟩,⟨(R u4 Z978 4),(R Z4545 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5660 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z6789 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3732,Z7468,(R u68 Z367 68)⟩,⟨Z1165,Z4724,Z1165,Z1165⟩,⟨Z2068,Z5863,Z2068,Z2068⟩,⟨(R Z2884 u64 64),(R Z6931 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z3950,(R Z7656 u110 110),(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),Z5203,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2273 112),Z6178,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3001 57),Z7042,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z745,Z4305,(R (R Z7816 u47 47) u64 64),Z745⟩,⟨Z1599,Z5389,Z1599,Z1599⟩,⟨Z2583,Z6578,Z2583,Z2583⟩,⟨Z3256,Z7186,Z3256,Z3256⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3261,Z7191,(R u1 Z7 1)⟩,⟨Z750,Z4312,(R Z7822 u64 64),Z750⟩,⟨(R u32 Z1611 32),Z5396,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,(R Z6618 u47 47),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z171 68),Z3491,Z7341,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),Z4597,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5678,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6813,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3739,(R Z7473 u64 64),(R u68 Z378 68)⟩,⟨Z1174,Z4730,Z1174,Z1174⟩,⟨(R Z2079 u103 103),Z5869,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2895,Z6937,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z586 68),Z4056,(R Z7664 u47 47),(R u68 Z586 68)⟩,⟨(R u91 Z1377 91),Z5226,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6214,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z3026 121),(R Z7052 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3325,(R Z7226 u64 64),(R u65 Z27 65)⟩,⟨Z811,Z4408,(R (R Z7841 u47 47) u64 64),Z811⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨Z2660,Z6682,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3550,Z7399,(R u65 Z219 65)⟩,⟨(R u53 Z1039 53),Z4638,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u117 Z2750 117),(R Z6862 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3794,Z7501,(R u65 Z430 65)⟩,⟨(R u86 Z1209 86),Z4951,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2166 106),Z6010,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2917 57),(R Z6970 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4118,(R (R Z7686 u47 47) u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1407 32),Z5282,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2336,Z6318,Z2336,Z2336⟩,⟨(R Z3078 u64 64),Z7099,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3380,(R Z7264 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z895 86),Z4489,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1777,Z5554,Z1777,Z1777⟩,⟨Z2680,Z6724,Z2680,Z2680⟩⟩,⟨⟨Z291,Z3637,Z7425,Z291⟩,⟨(R u86 Z1118 86),Z4685,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1966,Z5792,Z1966,Z1966⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6888,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3854,(R Z7575 u47 47),(R u106 Z482 106)⟩,⟨(R u121 Z1268 121),Z5000,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),Z6066,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),Z7002,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z705,Z4248,(R Z7730 u47 47),Z705⟩,⟨(R Z1496 u94 94),(R Z5329 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2446,Z6394,Z2446,Z2446⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7142 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3427,(R (R Z7287 u47 47) u110 110),(R u4 Z153 4)⟩,⟨(R u91 Z948 91),Z4512,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1828 4),Z5578,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,Z6759,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z340 4),Z3692,(R Z7443 u64 64),(R u4 Z340 4)⟩,⟨Z1151,Z4712,Z1151,Z1151⟩,⟨Z2033,Z5832,Z2033,Z2033⟩,⟨(R u117 Z2834 117),(R Z6914 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,Z3882,(R Z7628 u110 110),Z546⟩,⟨Z1316,Z5049,Z1316,Z1316⟩,⟨Z2241,Z6126,Z2241,Z2241⟩,⟨(R u121 Z2973 121),(R Z7026 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,Z4289,(R Z7794 u47 47),Z733⟩,⟨Z1568,Z5361,Z1568,Z1568⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6470,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3211,(R (R Z7169 u64 64) u110 110),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u112 Z3293 112),Z7196,(R u1 Z12 1)⟩,⟨Z754,Z4388,(R (R Z7827 u47 47) u110 110),Z754⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5406,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2607,Z6630,Z2607,Z2607⟩⟩,⟨⟨Z175,Z3498,(R Z7367 u47 47),Z175⟩,⟨(R u68 Z1002 68),Z4608,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5683,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z6826 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3746,Z7477,(R u1 Z389 1)⟩,⟨Z1178,Z4933,Z1178,Z1178⟩,⟨(R u57 Z2100 57),Z5954,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2902,(R Z6942 u110 110),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z592 68),Z4076,(R Z7670 u47 47),(R u68 Z592 68)⟩,⟨(R u91 Z1384 91),Z5231,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2285 112),(R Z6232 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3036 121),Z7070,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7233,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4414,(R Z7848 u64 64),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),Z5528,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,(R (R Z6698 u64 64) u110 110),Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3591,(R Z7407 u110 110),(R Z250 u14 14)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4644,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1942,(R Z5727 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2754 53),Z6867,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3803,Z7516,(R Z461 u14 14)⟩,⟨Z1218,Z4971,Z1218,Z1218⟩,⟨(R u106 Z2178 106),(R Z6026 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2922 57),Z6975,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z639,Z4200,(R Z7702 u47 47),Z639⟩,⟨(R u91 Z1423 91),Z5290,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2346 u110 110),(R Z6334 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3089,Z7111,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3386,(R Z7274 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z903 86),Z4497,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨Z2689,Z6731,Z2689,Z2689⟩⟩,⟨⟨Z303,Z3651,(R Z7430 u110 110),Z303⟩,⟨(R u86 Z1125 86),Z4690,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1974 u110 110),Z5805,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨Z506,Z3861,Z7586,Z506⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5023,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,(R Z6089 u47 47),Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z7007,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z710,Z4258,(R Z7775 u64 64),Z710⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5335,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u112 Z2487 112),Z6406,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7151 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3446,(R (R Z7291 u47 47) u64 64),(R u4 Z158 4)⟩,⟨Z956,(R Z4532 u103 103),Z956,Z956⟩,⟨(R u4 Z1836 4),Z5582,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,(R Z6778 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z347 4),Z3721,Z7459,(R u4 Z347 4)⟩,⟨Z1157,Z4716,Z1157,Z1157⟩,⟨Z2042,Z5854,Z2042,Z2042⟩,⟨(R u117 Z2847 117),Z6920,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R Z7632 u64 64),(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),Z5056,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6154 u110 110),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),(R (R Z7031 u47 47) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z737,Z4296,(R Z7800 u47 47),Z737⟩,⟨(R u91 Z1591 91),(R Z5367 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6498,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7173,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3302 112),Z7200,(R u1 Z16 1)⟩,⟨(R u32 Z764 32),Z4398,(R Z7832 u64 64),(R u32 Z764 32)⟩,⟨Z1659,Z5410,Z1659,Z1659⟩,⟨Z2613,(R Z6650 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z192 1),Z3505,(R Z7382 u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1010 68),Z4616,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5694,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6833,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z410,Z3776,(R Z7482 u64 64),Z410⟩,⟨Z1182,Z4938,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5970,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2906,Z6947,Z2906,Z2906⟩⟩,⟨⟨Z619,Z4100,Z7676,Z619⟩,⟨(R u91 Z1388 91),Z5249,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2302,Z6266,Z2302,Z2302⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7079 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z7242,Z35⟩,⟨Z859,Z4420,Z859,Z859⟩,⟨(R u106 Z1749 106),(R Z5533 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2671,(R (R Z6708 u47 47) u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z263 78),Z3596,Z7411,(R u78 Z263 78)⟩,⟨(R u117 Z1065 117),Z4676,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,(R Z5740 u103 103),Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R Z6873 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3826,(R Z7551 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1235,Z4976,Z1235,Z1235⟩,⟨(R (R u106 Z2185 106) u110 110),Z6038,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2929 57),(R Z6981 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4232,(R Z7715 u47 47),(R u78 Z683 78)⟩,⟨Z1435,Z5304,Z1435,Z1435⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6346 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3097,(R Z7115 u47 47),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3413,Z7278,(R u68 (R u65 Z117 65) 68)⟩,⟨Z921,Z4502,Z921,Z921⟩,⟨(R Z1814 u103 103),Z5564,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,Z6742,Z2693,Z2693⟩⟩,⟨⟨Z328,Z3675,Z7435,Z328⟩,⟨Z1129,Z4698,Z1129,Z1129⟩,⟨Z1984,Z5812,Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z6904,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3873,Z7612,(R Z518 u27 27)⟩,⟨Z1288,Z5032,Z1288,Z1288⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z7016,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z717,Z4267,(R Z7784 u47 47),Z717⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R u112 Z2497 112),Z6426,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3158,Z7156,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3467,Z7298,(R u68 Z163 68)⟩,⟨Z970,(R Z4540 u103 103),Z970,Z970⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z6785,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z361 68),Z3727,(R Z7465 u47 47),(R u68 Z361 68)⟩,⟨Z1162,Z4720,Z1162,Z1162⟩,⟨(R Z2055 u48 48),Z5860,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2880 u64 64),(R Z6928 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3930 u103 103),Z7641,(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),Z5199,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6166 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z2981 121),(R Z7036 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z742,Z4301,(R Z7807 u64 64),Z742⟩,⟨(R u91 Z1596 91),(R Z5372 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2576,Z6526,Z2576,Z2576⟩,⟨Z3245,Z7181,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7220,(R u65 Z23 65)⟩,⟨(R u78 Z786 78),Z4403,(R (R Z7837 u47 47) u110 110),(R u78 Z786 78)⟩,⟨(R u65 Z1698 65),Z5415,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6666,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3540,(R Z7391 u64 64),(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),Z4628,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),Z5699,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R Z6855 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3786,(R Z7486 u47 47),(R u65 Z422 65)⟩,⟨Z1192,Z4947,Z1192,Z1192⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2910,Z6960,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z628 78),Z4112,(R Z7681 u64 64),(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),(R Z5263 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2320,Z6298,Z2320,Z2320⟩,⟨(R Z3073 u64 64),Z7087,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3372,(R Z7247 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,Z4477,Z888,Z888⟩,⟨Z1765,(R Z5539 u103 103),Z1765,Z1765⟩,⟨Z2675,Z6714,Z2675,Z2675⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3619,(R Z7420 u47 47),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1105 86),Z4680,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1954,(R Z5747 u103 103),Z1954,Z1954⟩,⟨(R u117 Z2782 117),(R Z6881 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3830,(R (R Z7565 u47 47) u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1253 57),Z4993,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6989 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4243,Z7721,(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u30 Z1450 30),Z5310,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u112 Z2433 112),Z6366,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3101,Z7122,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3420,(R Z7282 u64 64),(R u4 Z146 4)⟩,⟨(R Z942 u27 27),Z4507,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,Z5574,Z1818,Z1818⟩,⟨Z2698,(R Z6747 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R Z333 u103 103),Z3686,Z7439,(R Z333 u103 103)⟩,⟨Z1137,Z4706,Z1137,Z1137⟩,⟨(R Z2002 u47 47),Z5823,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2820 53),Z6910,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3877,Z7621,(R u91 Z531 91)⟩,⟨(R u30 Z1300 30),Z5044,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2237,Z6110,Z2237,Z2237⟩,⟨(R u57 Z2950 57),(R Z7021 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4280,Z7789,(R Z729 u47 47)⟩,⟨(R u32 Z1561 32),Z5357,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6446 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨(R Z3205 u110 110),(R Z7162 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3472,(R Z7304 u47 47),(R u68 Z167 68)⟩,⟨(R u4 Z980 4),(R Z4548 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5661 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R Z6790 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3733,Z7469,(R u68 Z371 68)⟩,⟨Z1166,Z4726,Z1166,Z1166⟩,⟨(R u112 Z2070 112),Z5864,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2885 u64 64),Z6932,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z3954,(R Z7657 u47 47),(R u68 Z577 68)⟩,⟨(R u91 Z1372 91),Z5205,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2274 112),Z6182,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3002 57),Z7044,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z746,Z4306,(R Z7817 u64 64),Z746⟩,⟨(R Z1603 u96 96),Z5391,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2584,(R Z6592 u47 47),Z2584,Z2584⟩,⟨Z3257,(R Z7187 u64 64),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z7193,(R u1 Z8 1)⟩,⟨Z751,Z4376,(R Z7824 u47 47),Z751⟩,⟨(R u32 Z1612 32),Z5403,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,Z6622,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3493,(R Z7342 u64 64),(R u68 Z172 68)⟩,⟨(R u4 Z989 4),Z4600,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z5679,Z1865,Z1865⟩,⟨(R u53 Z2732 53),Z6821,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3741,Z7474,(R u68 Z379 68)⟩,⟨Z1175,Z4732,Z1175,Z1175⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨Z2897,Z6938,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z587 68),Z4060,Z7665,(R u68 Z587 68)⟩,⟨(R u91 Z1378 91),Z5227,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6222 u47 47),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 Z3027 121),Z7062,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,Z7227,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4409,(R Z7842 u64 64),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),Z5524,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z6688 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z225,Z3559,Z7400,Z225⟩,⟨(R Z1044 u22 22),Z4640,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1938,(R Z5722 u103 103),Z1938,Z1938⟩,⟨(R u117 Z2751 117),Z6863,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3799,Z7510,(R u65 Z431 65)⟩,⟨(R u86 Z1211 86),Z4967,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2171 106),(R Z6014 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2918 57),Z6971,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4119,(R Z7687 u64 64),(R u78 Z634 78)⟩,⟨(R u32 Z1412 32),Z5283,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2342 u110 110),Z6322,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3083,Z7101,Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z88,Z3382,(R Z7269 u47 47),Z88⟩,⟨(R u86 Z897 86),Z4490,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1782,Z5555,Z1782,Z1782⟩,⟨Z2681,Z6725,Z2681,Z2681⟩⟩,⟨⟨Z296,Z3639,Z7426,Z296⟩,⟨(R u86 Z1121 86),Z4686,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1971 u110 110),Z5793,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2787 117),Z6889,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3858,Z7576,(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1270 121),(R Z5004 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),Z6074,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2938 121),Z7003,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z706,Z4250,(R (R Z7731 u47 47) u64 64),Z706⟩,⟨(R Z1497 u94 94),Z5331,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2453 u103 103),(R Z6398 u64 64),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3428,(R Z7288 u110 110),(R u4 Z154 4)⟩,⟨Z950,(R Z4520 u103 103),Z950,Z950⟩,⟨(R u4 Z1831 4),Z5579,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,(R Z6761 u47 47),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z341 4),Z3696,Z7455,(R u4 Z341 4)⟩,⟨Z1153,Z4713,Z1153,Z1153⟩,⟨Z2034,Z5833,Z2034,Z2034⟩,⟨(R u117 Z2836 117),Z6915,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3883,(R (R Z7629 u64 64) u110 110),(R u4 Z548 4)⟩,⟨Z1322,Z5051,Z1322,Z1322⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R Z7027 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z734,Z4291,(R (R Z7795 u47 47) u64 64),Z734⟩,⟨Z1569,Z5362,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6486,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7170 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3295,Z7197,(R u1 Z13 1)⟩,⟨Z755,Z4389,(R (R Z7829 u64 64) u110 110),Z755⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5407,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2608,(R Z6641 u47 47),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z176 1),Z3500,(R Z7369 u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),Z4610,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5684,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6827,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R Z7478 u64 64),(R u1 Z392 1)⟩,⟨Z1179,Z4934,Z1179,Z1179⟩,⟨(R u57 Z2102 57),Z5958,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2903,(R Z6943 u47 47),Z2903,Z2903⟩⟩,⟨⟨Z595,(R Z4080 u103 103),Z7671,Z595⟩,⟨(R u91 Z1385 91),Z5232,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 Z2287 112),Z6234,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3037 121),Z7071,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R Z7235 u47 47),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4415,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),Z5529,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2666,(R (R Z6700 u64 64) u110 110),Z2666,Z2666⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3593,(R Z7408 u47 47),(R (R Z253 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4646,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1945,(R Z5728 u103 103),Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z6868 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3806,Z7520,(R (R Z462 u14 14) u42 42)⟩,⟨(R u86 Z1221 86),Z4973,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2182 106),(R Z6028 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z651,(R Z4212 u103 103),Z7706,Z651⟩,⟨(R u91 Z1424 91),Z5300,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2356,(R Z6338 u47 47),Z2356,Z2356⟩,⟨Z3093,Z7112,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3390,(R Z7275 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z908 86),Z4498,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1799,Z5561,Z1799,Z1799⟩,⟨Z2690,Z6735,Z2690,Z2690⟩⟩,⟨⟨Z304,Z3671,(R Z7431 u47 47),Z304⟩,⟨(R (R u86 Z1126 86) u94 94),Z4692,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z1975 u110 110),Z5808,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6900 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3862,(R Z7587 u64 64),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5025,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,(R Z6090 u47 47),Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z711,Z4260,(R Z7779 u47 47),Z711⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5336,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2488 112),Z6408,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7152,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3460,(R Z7292 u64 64),(R u68 Z160 68)⟩,⟨(R u91 Z958 91),(R Z4536 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z5583,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,Z6779,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z351 4),Z3722,(R Z7460 u64 64),(R u4 Z351 4)⟩,⟨Z1158,Z4717,Z1158,Z1158⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,⟨(R Z2857 u103 103),Z6921,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z557 4),Z3898,Z7634,(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),Z5194,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2266 u42 42),(R Z6158 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z738,Z4297,Z7801,Z738⟩,⟨(R u91 Z1592 91),(R Z5368 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6506,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3237 u47 47),Z7176,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u112 Z3304 112),(R Z7201 u64 64),(R u1 Z18 1)⟩,⟨(R u32 Z766 32),Z4400,(R Z7834 u47 47),(R u32 Z766 32)⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6652 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3506,(R Z7385 u47 47),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z4617,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z5695,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R Z6835 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3778,(R (R Z7483 u47 47) u110 110),(R u65 Z415 65)⟩,⟨(R u32 Z1187 32),Z4940,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5974,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2907,Z6953,Z2907,Z2907⟩⟩,⟨⟨(R Z620 u14 14),Z4103,(R Z7677 u64 64),(R Z620 u14 14)⟩,⟨(R u91 Z1389 91),Z5250,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2316 u47 47),Z6270,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7080,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3355,Z7243,(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,(R Z4469 u103 103),Z864,Z864⟩,⟨(R u106 Z1752 106),(R Z5534 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2672,(R Z6710 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u86 Z264 86),Z3613,Z7412,(R u86 Z264 86)⟩,⟨(R u117 Z1067 117),Z4677,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,(R Z5741 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2761 53),Z6876,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3827,Z7555,(R u78 Z467 78)⟩,⟨(R u57 Z1242 57),Z4977,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2186 106),Z6042,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2930 121),Z6985,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4236,(R Z7717 u64 64),(R u78 Z689 78)⟩,⟨Z1436,Z5305,Z1436,Z1436⟩,⟨(R u112 Z2428 112),(R Z6348 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3098,Z7116,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3415,(R Z7279 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z938 u27 27),Z4504,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,Z5565,Z1815,Z1815⟩,⟨Z2694,Z6743,Z2694,Z2694⟩⟩,⟨⟨(R Z329 u103 103),Z3682,Z7436,(R Z329 u103 103)⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨Z1990,Z5814,Z1990,Z1990⟩,⟨(R u53 Z2817 53),Z6905,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z520,Z3874,(R Z7615 u47 47),Z520⟩,⟨Z1290,Z5034,Z1290,Z1290⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨Z2946,(R Z7018 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z719,Z4268,Z7785,Z719⟩,⟨(R u32 Z1555 32),(R Z5352 u103 103),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2498 112),Z6430,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u30 Z3177 30),Z7158,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3469,Z7299,(R u68 Z164 68)⟩,⟨(R u4 Z973 4),(R Z4542 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5655 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,Z6786,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z365 68),Z3729,Z7466,(R u68 Z365 68)⟩,⟨Z1163,Z4721,Z1163,Z1163⟩,⟨(R Z2056 u48 48),Z5861,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2881 u64 64),(R Z6929 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z3938,(R Z7642 u64 64),(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),Z5200,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2271 106),Z6170,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7038,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z743,Z4303,(R Z7811 u64 64),Z743⟩,⟨(R u91 Z1597 91),Z5382,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R Z6530 u64 64),Z2581,Z2581⟩,⟨Z3246,Z7182,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7221,(R u65 Z24 65)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4404,(R Z7838 u110 110),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u65 Z1700 65),Z5416,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6668,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3543,(R (R Z7394 u64 64) u110 110),(R u65 Z213 65)⟩,⟨Z1023,Z4632,Z1023,Z1023⟩,⟨(R Z1919 u103 103),Z5702,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2747 117),Z6857,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3787,(R (R Z7487 u47 47) u64 64),(R u65 Z424 65)⟩,⟨(R u32 Z1200 32),Z4948,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,Z6964,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z629 78),Z4113,(R (R Z7682 u47 47) u110 110),(R u78 Z629 78)⟩,⟨(R u91 Z1393 91),(R Z5264 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2321 u47 47),Z6302,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3074 u64 64),Z7089,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3373,Z7259,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z890 u22 22),Z4478,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1770,(R Z5540 u103 103),Z1770,Z1770⟩,⟨Z2677,Z6716,Z2677,Z2677⟩⟩,⟨⟨Z281,Z3620,Z7421,Z281⟩,⟨(R u86 Z1108 86),Z4682,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1957,(R Z5748 u103 103),Z1957,Z1957⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6882 u47 47) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3831,(R Z7566 u64 64),(R u106 Z476 106)⟩,⟨(R u57 Z1254 57),Z4996,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z6056,Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z6990,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4244,(R Z7722 u64 64),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1473,Z5311,Z1473,Z1473⟩,⟨(R u112 Z2434 112),Z6374,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3102,Z7126,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3422,(R Z7284 u47 47),(R u4 Z150 4)⟩,⟨(R Z943 u27 27),Z4508,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1822 4),Z5575,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,Z6749,Z2699,Z2699⟩⟩,⟨⟨Z334,Z3689,(R Z7440 u110 110),Z334⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨(R Z2003 u47 47),Z5826,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),Z6911,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3878,(R Z7622 u64 64),(R u91 Z535 91)⟩,⟨Z1302,Z5045,Z1302,Z1302⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z7022,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4281,(R Z7790 u64 64),(R Z730 u47 47)⟩,⟨(R u32 Z1562 32),Z5358,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6448 u64 64),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨(R Z3206 u94 94),(R Z7164 u47 47),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3475,(R Z7306 u64 64),(R u68 Z168 68)⟩,⟨(R u4 Z982 4),(R Z4549 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5674,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6791,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3735,(R Z7470 u110 110),(R u68 Z372 68)⟩,⟨Z1167,Z4727,Z1167,Z1167⟩,⟨(R u112 Z2071 112),Z5866,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,Z6933,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z580 68),Z3958,(R Z7659 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1373 91),Z5206,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2275 112),Z6186,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3010 57),Z7047,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z747,Z4308,Z7818,Z747⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5393,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2585,Z6594,Z2585,Z2585⟩,⟨Z3258,Z7188,Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38284 ok38284)
